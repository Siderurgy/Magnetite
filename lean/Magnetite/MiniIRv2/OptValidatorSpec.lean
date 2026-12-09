import Magnetite.MiniIRv2.Spec

/-!
# Gate 1 — MiniIR v2 IR Optimizer Translation Validator Specification (Lean 4)

Clean Lean 4 model of `crates/magnetite-v2-validator/src/ir_opt.rs`, used as the
specification target for both:
1. Soundness proof (`Magnetite.Proofs.V2OptValidator.validateIrOpt_sound`)
2. Direct Aeneas refinement (`Magnetite.Proofs.V2ValidatorRefinement`)
-/

namespace Magnetite.MiniIRv2.OptValidator

open Magnetite.MiniIRv2

inductive SymNode where
  | const     (ty : IntTy) (val : UInt64)
  | param     (idx : Nat) (ty : IntTy)
  | effectVal (effIdx : Nat) (ty : IntTy)
  | binary    (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat)
  | cast      (op : CastOp) (srcTy dstTy : IntTy) (src : Nat)
  deriving Repr, DecidableEq

inductive SymEffect where
  | load  (width : MemWidth) (signed : Bool) (dstTy : IntTy) (addr : Nat)
  | store (width : MemWidth) (addr val : Nat)
  | call  (callee : Nat) (args : List Nat)
  deriving Repr, DecidableEq

inductive CanonTerm where
  | jump (target : Nat) (args : List Nat)
  | brIf (cond : Nat) (thenTarget : Nat) (thenArgs : List Nat)
         (elseTarget : Nat) (elseArgs : List Nat)
  | ret  (val : Nat)
  deriving Repr, DecidableEq

def findSymNodeAux (target : SymNode) : List SymNode → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if x == target then some i else findSymNodeAux target xs (i + 1)

def findSymNodeAt (nodes : List SymNode) (target : SymNode) (i : Nat) : Option Nat :=
  findSymNodeAux target (nodes.drop i) i

theorem findSymNodeAt_eq (nodes : List SymNode) (target : SymNode) (i : Nat) :
    findSymNodeAt nodes target i =
      if h : i < nodes.length then
        if nodes[i] == target then some i else findSymNodeAt nodes target (i + 1)
      else
        none := by
  unfold findSymNodeAt
  by_cases h : i < nodes.length
  · rw [dite_eq_left h, List.drop_eq_getElem_cons h, findSymNodeAux]
  · rw [dite_eq_right h, List.drop_of_length_le (Nat.le_of_not_lt h), findSymNodeAux]

def arenaIntern (nodes : List SymNode) (node : SymNode) : List SymNode × Nat :=
  match findSymNodeAt nodes node 0 with
  | some idx => (nodes, idx)
  | none => (nodes ++ [node], nodes.length)

def arenaGetConst (nodes : List SymNode) (id : Nat) : Option (IntTy × UInt64) :=
  match nodes[id]? with
  | some (.const ty val) => some (ty, val)
  | _ => none

def isCommBinOp : BinOpV2 → Bool
  | .add | .and | .or | .xor | .eq | .ne => true
  | _ => false

inductive SymBinPlan where
  | existing (id : Nat)
  | const    (ty : IntTy) (val : UInt64)
  | node     (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat)
  deriving Repr, DecidableEq

def planSymBinary (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat) : SymBinPlan :=
  let lc := arenaGetConst nodes lhs
  let rc := arenaGetConst nodes rhs
  let resTy := op.resultTy opTy
  match lc, rc with
  | some (_, a), some (_, b) =>
      .const resTy (maskVal resTy (evalBinOpV2 op opTy a b))
  | _, _ =>
      if lhs == rhs then
        match op with
        | .sub | .xor => .const opTy 0
        | .and | .or => .existing lhs
        | .eq | .leU | .geU | .leS | .geS => .const .u32 1
        | .ne | .ltU | .gtU | .ltS | .gtS => .const .u32 0
        | _ =>
            let swap := isCommBinOp op && lc.isSome && rc.isNone
            let (nl, nr) := if swap then (rhs, lhs) else (lhs, rhs)
            .node op opTy nl nr
      else
        let swap := isCommBinOp op && lc.isSome && rc.isNone
        let (nl, nr, nlc, nrc) := if swap then (rhs, lhs, rc, lc) else (lhs, rhs, lc, rc)
        match nrc with
        | some (_, cRaw) =>
            let c := maskVal opTy cRaw
            let allOnes := opTy.mask
            let sh := c.toUInt32 &&& opTy.shiftMask
            match op with
            | .add | .sub | .xor => if c == 0 then .existing nl else .node op opTy nl nr
            | .or =>
                if c == 0 then .existing nl
                else if c == allOnes then .const opTy allOnes
                else .node op opTy nl nr
            | .and =>
                if c == 0 then .const opTy 0
                else if c == allOnes then .existing nl
                else .node op opTy nl nr
            | .shl | .shrU | .shrS => if sh == 0 then .existing nl else .node op opTy nl nr
            | _ => .node op opTy nl nr
        | none =>
            match nlc with
            | some (_, cRaw) =>
                if maskVal opTy cRaw == 0 then
                  match op with
                  | .shl | .shrU | .shrS => .const opTy 0
                  | _ => .node op opTy nl nr
                else .node op opTy nl nr
            | none => .node op opTy nl nr

def mkSymBinary (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat) :
    List SymNode × Nat :=
  match planSymBinary nodes op opTy lhs rhs with
  | .existing id => (nodes, id)
  | .const ty val => arenaIntern nodes (.const ty val)
  | .node op opTy nl nr => arenaIntern nodes (.binary op opTy nl nr)

def mkSymCast (nodes : List SymNode) (op : CastOp) (srcTy dstTy : IntTy) (src : Nat) :
    List SymNode × Nat :=
  match arenaGetConst nodes src with
  | some (_, v) => arenaIntern nodes (.const dstTy (maskVal dstTy (evalCastV2 op srcTy dstTy v)))
  | none =>
      if op == .bitcast && srcTy == dstTy then (nodes, src)
      else if op == .trunc then
        match nodes[src]? with
        | some (.cast innerOp innerSrcTy _ innerSrc) =>
            if (innerOp == .zext || innerOp == .sext) && innerSrcTy == dstTy then
              (nodes, innerSrc)
            else
              arenaIntern nodes (.cast op srcTy dstTy src)
        | _ => arenaIntern nodes (.cast op srcTy dstTy src)
      else
        arenaIntern nodes (.cast op srcTy dstTy src)

def mapSymIds (valMap : List Nat) (valDef : List Bool) : List Nat → Option (List Nat)
  | [] => some []
  | id :: rest =>
      match valMap[id]?, valDef[id]? with
      | some sid, some true =>
          match mapSymIds valMap valDef rest with
          | some srest => some (sid :: srest)
          | none => none
      | _, _ => none

def bindBlockSymParams (f : FunctionV2) :
    List SymNode → List Nat → Nat → List Nat → List Bool →
    Option (List SymNode × List Nat × List Bool)
  | nodes, [], _, vm, vd => some (nodes, vm, vd)
  | nodes, p :: ps, idx, vm, vd =>
      if p < vm.length && p < vd.length then
        match f.valueTypes[p]? with
        | some ty =>
            let (nodes', sid) := arenaIntern nodes (.param idx ty)
            bindBlockSymParams f nodes' ps (idx + 1) (vm.set p sid) (vd.set p true)
        | none => none
      else none

def symExecOneInstr (m : ModuleV2) (nodes : List SymNode) (instr : InstrV2)
    (vm : List Nat) (vd : List Bool) (effs : List SymEffect) :
    Option (List SymNode × List Nat × List Bool × List SymEffect) :=
  match instr with
  | .const dst ty val =>
      if dst < vm.length && dst < vd.length then
        let (nodes', sid) := arenaIntern nodes (.const ty (maskVal ty val))
        some (nodes', vm.set dst sid, vd.set dst true, effs)
      else none
  | .copy dst src =>
      if dst < vm.length && dst < vd.length then
        match vm[src]?, vd[src]? with
        | some sid, some true => some (nodes, vm.set dst sid, vd.set dst true, effs)
        | _, _ => none
      else none
  | .binary dst op opTy lhs rhs =>
      if dst < vm.length && dst < vd.length then
        match vm[lhs]?, vd[lhs]?, vm[rhs]?, vd[rhs]? with
        | some lsid, some true, some rsid, some true =>
            let (nodes', sid) := mkSymBinary nodes op opTy lsid rsid
            some (nodes', vm.set dst sid, vd.set dst true, effs)
        | _, _, _, _ => none
      else none
  | .cast dst op srcTy dstTy src =>
      if dst < vm.length && dst < vd.length then
        match vm[src]?, vd[src]? with
        | some ssid, some true =>
            let (nodes', sid) := mkSymCast nodes op srcTy dstTy ssid
            some (nodes', vm.set dst sid, vd.set dst true, effs)
        | _, _ => none
      else none
  | .load dst width signed dstTy addr =>
      if dst < vm.length && dst < vd.length then
        match vm[addr]?, vd[addr]? with
        | some asid, some true =>
            let effIdx := effs.length
            let effs' := effs ++ [.load width signed dstTy asid]
            let (nodes', sid) := arenaIntern nodes (.effectVal effIdx dstTy)
            some (nodes', vm.set dst sid, vd.set dst true, effs')
        | _, _ => none
      else none
  | .store width addr val =>
      match vm[addr]?, vd[addr]?, vm[val]?, vd[val]? with
      | some asid, some true, some vsid, some true =>
          some (nodes, vm, vd, effs ++ [.store width asid vsid])
      | _, _, _, _ => none
  | .call dst callee args =>
      if dst < vm.length && dst < vd.length then
        match m.functions[callee]?, mapSymIds vm vd args with
        | some cf, some sargs =>
            let effIdx := effs.length
            let effs' := effs ++ [.call callee sargs]
            let (nodes', sid) := arenaIntern nodes (.effectVal effIdx cf.retTy)
            some (nodes', vm.set dst sid, vd.set dst true, effs')
        | _, _ => none
      else none

def symExecInstrs (m : ModuleV2) :
    List SymNode → List InstrV2 → List Nat → List Bool → List SymEffect →
    Option (List SymNode × List Nat × List Bool × List SymEffect)
  | nodes, [], vm, vd, effs => some (nodes, vm, vd, effs)
  | nodes, i :: rest, vm, vd, effs =>
      match symExecOneInstr m nodes i vm vd effs with
      | some (nodes', vm', vd', effs') => symExecInstrs m nodes' rest vm' vd' effs'
      | none => none

def symExecBlock (m : ModuleV2) (f : FunctionV2) (b : BlockV2) (nodes : List SymNode) :
    Option (List SymNode × List SymEffect × CanonTerm) :=
  let n := f.valueTypes.length
  match bindBlockSymParams f nodes b.params 0 (List.replicate n 0) (List.replicate n false) with
  | none => none
  | some (nodes1, vm1, vd1) =>
      match symExecInstrs m nodes1 b.instrs vm1 vd1 [] with
      | none => none
      | some (nodes2, vm2, vd2, effs) =>
          match b.term with
          | .jump target args =>
              match mapSymIds vm2 vd2 args with
              | some sargs => some (nodes2, effs, .jump target sargs)
              | none => none
          | .brIf cond tt ta et ea =>
              match vm2[cond]?, vd2[cond]?, mapSymIds vm2 vd2 ta, mapSymIds vm2 vd2 ea with
              | some sc, some true, some sta, some sea =>
                  match arenaGetConst nodes2 sc with
                  | some (_, cv) =>
                      if cv != 0 then some (nodes2, effs, .jump tt sta)
                      else some (nodes2, effs, .jump et sea)
                  | none =>
                      if tt == et && sta == sea then some (nodes2, effs, .jump tt sta)
                      else some (nodes2, effs, .brIf sc tt sta et sea)
              | _, _, _, _ => none
          | .ret val =>
              match vm2[val]?, vd2[val]? with
              | some sv, some true => some (nodes2, effs, .ret sv)
              | _, _ => none

def paramTypesMatch (f1 : FunctionV2) (p1 : List Nat) (f2 : FunctionV2) (p2 : List Nat) : Bool :=
  p1.length == p2.length &&
  (p1.zip p2).all (fun (a, b) =>
    match f1.valueTypes[a]?, f2.valueTypes[b]? with
    | some t1, some t2 => t1 == t2
    | _, _ => false)

def validateOptBlockPair (origM : ModuleV2) (origF : FunctionV2) (origB : BlockV2)
    (optM : ModuleV2) (optF : FunctionV2) (optB : BlockV2) : Bool :=
  if !paramTypesMatch origF origB.params optF optB.params then false
  else
    match symExecBlock origM origF origB [] with
    | none => false
    | some (nodes1, origEff, origTerm) =>
        match symExecBlock optM optF optB nodes1 with
        | none => false
        | some (_, optEff, optTerm) => origEff == optEff && origTerm == optTerm

def validateIrOpt (orig opt : ModuleV2) : Bool :=
  validateModuleV2 orig &&
  validateModuleV2 opt &&
  orig.memSize == opt.memSize &&
  orig.entryFunc == opt.entryFunc &&
  orig.functions.length == opt.functions.length &&
  (orig.functions.zip opt.functions).all (fun (origF, optF) =>
    origF.paramCount == optF.paramCount &&
    origF.retTy == optF.retTy &&
    origF.blocks.length == optF.blocks.length &&
    (origF.blocks.zip optF.blocks).all (fun (origB, optB) =>
      validateOptBlockPair orig origF origB opt optF optB))

end Magnetite.MiniIRv2.OptValidator
