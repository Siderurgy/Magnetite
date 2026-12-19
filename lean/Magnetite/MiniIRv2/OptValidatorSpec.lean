import Magnetite.MiniIRv2.Spec

/-!
# Gate 1 — Witness-Driven MiniIR v2 IR Optimizer Translation Validator Specification (Lean 4)

Clean Lean 4 model of `crates/magnetite-v2-validator/src/ir_opt.rs`, used as the
specification target for:
1. Soundness & active call-stack peak preservation (`Magnetite.Proofs.V2OptValidator`)
2. Target-independent branch provenance soundness & completeness
3. Direct Aeneas refinement (`Magnetite.Proofs.V2IrOptRefinement`)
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

/-- Per-block Gate 1 optimization witness rule (extensible for future CFG/loop passes). -/
inductive OptBlockRule where
  | dead
  | foldedTrampoline
  | live (optBlock : Nat) (edge1Hops : List Nat) (edge2Hops : List Nat)
  deriving Repr, DecidableEq

structure OptFuncCert where
  blocks : List OptBlockRule
  deriving Repr, DecidableEq

structure OptCert where
  funcs : List OptFuncCert
  deriving Repr, DecidableEq

/-- Target-independent Gate 1 provenance classification for a `TermV2.brIf` in `orig`. -/
inductive IrBranchOutcome where
  | surviving (optBlock : Nat)
  | constantFolded (taken : Bool)
  | sameTargetFolded
  | jumpThreaded
  | deadBlock
  deriving Repr, DecidableEq

structure IrBranchProvenance where
  funcIdx   : Nat
  origBlock : Nat
  outcome   : IrBranchOutcome
  deriving Repr, DecidableEq

def identityOptFuncCert (f : FunctionV2) : OptFuncCert :=
  { blocks := (List.range f.blocks.length).map (fun bi => .live bi [] []) }

def identityOptCert (m : ModuleV2) : OptCert :=
  { funcs := m.functions.map identityOptFuncCert }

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

def canonicalizeCmpOp (op : BinOpV2) (lhs rhs : Nat) : BinOpV2 × Nat × Nat :=
  match op with
  | .gtU => (.ltU, rhs, lhs)
  | .geU => (.leU, rhs, lhs)
  | .gtS => (.ltS, rhs, lhs)
  | .geS => (.leS, rhs, lhs)
  | _    => (op, lhs, rhs)

def shouldSwapComm (op : BinOpV2) (lcSome rcSome : Bool) (lhs rhs : Nat) : Bool :=
  if !isCommBinOp op then false
  else if rcSome then false
  else if lcSome then true
  else decide (lhs > rhs)

inductive SymBinPlan where
  | existing     (id : Nat)
  | const        (ty : IntTy) (val : UInt64)
  | reassocConst (op : BinOpV2) (opTy : IntTy) (base : Nat) (c : UInt64)
  | node         (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat)
  deriving Repr, DecidableEq

def tryReassocRightConst (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy)
    (nl : Nat) (c2 : UInt64) : Option SymBinPlan :=
  let allOnes := opTy.mask
  match nodes[nl]? with
  | some (.binary innerOp innerTy x y) =>
      if innerTy != opTy then none
      else
        match arenaGetConst nodes y with
        | none => none
        | some (_, raw) =>
            let c1 := maskVal opTy raw
            match op with
            | .add =>
                match innerOp with
                | .add =>
                    let comb := maskVal opTy (evalBinOpV2 .add opTy c1 c2)
                    if comb == 0 then some (.existing x)
                    else some (.reassocConst .add opTy x comb)
                | .sub =>
                    let diff := maskVal opTy (evalBinOpV2 .sub opTy c2 c1)
                    if diff == 0 then some (.existing x)
                    else some (.reassocConst .add opTy x diff)
                | _ => none
            | .sub =>
                match innerOp with
                | .add =>
                    let diff := maskVal opTy (evalBinOpV2 .sub opTy c1 c2)
                    if diff == 0 then some (.existing x)
                    else some (.reassocConst .add opTy x diff)
                | .sub =>
                    let sum := maskVal opTy (evalBinOpV2 .add opTy c1 c2)
                    if sum == 0 then some (.existing x)
                    else some (.reassocConst .sub opTy x sum)
                | _ => none
            | .xor =>
                match innerOp with
                | .xor =>
                    let comb := maskVal opTy (evalBinOpV2 .xor opTy c1 c2)
                    if comb == 0 then some (.existing x)
                    else some (.reassocConst .xor opTy x comb)
                | _ => none
            | .and =>
                match innerOp with
                | .and =>
                    let comb := maskVal opTy (evalBinOpV2 .and opTy c1 c2)
                    if comb == 0 then some (.const opTy 0)
                    else if comb == allOnes then some (.existing x)
                    else some (.reassocConst .and opTy x comb)
                | _ => none
            | .or =>
                match innerOp with
                | .or =>
                    let comb := maskVal opTy (evalBinOpV2 .or opTy c1 c2)
                    if comb == 0 then some (.existing x)
                    else if comb == allOnes then some (.const opTy allOnes)
                    else some (.reassocConst .or opTy x comb)
                | _ => none
            | _ => none
  | _ => none

def tryVarCancelLeft (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy)
    (nl nr : Nat) : Option SymBinPlan :=
  match nodes[nl]? with
  | some (.binary iop ity x y) =>
      if ity != opTy then none
      else
        match op with
        | .sub =>
            match iop with
            | .add => if nr == y then some (.existing x) else if nr == x then some (.existing y) else none
            | _ => none
        | .add =>
            match iop with
            | .sub => if nr == y then some (.existing x) else none
            | _ => none
        | .xor =>
            match iop with
            | .xor => if nr == y then some (.existing x) else if nr == x then some (.existing y) else none
            | _ => none
        | .and =>
            match iop with
            | .and => if nr == y || nr == x then some (.existing nl) else none
            | _ => none
        | .or =>
            match iop with
            | .or => if nr == y || nr == x then some (.existing nl) else none
            | _ => none
        | _ => none
  | _ => none

def tryVarCancelRight (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy)
    (nl nr : Nat) : Option SymBinPlan :=
  match nodes[nr]? with
  | some (.binary iop ity x y) =>
      if ity != opTy then none
      else
        match op with
        | .add =>
            match iop with
            | .sub => if nl == y then some (.existing x) else none
            | _ => none
        | .xor =>
            match iop with
            | .xor => if nl == y then some (.existing x) else if nl == x then some (.existing y) else none
            | _ => none
        | .and =>
            match iop with
            | .and => if nl == y || nl == x then some (.existing nr) else none
            | _ => none
        | .or =>
            match iop with
            | .or => if nl == y || nl == x then some (.existing nr) else none
            | _ => none
        | _ => none
  | _ => none

def tryVarCancel (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy)
    (nl nr : Nat) : Option SymBinPlan :=
  match tryVarCancelLeft nodes op opTy nl nr with
  | some p => some p
  | none => tryVarCancelRight nodes op opTy nl nr

def planSymBinaryAfterComm (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy)
    (nl nr : Nat) (nlc nrc : Option (IntTy × UInt64)) : SymBinPlan :=
  let rightRes : Option SymBinPlan :=
    match nrc with
    | some (_, cRaw) =>
        let c := maskVal opTy cRaw
        let allOnes := opTy.mask
        let sh := c.toUInt32 &&& opTy.shiftMask
        let idRes : Option SymBinPlan :=
          match op with
          | .add | .sub | .xor => if c == 0 then some (.existing nl) else none
          | .or =>
              if c == 0 then some (.existing nl)
              else if c == allOnes then some (.const opTy allOnes)
              else none
          | .and =>
              if c == 0 then some (.const opTy 0)
              else if c == allOnes then some (.existing nl)
              else none
          | .shl | .shrU | .shrS => if sh == 0 then some (.existing nl) else none
          | _ => none
        match idRes with
        | some p => some p
        | none => tryReassocRightConst nodes op opTy nl c
    | none => none
  match rightRes with
  | some p => p
  | none =>
      let leftRes : Option SymBinPlan :=
        match nlc with
        | some (_, cRaw) =>
            if maskVal opTy cRaw == 0 then
              match op with
              | .shl | .shrU | .shrS => some (.const opTy 0)
              | _ => none
            else none
        | none => none
      match leftRes with
      | some p => p
      | none =>
          match tryVarCancel nodes op opTy nl nr with
          | some p => p
          | none => .node op opTy nl nr

def planSymBinary (nodes : List SymNode) (rawOp : BinOpV2) (opTy : IntTy)
    (rawLhs rawRhs : Nat) : SymBinPlan :=
  let (op, lhs, rhs) := canonicalizeCmpOp rawOp rawLhs rawRhs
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
            if shouldSwapComm op lc.isSome rc.isSome lhs rhs then
              planSymBinaryAfterComm nodes op opTy rhs lhs rc lc
            else
              planSymBinaryAfterComm nodes op opTy lhs rhs lc rc
      else
        if shouldSwapComm op lc.isSome rc.isSome lhs rhs then
          planSymBinaryAfterComm nodes op opTy rhs lhs rc lc
        else
          planSymBinaryAfterComm nodes op opTy lhs rhs lc rc

def mkSymBinary (nodes : List SymNode) (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat) :
    List SymNode × Nat :=
  match planSymBinary nodes op opTy lhs rhs with
  | .existing id => (nodes, id)
  | .const ty val => arenaIntern nodes (.const ty val)
  | .reassocConst rop rty base c =>
      let (nodes1, cid) := arenaIntern nodes (.const rty c)
      arenaIntern nodes1 (.binary rop rty base cid)
  | .node nop nty nl nr => arenaIntern nodes (.binary nop nty nl nr)

inductive SymCastPlan where
  | existing (id : Nat)
  | const    (ty : IntTy) (val : UInt64)
  | node     (op : CastOp) (srcTy dstTy : IntTy) (src : Nat)
  deriving Repr, DecidableEq

def planSymCast (nodes : List SymNode) (op : CastOp) (srcTy dstTy : IntTy) (src : Nat) :
    SymCastPlan :=
  match arenaGetConst nodes src with
  | some (_, v) => .const dstTy (maskVal dstTy (evalCastV2 op srcTy dstTy v))
  | none =>
      if op == .bitcast && srcTy == dstTy then .existing src
      else
        match nodes[src]? with
        | some (.cast innerOp innerSrcTy innerDstTy innerSrc) =>
            if innerDstTy == srcTy then
              match op with
              | .trunc =>
                  match innerOp with
                  | .zext | .sext =>
                      if innerSrcTy == dstTy then .existing innerSrc
                      else .node op srcTy dstTy src
                  | .trunc =>
                      if dstTy.bitWidth < srcTy.bitWidth && srcTy.bitWidth < innerSrcTy.bitWidth then
                        .node .trunc innerSrcTy dstTy innerSrc
                      else .node op srcTy dstTy src
                  | .bitcast => .node op srcTy dstTy src
              | .bitcast =>
                  match innerOp with
                  | .bitcast =>
                      if innerSrcTy == dstTy then .existing innerSrc
                      else .node op srcTy dstTy src
                  | _ => .node op srcTy dstTy src
              | .zext =>
                  match innerOp with
                  | .zext =>
                      if innerSrcTy.bitWidth < srcTy.bitWidth && srcTy.bitWidth < dstTy.bitWidth then
                        .node .zext innerSrcTy dstTy innerSrc
                      else .node op srcTy dstTy src
                  | _ => .node op srcTy dstTy src
              | .sext =>
                  match innerOp with
                  | .sext =>
                      if innerSrcTy.bitWidth < srcTy.bitWidth && srcTy.bitWidth < dstTy.bitWidth then
                        .node .sext innerSrcTy dstTy innerSrc
                      else .node op srcTy dstTy src
                  | _ => .node op srcTy dstTy src
            else .node op srcTy dstTy src
        | _ => .node op srcTy dstTy src

def mkSymCast (nodes : List SymNode) (op : CastOp) (srcTy dstTy : IntTy) (src : Nat) :
    List SymNode × Nat :=
  match planSymCast nodes op srcTy dstTy src with
  | .existing id => (nodes, id)
  | .const ty val => arenaIntern nodes (.const ty val)
  | .node cop sty dty s => arenaIntern nodes (.cast cop sty dty s)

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

def bindBlockSymArgs :
    List Nat → List Nat → List Nat → List Bool → Option (List Nat × List Bool)
  | [], _, vm, vd => some (vm, vd)
  | _ :: _, [], _, _ => none
  | p :: ps, s :: ss, vm, vd =>
      if p < vm.length && p < vd.length then
        bindBlockSymArgs ps ss (vm.set p s) (vd.set p true)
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

def symExecBlockBody (m : ModuleV2) (b : BlockV2) (nodes : List SymNode)
    (vm : List Nat) (vd : List Bool) :
    Option (List SymNode × List SymEffect × CanonTerm) :=
  match symExecInstrs m nodes b.instrs vm vd [] with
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
      -- Gate 1 has no trap case in the verified spec yet: reject rather than certify a
      -- partially modelled abort (mirrors `sym_exec_block_body` in the extracted validator).
      | .trap => none

def symExecBlock (m : ModuleV2) (f : FunctionV2) (b : BlockV2) (nodes : List SymNode) :
    Option (List SymNode × List SymEffect × CanonTerm) :=
  let n := f.valueTypes.length
  match bindBlockSymParams f nodes b.params 0 (List.replicate n 0) (List.replicate n false) with
  | none => none
  | some (nodes1, vm1, vd1) => symExecBlockBody m b nodes1 vm1 vd1

def symExecBlockWithArgs (m : ModuleV2) (f : FunctionV2) (b : BlockV2)
    (nodes : List SymNode) (argSids : List Nat) :
    Option (List SymNode × List SymEffect × CanonTerm) :=
  if b.params.length != argSids.length then none
  else
    let n := f.valueTypes.length
    match bindBlockSymArgs b.params argSids (List.replicate n 0) (List.replicate n false) with
    | none => none
    | some (vm1, vd1) => symExecBlockBody m b nodes vm1 vd1

def isDeadRule : OptBlockRule → Bool
  | .dead => true
  | _ => false

def isEntryRuleOk : OptBlockRule → Bool
  | .live ob _ _ => ob == 0
  | _ => false

def lookupLiveOptBlock (fcert : OptFuncCert) (origBlock : Nat) : Option Nat :=
  match fcert.blocks[origBlock]? with
  | some (.live ob _ _) => some ob
  | _ => none

def resolveEdgeHops (origM : ModuleV2) (origF : FunctionV2) (fcert : OptFuncCert) :
    List SymNode → Nat → List Nat → List Nat → Option (List SymNode × Nat × List Nat)
  | nodes, target, sargs, [] => some (nodes, target, sargs)
  | nodes, target, sargs, hop :: rest =>
      if target != hop then none
      else
        match origF.blocks[hop]?, fcert.blocks[hop]? with
        | some hopB, some rule =>
            if isDeadRule rule then none
            else
              match symExecBlockWithArgs origM origF hopB nodes sargs with
              | some (nodes', [], .jump nextT nextArgs) =>
                  resolveEdgeHops origM origF fcert nodes' nextT nextArgs rest
              | _ => none
        | _, _ => none

def remapOrigTerm (origM : ModuleV2) (origF : FunctionV2) (fcert : OptFuncCert)
    (nodes : List SymNode) (origTerm : CanonTerm) (edge1Hops edge2Hops : List Nat) :
    Option (List SymNode × CanonTerm) :=
  match origTerm with
  | .ret val =>
      if edge1Hops.isEmpty && edge2Hops.isEmpty then some (nodes, .ret val)
      else none
  | .jump target args =>
      if !edge2Hops.isEmpty then none
      else
        match resolveEdgeHops origM origF fcert nodes target args edge1Hops with
        | none => none
        | some (nodes1, destOrig, destArgs) =>
            match lookupLiveOptBlock fcert destOrig with
            | none => none
            | some destOpt => some (nodes1, .jump destOpt destArgs)
  | .brIf cond tt ta et ea =>
      match resolveEdgeHops origM origF fcert nodes tt ta edge1Hops with
      | none => none
      | some (nodes1, ttOrig, ttArgs) =>
          match lookupLiveOptBlock fcert ttOrig with
          | none => none
          | some ttOpt =>
              match resolveEdgeHops origM origF fcert nodes1 et ea edge2Hops with
              | none => none
              | some (nodes2, etOrig, etArgs) =>
                  match lookupLiveOptBlock fcert etOrig with
                  | none => none
                  | some etOpt =>
                      if ttOpt == etOpt && ttArgs == etArgs then
                        some (nodes2, .jump ttOpt ttArgs)
                      else
                        some (nodes2, .brIf cond ttOpt ttArgs etOpt etArgs)

def paramTypesMatch (f1 : FunctionV2) (p1 : List Nat) (f2 : FunctionV2) (p2 : List Nat) : Bool :=
  p1.length == p2.length &&
  (p1.zip p2).all (fun (a, b) =>
    match f1.valueTypes[a]?, f2.valueTypes[b]? with
    | some t1, some t2 => t1 == t2
    | _, _ => false)

def validateOptLiveBlock (origM : ModuleV2) (origF : FunctionV2) (origB : BlockV2)
    (optM : ModuleV2) (optF : FunctionV2) (fcert : OptFuncCert)
    (optBlock : Nat) (edge1Hops edge2Hops : List Nat) : Bool :=
  match optF.blocks[optBlock]? with
  | none => false
  | some optB =>
      if !paramTypesMatch origF origB.params optF optB.params then false
      else
        match symExecBlock origM origF origB [] with
        | none => false
        | some (nodes1, origEff, origTerm) =>
            match remapOrigTerm origM origF fcert nodes1 origTerm edge1Hops edge2Hops with
            | none => false
            | some (nodes2, mappedOrigTerm) =>
                match symExecBlock optM optF optB nodes2 with
                | none => false
                | some (_, optEff, optTerm) =>
                    origEff == optEff && mappedOrigTerm == optTerm

def isHopReferencedInLiveRules (fcert : OptFuncCert) (bi : Nat) : Bool :=
  fcert.blocks.any (fun rule =>
    match rule with
    | .live _ h1 h2 => h1.contains bi || h2.contains bi
    | _ => false)

def validateOptBlockRule (origM : ModuleV2) (origF : FunctionV2)
    (optM : ModuleV2) (optF : FunctionV2) (fcert : OptFuncCert)
    (bi : Nat) (rule : OptBlockRule) : Bool :=
  match rule with
  | .dead => decide (bi > 0)
  | .foldedTrampoline => decide (bi > 0) && isHopReferencedInLiveRules fcert bi
  | .live ob h1 h2 =>
      match origF.blocks[bi]? with
      | some origB => validateOptLiveBlock origM origF origB optM optF fcert ob h1 h2
      | none => false

def validateOptBlocksAt (origM : ModuleV2) (origF : FunctionV2)
    (optM : ModuleV2) (optF : FunctionV2) (fcert : OptFuncCert) :
    Nat → List OptBlockRule → Bool
  | _, [] => true
  | bi, rule :: rest =>
      validateOptBlockRule origM origF optM optF fcert bi rule &&
      validateOptBlocksAt origM origF optM optF fcert (bi + 1) rest

def validateIrOpt (orig opt : ModuleV2) (cert : OptCert) : Bool :=
  validateModuleV2 orig &&
  validateModuleV2 opt &&
  orig.memSize == opt.memSize &&
  orig.entryFunc == opt.entryFunc &&
  orig.functions.length == opt.functions.length &&
  cert.funcs.length == orig.functions.length &&
  ((orig.functions.zip opt.functions).zip cert.funcs).all (fun ((origF, optF), fcert) =>
    origF.paramCount == optF.paramCount &&
    origF.retTy == optF.retTy &&
    fcert.blocks.length == origF.blocks.length &&
    !origF.blocks.isEmpty &&
    !optF.blocks.isEmpty &&
    (match fcert.blocks[0]? with | some r => isEntryRuleOk r | none => false) &&
    validateOptBlocksAt orig origF opt optF fcert 0 fcert.blocks)

/-! ### Target-Independent Gate 1 Branch Provenance Extraction -/

def isBrIfTerm : TermV2 → Bool
  | .brIf _ _ _ _ _ => true
  | _ => false

def classifyOrigBrIfCond (origM : ModuleV2) (origF : FunctionV2) (origB : BlockV2) :
    Option IrBranchOutcome :=
  match origB.term with
  | .brIf cond tt ta et ea =>
      let n := origF.valueTypes.length
      match bindBlockSymParams origF [] origB.params 0 (List.replicate n 0) (List.replicate n false) with
      | none => none
      | some (nodes1, vm1, vd1) =>
          match symExecInstrs origM nodes1 origB.instrs vm1 vd1 [] with
          | none => none
          | some (nodes2, vm2, vd2, _) =>
              match vm2[cond]?, vd2[cond]?, mapSymIds vm2 vd2 ta, mapSymIds vm2 vd2 ea with
              | some sc, some true, some sta, some sea =>
                  match arenaGetConst nodes2 sc with
                  | some (_, cv) => some (.constantFolded (cv != 0))
                  | none =>
                      if tt == et && sta == sea then some .sameTargetFolded
                      else some .jumpThreaded
              | _, _, _, _ => none
  | _ => none

def classifyBlockBrIfRule (orig : ModuleV2) (origF : FunctionV2) (origB : BlockV2)
    (optF : FunctionV2) (rule : OptBlockRule) : Option IrBranchOutcome :=
  match rule with
  | .dead => some .deadBlock
  | .foldedTrampoline => classifyOrigBrIfCond orig origF origB
  | .live ob _ _ =>
      match optF.blocks[ob]? with
      | none => none
      | some optB =>
          if isBrIfTerm optB.term then some (.surviving ob)
          else
            match classifyOrigBrIfCond orig origF origB with
            | some (.constantFolded taken) => some (.constantFolded taken)
            | some _ => some .sameTargetFolded
            | none => none

def extractIrBranchesBlocksAux (orig : ModuleV2) (origF optF : FunctionV2)
    (fcert : OptFuncCert) (fi : Nat) :
    Nat → List BlockV2 → Option (List IrBranchProvenance)
  | _, [] => some []
  | bi, origB :: rest =>
      if !isBrIfTerm origB.term then
        extractIrBranchesBlocksAux orig origF optF fcert fi (bi + 1) rest
      else
        match fcert.blocks[bi]? with
        | none => none
        | some rule =>
            match classifyBlockBrIfRule orig origF origB optF rule with
            | none => none
            | some outcome =>
                match extractIrBranchesBlocksAux orig origF optF fcert fi (bi + 1) rest with
                | none => none
                | some tail => some ({ funcIdx := fi, origBlock := bi, outcome } :: tail)

def extractIrBranchesFuncsAux (orig opt : ModuleV2) (cert : OptCert) :
    Nat → List FunctionV2 → Option (List IrBranchProvenance)
  | _, [] => some []
  | fi, origF :: rest =>
      match opt.functions[fi]?, cert.funcs[fi]? with
      | some optF, some fcert =>
          match extractIrBranchesBlocksAux orig origF optF fcert fi 0 origF.blocks with
          | none => none
          | some head =>
              match extractIrBranchesFuncsAux orig opt cert (fi + 1) rest with
              | none => none
              | some tail => some (head ++ tail)
      | _, _ => none

def extractIrBranchProvenance (orig opt : ModuleV2) (cert : OptCert) :
    Option (List IrBranchProvenance) :=
  if !validateIrOpt orig opt cert then none
  else extractIrBranchesFuncsAux orig opt cert 0 orig.functions

end Magnetite.MiniIRv2.OptValidator
