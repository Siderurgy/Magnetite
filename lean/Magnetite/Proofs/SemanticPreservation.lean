import Magnetite.MiniIR.Spec
import Magnetite.Wasm.Syntax
import Magnetite.Wasm.Validate
import Magnetite.Wasm.Semantics
import Magnetite.Compiler.Spec

/-
  Magnetite Milestone 1 — Validation, Instantiation, Termination, Bounds, and Semantic Preservation.

  Establishes for every supported `MiniIR` module `m` compiled to `wm`:
  1. `ValidProfileModule wm` (validates under the pinned WebAssembly Core 1.0 profile);
  2. `instantiate emptyEnv wm = some inst` with zero instantiation effects;
  3. For every admitted input vector `args` (`args.length = f.paramCount`),
     invoking the exported function terminates within `fuel = 3 * nodeCount f.body + 1`,
     takes at most `2 * nodeCount f.body` dynamic steps,
     produces no traps and no external effects (`effects = []`),
     agrees identically with `MiniIR.evalModule m args`,
     and respects explicit static bounds on locals (`≤ 20`), operand-stack depth
     (`≤ stackDepth f.body ≤ 64`), and control nesting (`≤ 1 + controlDepth f.body ≤ 33`).
-/

namespace Magnetite.Proofs.SemanticPreservation

open Magnetite.MiniIR
open Magnetite.Wasm
open Magnetite.Wasm.Validate
open Magnetite.Wasm.Semantics
open Magnetite.Compiler

private theorem replicate_append_replicate {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem nodeCount_pos (e : MiniIR.Expr) : 1 ≤ nodeCount e := by
  cases e <;> simp [nodeCount] <;> omega

private theorem stackDepth_pos (totalLocals : Nat) (e : MiniIR.Expr)
    (hwf : ExprWellFormed totalLocals e) :
    1 ≤ stackDepth e := by
  induction e with
  | const _ => simp [stackDepth]
  | localGet _ => simp [stackDepth]
  | localLet _ v b ihv _ =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      have h1 := ihv hwf.1.2
      simp [stackDepth]; omega
  | binary _ l r ihl _ =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      have h1 := ihl hwf.1.2
      simp [stackDepth]; omega
  | ifElse c _ _ ihc _ _ =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      have h1 := ihc hwf.1.1
      simp [stackDepth]; omega
  | unsupported _ =>
      simp [ExprWellFormed, exprWellFormedB] at hwf

/-! ### Part 1: Static Profile Validation -/

theorem validateInstrs_append (locals : List ValType) (ctrlLevel : Nat)
    (st st1 st2 : ValidState) (xs ys : List Instr)
    (hx : validateInstrs locals ctrlLevel st xs = some st1)
    (hy : validateInstrs locals ctrlLevel st1 ys = some st2) :
    validateInstrs locals ctrlLevel st (xs ++ ys) = some st2 := by
  induction xs generalizing st with
  | nil =>
      simp [validateInstrs] at hx
      subst hx
      exact hy
  | cons x xs ih =>
      simp only [List.cons_append, validateInstrs, Option.bind_eq_bind] at hx ⊢
      cases hstep : validateInstr locals ctrlLevel st x with
      | none => simp [hstep] at hx
      | some stm =>
          simp only [hstep, Option.bind_some] at hx ⊢
          exact ih stm hx

/-- Every well-formed MiniIR expression compiles to an instruction sequence that validates
    with exact stack discipline and static bounds on operand-stack depth and control nesting. -/
theorem validateInstrs_compileExpr
    (totalLocals ctrlLevel : Nat) (e : MiniIR.Expr) (instrs : List Instr) (st : ValidState)
    (hwf : ExprWellFormed totalLocals e)
    (hcomp : compileExpr e = some instrs) :
    ∃ st',
      validateInstrs (List.replicate totalLocals .i32) ctrlLevel st instrs = some st' ∧
      st'.stack = .i32 :: st.stack ∧
      st'.maxStack ≤ max st.maxStack (st.stack.length + stackDepth e) ∧
      st'.maxCtrl ≤ max st.maxCtrl (controlDepth e) := by
  induction e generalizing ctrlLevel instrs st with
  | const v =>
      simp [compileExpr] at hcomp; subst hcomp
      refine ⟨{ stack := .i32 :: st.stack,
                maxStack := max st.maxStack (st.stack.length + 1),
                maxCtrl := st.maxCtrl },
              by simp [validateInstrs, validateInstr], rfl, ?_, ?_⟩
      · simp [stackDepth]
      · simp [controlDepth]
  | localGet idx =>
      simp [ExprWellFormed, exprWellFormedB] at hwf
      simp [compileExpr] at hcomp; subst hcomp
      have hget : (List.replicate totalLocals ValType.i32)[idx]? = some .i32 := by
        rw [List.getElem?_eq_getElem (by simp [hwf]), List.getElem_replicate]
      refine ⟨{ stack := .i32 :: st.stack,
                maxStack := max st.maxStack (st.stack.length + 1),
                maxCtrl := st.maxCtrl },
              by simp [validateInstrs, validateInstr, hget], rfl, ?_, ?_⟩
      · simp [stackDepth]
      · simp [controlDepth]
  | localLet idx val body ihv ihb =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hidx, hval⟩, hbody⟩
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcv : compileExpr val with
      | none => simp [hcv] at hcomp
      | some vi =>
          simp only [hcv, Option.bind_some] at hcomp
          cases hcb : compileExpr body with
          | none => simp [hcb] at hcomp
          | some bi =>
              simp only [hcb, Option.bind_some, Option.some.injEq] at hcomp
              subst hcomp
              rcases ihv ctrlLevel vi st hval hcv with ⟨st1, hval1, hstk1, hmstk1, hmctl1⟩
              have hget : (List.replicate totalLocals ValType.i32)[idx]? = some .i32 := by
                rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_replicate]
              let stSet : ValidState := { stack := st.stack, maxStack := st1.maxStack, maxCtrl := st1.maxCtrl }
              have hset : validateInstrs (List.replicate totalLocals .i32) ctrlLevel st1 [.localSet idx] = some stSet := by
                simp [validateInstrs, validateInstr, hstk1, hget, stSet]
              rcases ihb ctrlLevel bi stSet hbody hcb with ⟨st2, hval2, hstk2, hmstk2, hmctl2⟩
              refine ⟨st2, ?_, hstk2, ?_, ?_⟩
              · exact validateInstrs_append _ _ st stSet st2 (vi ++ [.localSet idx]) bi
                  (validateInstrs_append _ _ st st1 stSet vi [.localSet idx] hval1 hset) hval2
              · simp only [stSet, stackDepth] at hmstk2 ⊢; omega
              · simp only [stSet, controlDepth] at hmctl2 ⊢; omega
  | binary op l r ihl ihr =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨_, hl⟩, hr⟩
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcl : compileExpr l with
      | none => simp [hcl] at hcomp
      | some li =>
          simp only [hcl, Option.bind_some] at hcomp
          cases hcr : compileExpr r with
          | none => simp [hcr] at hcomp
          | some ri =>
              simp only [hcr, Option.bind_some] at hcomp
              cases hop : compileBinOp op with
              | none => simp [hop] at hcomp
              | some wop =>
                  simp only [hop, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  rcases ihl ctrlLevel li st hl hcl with ⟨st1, hval1, hstk1, hmstk1, hmctl1⟩
                  rcases ihr ctrlLevel ri st1 hr hcr with ⟨st2, hval2, hstk2, hmstk2, hmctl2⟩
                  let stBin : ValidState := { stack := .i32 :: st.stack, maxStack := st2.maxStack, maxCtrl := st2.maxCtrl }
                  have hbin : validateInstrs (List.replicate totalLocals .i32) ctrlLevel st2 [.binop wop] = some stBin := by
                    simp [validateInstrs, validateInstr, hstk2, hstk1, stBin]
                  refine ⟨stBin, ?_, rfl, ?_, ?_⟩
                  · exact validateInstrs_append _ _ st st2 stBin (li ++ ri) [.binop wop]
                      (validateInstrs_append _ _ st st1 st2 li ri hval1 hval2) hbin
                  · simp only [stBin, hstk1, List.length_cons, stackDepth] at hmstk2 ⊢; omega
                  · simp only [stBin, controlDepth] at hmctl2 ⊢; omega
  | ifElse c t e ihc iht ihe =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht⟩, he⟩
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcc : compileExpr c with
      | none => simp [hcc] at hcomp
      | some ci =>
          simp only [hcc, Option.bind_some] at hcomp
          cases hct : compileExpr t with
          | none => simp [hct] at hcomp
          | some ti =>
              simp only [hct, Option.bind_some] at hcomp
              cases hce : compileExpr e with
              | none => simp [hce] at hcomp
              | some ei =>
                  simp only [hce, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  rcases ihc ctrlLevel ci st hc hcc with ⟨st1, hval1, hstk1, hmstk1, hmctl1⟩
                  let bInit : ValidState := { stack := [], maxStack := 0, maxCtrl := 0 }
                  rcases iht (ctrlLevel + 1) ti bInit ht hct with ⟨stT, hvalT, hstkT, hmstkT, hmctlT⟩
                  rcases ihe (ctrlLevel + 1) ei bInit he hce with ⟨stE, hvalE, hstkE, hmstkE, hmctlE⟩
                  let stIf : ValidState := {
                    stack := .i32 :: st.stack
                    maxStack := max st1.maxStack (max (st.stack.length + max stT.maxStack stE.maxStack) (st.stack.length + 1))
                    maxCtrl := max st1.maxCtrl (1 + max stT.maxCtrl stE.maxCtrl)
                  }
                  have hif : validateInstrs (List.replicate totalLocals .i32) ctrlLevel st1 [.ifElse (.val .i32) ti ei] = some stIf := by
                    simp [validateInstrs, validateInstr, hstk1, bInit, hvalT, hvalE, hstkT, hstkE, stIf]
                  have hcPos : 1 ≤ stackDepth c := stackDepth_pos totalLocals c hc
                  refine ⟨stIf, validateInstrs_append _ _ st st1 stIf ci [.ifElse (.val .i32) ti ei] hval1 hif, rfl, ?_, ?_⟩
                  · simp only [bInit, List.length_nil, Nat.zero_add] at hmstkT hmstkE
                    simp only [stIf, stackDepth]
                    omega
                  · simp only [bInit] at hmctlT hmctlE
                    simp only [stIf, controlDepth]
                    omega
  | unsupported _ =>
      simp [ExprWellFormed, exprWellFormedB] at hwf

/-- Every module produced by `compileToWasm` validates under the pinned WebAssembly Core 1.0 profile. -/
theorem validateModuleProfile_compiled
    (m : MiniIR.Module) (wm : Wasm.Module)
    (hcomp : compileToWasm m = some wm) :
    ValidProfileModule wm := by
  have hsupp : SupportedModule m := (compileToWasm_isSome_iff m).mp (by simp [hcomp])
  rcases hsupp with ⟨hver, hfeat, f, hfs, hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
  unfold compileToWasm at hcomp
  have hnameB : isValidExportName f.name = true := hname
  have hwfB : exprWellFormedB (f.paramCount + f.localCount) f.body = true := hwf
  have hparN : ¬(f.paramCount > maxParams) := by omega
  have hlocN : ¬(f.localCount > maxExtraLocals) := by omega
  have hnodN : ¬(nodeCount f.body > maxExprNodes) := by omega
  have hstkN : ¬(stackDepth f.body > maxStackDepth) := by omega
  have hctlN : ¬(controlDepth f.body > maxControlDepth) := by omega
  simp only [hver, hfeat, hfs, hnameB, hparN, hlocN, hres, hwfB, hnodN, hstkN, hctlN,
             bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hcomp
  unfold compileFunctionToWasm at hcomp
  cases hce : compileExpr f.body with
  | none => simp [hce] at hcomp
  | some bodyInstrs =>
      simp only [hce, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hcomp
      subst hcomp
      unfold ValidProfileModule validateModuleProfile
      have hrepAll : (List.replicate f.paramCount ValType.i32).all (fun x => x == ValType.i32) = true := by
        induction f.paramCount with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
      have hextraCnt : CodeBody.extraLocalCount
          { locals := if (f.localCount == 0) = true then [] else [(f.localCount, ValType.i32)],
            body := bodyInstrs } = f.localCount := by
        by_cases h0 : (f.localCount == 0) = true
        · have h0n : f.localCount = 0 := by simpa using h0
          simp [CodeBody.extraLocalCount, h0n]
        · simp [CodeBody.extraLocalCount, h0]
      have hextraTypes : CodeBody.extraLocalTypes
          { locals := if (f.localCount == 0) = true then [] else [(f.localCount, ValType.i32)],
            body := bodyInstrs } = List.replicate f.localCount ValType.i32 := by
        by_cases h0 : (f.localCount == 0) = true
        · have h0n : f.localCount = 0 := by simpa using h0
          simp [CodeBody.extraLocalTypes, h0n]
        · simp [CodeBody.extraLocalTypes, h0]
      have hlocAll : (if (f.localCount == 0) = true then ([] : List (Nat × ValType)) else [(f.localCount, ValType.i32)]).all
          (fun p => p.2 == ValType.i32 && decide (p.1 > 0)) = true := by
        by_cases h0 : (f.localCount == 0) = true
        · simp [h0]
        · have hpos : f.localCount > 0 := by
            have hne : f.localCount ≠ 0 := by intro heq; apply h0; simp [heq]
            omega
          simp [h0, hpos]
      have hallLoc : List.replicate f.paramCount ValType.i32 ++ List.replicate f.localCount ValType.i32 =
          List.replicate (f.paramCount + f.localCount) ValType.i32 :=
        replicate_append_replicate f.paramCount f.localCount ValType.i32
      rcases validateInstrs_compileExpr (f.paramCount + f.localCount) 0 f.body bodyInstrs
          { stack := [], maxStack := 0, maxCtrl := 0 } hwf hce with ⟨st', hval, hstk', hmstk', hmctl'⟩
      dsimp only at hmstk' hmctl'
      simp only [List.length_nil, Nat.zero_add] at hmstk'
      have hmstkBound : st'.maxStack ≤ maxStackDepth := by omega
      have hmctlBound : st'.maxCtrl ≤ maxControlDepth := by omega
      simp only [List.isEmpty_nil, Bool.not_true, Option.isSome_none, Bool.false_or, Bool.false_eq_true,
                 ↓reduceIte, bne_self_eq_false, hnameB, List.length_replicate, hparN, hrepAll,
                 hextraCnt, hlocN, hlocAll, hextraTypes, hallLoc, hval, hstk', beq_self_eq_true,
                 decide_eq_true hmstkBound, decide_eq_true hmctlBound, Bool.and_self]

/-! ### Part 2: Deterministic Instantiation in the Declared Environment -/

theorem instantiate_compiled
    (m : MiniIR.Module) (wm : Wasm.Module)
    (hcomp : compileToWasm m = some wm) :
    ∃ inst, instantiate emptyEnv wm = some inst ∧ inst.initEffects = [] := by
  have hsupp : SupportedModule m := (compileToWasm_isSome_iff m).mp (by simp [hcomp])
  rcases hsupp with ⟨hver, hfeat, f, hfs, hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
  unfold compileToWasm at hcomp
  have hnameB : isValidExportName f.name = true := hname
  have hwfB : exprWellFormedB (f.paramCount + f.localCount) f.body = true := hwf
  have hparN : ¬(f.paramCount > maxParams) := by omega
  have hlocN : ¬(f.localCount > maxExtraLocals) := by omega
  have hnodN : ¬(nodeCount f.body > maxExprNodes) := by omega
  have hstkN : ¬(stackDepth f.body > maxStackDepth) := by omega
  have hctlN : ¬(controlDepth f.body > maxControlDepth) := by omega
  simp only [hver, hfeat, hfs, hnameB, hparN, hlocN, hres, hwfB, hnodN, hstkN, hctlN,
             bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hcomp
  unfold compileFunctionToWasm at hcomp
  cases hce : compileExpr f.body with
  | none => simp [hce] at hcomp
  | some bodyInstrs =>
      simp only [hce, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hcomp
      subst hcomp
      let cb : CodeBody := {
        locals := if (f.localCount == 0) = true then [] else [(f.localCount, ValType.i32)]
        body := bodyInstrs
      }
      refine ⟨{
        funcs := [{ funcType := { params := List.replicate f.paramCount .i32, results := [.i32] },
                    extraLocals := cb.extraLocalCount, body := bodyInstrs }]
        exports := [{ name := f.name, desc := .func 0 }]
        initEffects := []
      }, ?_, rfl⟩
      simp [instantiate, emptyEnv, cb]

/-! ### Part 3: Operational Semantics — Termination, Bounds, Trap-Freedom, and Semantic Preservation -/

theorem execInstrs_mono (f1 f2 : Nat) (st st' : ExecState) (instrs : List Instr)
    (h : execInstrs f1 st instrs = .ok st') (hle : f1 ≤ f2) :
    execInstrs f2 st instrs = .ok st' := by
  induction f1 generalizing f2 st st' instrs with
  | zero => simp [execInstrs] at h
  | succ f1 ih =>
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := by omega
          cases instrs with
          | nil =>
              simp [execInstrs] at h ⊢
              exact h
          | cons instr rest =>
              cases instr with
              | i32Const v =>
                  simp only [execInstrs] at h ⊢
                  exact ih f2 _ st' rest h hle'
              | localGet idx =>
                  simp only [execInstrs] at h ⊢
                  cases hget : st.locals[idx]? with
                  | none => simp [hget] at h
                  | some x =>
                      simp only [hget] at h ⊢
                      exact ih f2 _ st' rest h hle'
              | localSet idx =>
                  simp only [execInstrs] at h ⊢
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons v srest =>
                      simp only [hstk] at h ⊢
                      split at h
                      · rename_i hlt
                        simp only [hlt, ↓reduceIte]
                        exact ih f2 _ st' rest h hle'
                      · simp at h
              | binop op =>
                  simp only [execInstrs] at h ⊢
                  cases hstk : st.stack with
                  | nil => simp [hstk] at h
                  | cons r s1 =>
                      cases s1 with
                      | nil => simp [hstk] at h
                      | cons l srest =>
                          simp only [hstk] at h ⊢
                          exact ih f2 _ st' rest h hle'
              | ifElse bt t e =>
                  simp only [execInstrs] at h ⊢
                  cases bt with
                  | empty => simp at h
                  | val vt =>
                      cases vt with
                      | i32 =>
                          cases hstk : st.stack with
                          | nil => simp [hstk] at h
                          | cons c srest =>
                              simp only [hstk] at h ⊢
                              cases hbr : execInstrs f1
                                { stack := srest, locals := st.locals, ctrlDepth := st.ctrlDepth + 1,
                                  peakStack := st.peakStack, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1),
                                  steps := st.steps + 1, effects := st.effects }
                                (if c ≠ 0 then t else e) with
                              | trap r => rw [hbr] at h; cases h
                              | outOfFuel => rw [hbr] at h; cases h
                              | ok afterBr =>
                                  rw [hbr] at h
                                  dsimp only at h
                                  rw [ih f2 _ afterBr _ hbr hle']
                                  exact ih f2 _ st' rest h hle'
                      | i64 => simp at h
                      | f32 => simp at h
                      | f64 => simp at h

theorem execInstrs_append (f1 f2 f : Nat) (st st1 st2 : ExecState) (xs ys : List Instr)
    (hx : execInstrs f1 st xs = .ok st1)
    (hy : execInstrs f2 st1 ys = .ok st2)
    (hf : f1 + f2 ≤ f) :
    execInstrs f st (xs ++ ys) = .ok st2 := by
  induction xs generalizing f1 f st with
  | nil =>
      cases f1 with
      | zero => simp [execInstrs] at hx
      | succ f1' =>
          simp [execInstrs] at hx
          subst hx
          exact execInstrs_mono f2 f st st2 ys hy (by omega)
  | cons instr rest ih =>
      cases f1 with
      | zero => simp [execInstrs] at hx
      | succ f1' =>
          cases f with
          | zero => omega
          | succ f' =>
              have hf' : f1' + f2 ≤ f' := by omega
              cases instr with
              | i32Const v =>
                  simp only [List.cons_append, execInstrs] at hx ⊢
                  exact ih f1' f' _ hx hf'
              | localGet idx =>
                  simp only [List.cons_append, execInstrs] at hx ⊢
                  cases hget : st.locals[idx]? with
                  | none => simp [hget] at hx
                  | some x =>
                      simp only [hget] at hx ⊢
                      exact ih f1' f' _ hx hf'
              | localSet idx =>
                  simp only [List.cons_append, execInstrs] at hx ⊢
                  cases hstk : st.stack with
                  | nil => simp [hstk] at hx
                  | cons v srest =>
                      simp only [hstk] at hx ⊢
                      split at hx
                      · rename_i hlt
                        simp only [hlt, ↓reduceIte]
                        exact ih f1' f' _ hx hf'
                      · simp at hx
              | binop op =>
                  simp only [List.cons_append, execInstrs] at hx ⊢
                  cases hstk : st.stack with
                  | nil => simp [hstk] at hx
                  | cons r s1 =>
                      cases s1 with
                      | nil => simp [hstk] at hx
                      | cons l srest =>
                          simp only [hstk] at hx ⊢
                          exact ih f1' f' _ hx hf'
              | ifElse bt t e =>
                  simp only [List.cons_append, execInstrs] at hx ⊢
                  cases bt with
                  | empty => simp at hx
                  | val vt =>
                      cases vt with
                      | i32 =>
                          cases hstk : st.stack with
                          | nil => simp [hstk] at hx
                          | cons c srest =>
                              simp only [hstk] at hx ⊢
                              cases hbr : execInstrs f1'
                                { stack := srest, locals := st.locals, ctrlDepth := st.ctrlDepth + 1,
                                  peakStack := st.peakStack, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1),
                                  steps := st.steps + 1, effects := st.effects }
                                (if c ≠ 0 then t else e) with
                              | trap r => rw [hbr] at hx; cases hx
                              | outOfFuel => rw [hbr] at hx; cases hx
                              | ok afterBr =>
                                  rw [hbr] at hx
                                  rw [execInstrs_mono f1' f' _ afterBr _ hbr (by omega)]
                                  exact ih f1' f' _ hx hf'
                      | i64 => simp at hx
                      | f32 => simp at hx
                      | f64 => simp at hx

theorem evalWasmBinOp_compileBinOp (op : MiniIR.BinOp) (wop : Wasm.BinOp) (lhs rhs : UInt32)
    (h : compileBinOp op = some wop) :
    MiniIR.evalBinOp op lhs rhs = some (evalWasmBinOp wop lhs rhs) := by
  cases op <;> simp [compileBinOp] at h <;> subst h <;> rfl

private theorem execInstrs_ifElse_single (fuel : Nat) (st : ExecState) (c : UInt32) (srest : List UInt32)
    (ti ei : List Instr) (afterBr : ExecState)
    (hstk : st.stack = c :: srest)
    (hbr : execInstrs (fuel + 1)
      { stack := srest, locals := st.locals, ctrlDepth := st.ctrlDepth + 1,
        peakStack := st.peakStack, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1),
        steps := st.steps + 1, effects := st.effects }
      (if c ≠ 0 then ti else ei) = .ok afterBr) :
    execInstrs (fuel + 2) st [.ifElse (.val .i32) ti ei] = .ok
      { stack := afterBr.stack, locals := afterBr.locals, ctrlDepth := st.ctrlDepth,
        peakStack := afterBr.peakStack, peakCtrl := afterBr.peakCtrl,
        steps := afterBr.steps + 1, effects := afterBr.effects } := by
  simp only [execInstrs, hstk, hbr]

/--
  Core Expression Semantic Preservation & Resource Bounds Theorem:
  Executing the compiled Wasm instructions of any well-formed MiniIR expression `e`
  from any machine state `st` terminates within `fuel = 3 * nodeCount e + 1`,
  executes at most `2 * nodeCount e` dynamic steps,
  never traps, emits zero external effects, produces the exact value and updated locals
  computed by `MiniIR.evalExpr`, and respects the exact static bounds on operand-stack
  depth and control nesting depth.
-/
theorem execInstrs_compileExpr
    (e : MiniIR.Expr) (instrs : List Instr) (st : ExecState)
    (v : UInt32) (env' : List UInt32)
    (hcomp : compileExpr e = some instrs)
    (heval : MiniIR.evalExpr e st.locals = some (v, env')) :
    ∃ st',
      execInstrs (3 * nodeCount e + 1) st instrs = .ok st' ∧
      st'.stack = v :: st.stack ∧
      st'.locals = env' ∧
      st'.ctrlDepth = st.ctrlDepth ∧
      st'.peakStack ≤ max st.peakStack (st.stack.length + stackDepth e) ∧
      st'.peakCtrl ≤ max st.peakCtrl (st.ctrlDepth + controlDepth e) ∧
      st'.steps ≤ st.steps + 2 * nodeCount e ∧
      st'.effects = st.effects := by
  induction e generalizing instrs st v env' with
  | const c =>
      simp [compileExpr] at hcomp; subst hcomp
      simp [MiniIR.evalExpr] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨{ stack := c :: st.stack, locals := st.locals, ctrlDepth := st.ctrlDepth,
                peakStack := max st.peakStack (st.stack.length + 1), peakCtrl := st.peakCtrl,
                steps := st.steps + 1, effects := st.effects },
              by simp [nodeCount, execInstrs], rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
      · simp [stackDepth]
      · simp [controlDepth]; omega
      · simp [nodeCount]
  | localGet idx =>
      simp [compileExpr] at hcomp; subst hcomp
      simp only [MiniIR.evalExpr] at heval
      cases hget : st.locals[idx]? with
      | none => simp [hget] at heval
      | some x =>
          simp [hget] at heval
          rcases heval with ⟨rfl, rfl⟩
          refine ⟨{ stack := x :: st.stack, locals := st.locals, ctrlDepth := st.ctrlDepth,
                    peakStack := max st.peakStack (st.stack.length + 1), peakCtrl := st.peakCtrl,
                    steps := st.steps + 1, effects := st.effects },
                  by simp [nodeCount, execInstrs, hget], rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
          · simp [stackDepth]
          · simp [controlDepth]; omega
          · simp [nodeCount]
  | localLet idx val body ihv ihb =>
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcv : compileExpr val with
      | none => simp [hcv] at hcomp
      | some vi =>
          simp only [hcv, Option.bind_some] at hcomp
          cases hcb : compileExpr body with
          | none => simp [hcb] at hcomp
          | some bi =>
              simp only [hcb, Option.bind_some, Option.some.injEq] at hcomp
              subst hcomp
              simp only [MiniIR.evalExpr, Option.bind_eq_bind] at heval
              cases hev : MiniIR.evalExpr val st.locals with
              | none => simp [hev] at heval
              | some pv =>
                  rcases pv with ⟨v1, env1⟩
                  simp only [hev, Option.bind_some] at heval
                  split at heval
                  · rename_i hidx
                    rcases ihv vi st v1 env1 hcv hev with
                      ⟨st1, hex1, hstk1, hloc1, hcd1, hpstk1, hpctl1, hstp1, heff1⟩
                    let stSet : ExecState := {
                      stack := st.stack
                      locals := env1.set idx v1
                      ctrlDepth := st.ctrlDepth
                      peakStack := st1.peakStack
                      peakCtrl := st1.peakCtrl
                      steps := st1.steps + 1
                      effects := st.effects
                    }
                    have hset : execInstrs 2 st1 [.localSet idx] = .ok stSet := by
                      simp [execInstrs, hstk1, hloc1, hidx, hcd1, heff1, stSet]
                    rcases ihb bi stSet v env' hcb heval with
                      ⟨st2, hex2, hstk2, hloc2, hcd2, hpstk2, hpctl2, hstp2, heff2⟩
                    have hexAll : execInstrs (3 * nodeCount (.localLet idx val body) + 1) st
                        (vi ++ [.localSet idx] ++ bi) = .ok st2 := by
                      have h12 : execInstrs (3 * nodeCount val + 3) st (vi ++ [.localSet idx]) = .ok stSet :=
                        execInstrs_append (3 * nodeCount val + 1) 2 _ st st1 stSet vi [.localSet idx] hex1 hset (by omega)
                      have hnc : nodeCount (.localLet idx val body) = 1 + nodeCount val + nodeCount body := rfl
                      exact execInstrs_append (3 * nodeCount val + 3) (3 * nodeCount body + 1)
                        (3 * nodeCount (.localLet idx val body) + 1) st stSet st2
                        (vi ++ [.localSet idx]) bi h12 hex2 (by omega)
                    refine ⟨st2, hexAll, hstk2, hloc2, hcd2, ?_, ?_, ?_, heff2⟩
                    · simp only [stSet, stackDepth] at hpstk2 ⊢; omega
                    · simp only [stSet, controlDepth] at hpctl2 ⊢; omega
                    · have hnc : nodeCount (.localLet idx val body) = 1 + nodeCount val + nodeCount body := rfl
                      dsimp only [stSet] at hstp2; omega
                  · simp at heval
  | binary op l r ihl ihr =>
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcl : compileExpr l with
      | none => simp [hcl] at hcomp
      | some li =>
          simp only [hcl, Option.bind_some] at hcomp
          cases hcr : compileExpr r with
          | none => simp [hcr] at hcomp
          | some ri =>
              simp only [hcr, Option.bind_some] at hcomp
              cases hop : compileBinOp op with
              | none => simp [hop] at hcomp
              | some wop =>
                  simp only [hop, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  simp only [MiniIR.evalExpr, Option.bind_eq_bind] at heval
                  cases hel : MiniIR.evalExpr l st.locals with
                  | none => simp [hel] at heval
                  | some pl =>
                      rcases pl with ⟨lv, env1⟩
                      simp only [hel, Option.bind_some] at heval
                      cases her : MiniIR.evalExpr r env1 with
                      | none => simp [her] at heval
                      | some pr =>
                          rcases pr with ⟨rv, env2⟩
                          simp only [her, Option.bind_some] at heval
                          rw [evalWasmBinOp_compileBinOp op wop lv rv hop] at heval
                          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at heval
                          rcases heval with ⟨rfl, rfl⟩
                          rcases ihl li st lv env1 hcl hel with
                            ⟨st1, hex1, hstk1, hloc1, hcd1, hpstk1, hpctl1, hstp1, heff1⟩
                          have her' : MiniIR.evalExpr r st1.locals = some (rv, env2) := by
                            simpa [hloc1] using her
                          rcases ihr ri st1 rv env2 hcr her' with
                            ⟨st2, hex2, hstk2, hloc2, hcd2, hpstk2, hpctl2, hstp2, heff2⟩
                          let stBin : ExecState := {
                            stack := evalWasmBinOp wop lv rv :: st.stack
                            locals := env2
                            ctrlDepth := st.ctrlDepth
                            peakStack := st2.peakStack
                            peakCtrl := st2.peakCtrl
                            steps := st2.steps + 1
                            effects := st.effects
                          }
                          have hbin : execInstrs 2 st2 [.binop wop] = .ok stBin := by
                            simp [execInstrs, hstk2, hstk1, hloc2, hcd2, hcd1, heff2, heff1, stBin]
                          have hexAll : execInstrs (3 * nodeCount (.binary op l r) + 1) st
                              (li ++ ri ++ [.binop wop]) = .ok stBin := by
                            have h12 : execInstrs (3 * nodeCount l + 3 * nodeCount r + 2) st (li ++ ri) = .ok st2 :=
                              execInstrs_append (3 * nodeCount l + 1) (3 * nodeCount r + 1) _ st st1 st2 li ri hex1 hex2 (by omega)
                            have hnc : nodeCount (.binary op l r) = 1 + nodeCount l + nodeCount r := rfl
                            exact execInstrs_append (3 * nodeCount l + 3 * nodeCount r + 2) 2 _ st st2 stBin
                              (li ++ ri) [.binop wop] h12 hbin (by omega)
                          refine ⟨stBin, hexAll, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
                          · simp only [stBin, hstk1, List.length_cons, stackDepth] at hpstk2 ⊢; omega
                          · simp only [stBin, hcd1, controlDepth] at hpctl2 ⊢; omega
                          · have hnc : nodeCount (.binary op l r) = 1 + nodeCount l + nodeCount r := rfl
                            dsimp only [stBin] at hstp2 ⊢; omega
  | ifElse c t e ihc iht ihe =>
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcc : compileExpr c with
      | none => simp [hcc] at hcomp
      | some ci =>
          simp only [hcc, Option.bind_some] at hcomp
          cases hct : compileExpr t with
          | none => simp [hct] at hcomp
          | some ti =>
              simp only [hct, Option.bind_some] at hcomp
              cases hce : compileExpr e with
              | none => simp [hce] at hcomp
              | some ei =>
                  simp only [hce, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  simp only [MiniIR.evalExpr, Option.bind_eq_bind] at heval
                  cases hec : MiniIR.evalExpr c st.locals with
                  | none => simp [hec] at heval
                  | some pc =>
                      rcases pc with ⟨cv, env1⟩
                      simp only [hec, Option.bind_some] at heval
                      rcases ihc ci st cv env1 hcc hec with
                        ⟨st1, hex1, hstk1, hloc1, hcd1, hpstk1, hpctl1, hstp1, heff1⟩
                      let entered : ExecState := {
                        stack := st.stack
                        locals := env1
                        ctrlDepth := st.ctrlDepth + 1
                        peakStack := st1.peakStack
                        peakCtrl := max st1.peakCtrl (st.ctrlDepth + 1)
                        steps := st1.steps + 1
                        effects := st.effects
                      }
                      have hnc : nodeCount (.ifElse c t e) = 1 + nodeCount c + nodeCount t + nodeCount e := rfl
                      by_cases hnz : cv ≠ 0
                      · simp [hnz] at heval
                        rcases iht ti entered v env' hct heval with
                          ⟨stBr, hexBr, hstkBr, hlocBr, hcdBr, hpstkBr, hpctlBr, hstpBr, heffBr⟩
                        let exited : ExecState := {
                          stack := v :: st.stack
                          locals := env'
                          ctrlDepth := st.ctrlDepth
                          peakStack := stBr.peakStack
                          peakCtrl := stBr.peakCtrl
                          steps := stBr.steps + 1
                          effects := st.effects
                        }
                        have hbr' : execInstrs (3 * nodeCount t + 1)
                            { stack := st.stack, locals := st1.locals, ctrlDepth := st1.ctrlDepth + 1,
                              peakStack := st1.peakStack, peakCtrl := max st1.peakCtrl (st1.ctrlDepth + 1),
                              steps := st1.steps + 1, effects := st1.effects }
                            (if cv ≠ 0 then ti else ei) = .ok stBr := by
                          simp [hloc1, hcd1, heff1, hnz]
                          exact hexBr
                        have hif : execInstrs (3 * nodeCount t + 2) st1 [.ifElse (.val .i32) ti ei] = .ok exited := by
                          have h1 := execInstrs_ifElse_single (3 * nodeCount t) st1 cv st.stack ti ei stBr hstk1 hbr'
                          simpa [hstkBr, hlocBr, hcd1, heffBr, exited] using h1
                        have hexAll : execInstrs (3 * nodeCount (.ifElse c t e) + 1) st
                            (ci ++ [.ifElse (.val .i32) ti ei]) = .ok exited :=
                          execInstrs_append (3 * nodeCount c + 1) (3 * nodeCount t + 2) _ st st1 exited
                            ci [.ifElse (.val .i32) ti ei] hex1 hif (by
                              have hpos := nodeCount_pos e; omega)
                        refine ⟨exited, hexAll, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
                        · simp only [exited, entered, stackDepth] at hpstkBr ⊢; omega
                        · simp only [exited, entered, controlDepth] at hpctlBr ⊢; omega
                        · dsimp only [exited, entered] at hstpBr ⊢; omega
                      · simp [hnz] at heval
                        rcases ihe ei entered v env' hce heval with
                          ⟨stBr, hexBr, hstkBr, hlocBr, hcdBr, hpstkBr, hpctlBr, hstpBr, heffBr⟩
                        let exited : ExecState := {
                          stack := v :: st.stack
                          locals := env'
                          ctrlDepth := st.ctrlDepth
                          peakStack := stBr.peakStack
                          peakCtrl := stBr.peakCtrl
                          steps := stBr.steps + 1
                          effects := st.effects
                        }
                        have hbr' : execInstrs (3 * nodeCount e + 1)
                            { stack := st.stack, locals := st1.locals, ctrlDepth := st1.ctrlDepth + 1,
                              peakStack := st1.peakStack, peakCtrl := max st1.peakCtrl (st1.ctrlDepth + 1),
                              steps := st1.steps + 1, effects := st1.effects }
                            (if cv ≠ 0 then ti else ei) = .ok stBr := by
                          simp [hloc1, hcd1, heff1, hnz]
                          exact hexBr
                        have hif : execInstrs (3 * nodeCount e + 2) st1 [.ifElse (.val .i32) ti ei] = .ok exited := by
                          have h1 := execInstrs_ifElse_single (3 * nodeCount e) st1 cv st.stack ti ei stBr hstk1 hbr'
                          simpa [hstkBr, hlocBr, hcd1, heffBr, exited] using h1
                        have hexAll : execInstrs (3 * nodeCount (.ifElse c t e) + 1) st
                            (ci ++ [.ifElse (.val .i32) ti ei]) = .ok exited :=
                          execInstrs_append (3 * nodeCount c + 1) (3 * nodeCount e + 2) _ st st1 exited
                            ci [.ifElse (.val .i32) ti ei] hex1 hif (by
                              have hpos := nodeCount_pos t; omega)
                        refine ⟨exited, hexAll, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
                        · simp only [exited, entered, stackDepth] at hpstkBr ⊢; omega
                        · simp only [exited, entered, controlDepth] at hpctlBr ⊢; omega
                        · dsimp only [exited, entered] at hstpBr ⊢; omega
  | unsupported _ =>
      simp [compileExpr] at hcomp

/--
  Complete Module Execution, Termination, Agreement, Trap-Freedom, Zero-Effects, and Resource-Bounds Theorem:
  For every supported MiniIR module `m` (`functions = [f]`) compiled to `wm` and instantiated to `inst`,
  and for EVERY admitted argument vector `args` (`args.length = f.paramCount`),
  invoking `f.name` terminates within `fuel = 3 * nodeCount f.body + 1`, executes at most `2 * nodeCount f.body` steps,
  agrees with `MiniIR.evalModule`, never traps, emits zero external effects, and respects all declared bounds.
-/
theorem invoke_compiled_correct
    (m : MiniIR.Module) (f : MiniIR.Function) (wm : Wasm.Module) (inst : ModuleInstance)
    (args : List UInt32)
    (hcomp : compileToWasm m = some wm)
    (hf : m.functions = [f])
    (hinst : instantiate emptyEnv wm = some inst)
    (hargs : args.length = f.paramCount) :
    ∃ result stats,
      MiniIR.evalModule m args = some result ∧
      invoke inst f.name args (3 * nodeCount f.body + 1) = .ok result stats ∧
      stats.steps ≤ 2 * nodeCount f.body ∧
      stats.localsCount = f.paramCount + f.localCount ∧
      stats.localsCount ≤ maxParams + maxExtraLocals ∧
      stats.peakStack ≤ stackDepth f.body ∧
      stats.peakStack ≤ maxStackDepth ∧
      stats.peakCtrl ≤ 1 + controlDepth f.body ∧
      stats.peakCtrl ≤ 1 + maxControlDepth ∧
      stats.effects = [] := by
  have hsupp : SupportedModule m := (compileToWasm_isSome_iff m).mp (by simp [hcomp])
  rcases hsupp with ⟨hver, hfeat, f', hf', hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
  rw [hf] at hf'; injection hf' with hfeq; subst hfeq
  unfold compileToWasm at hcomp
  have hnameB : isValidExportName f.name = true := hname
  have hwfB : exprWellFormedB (f.paramCount + f.localCount) f.body = true := hwf
  have hparN : ¬(f.paramCount > maxParams) := by omega
  have hlocN : ¬(f.localCount > maxExtraLocals) := by omega
  have hnodN : ¬(nodeCount f.body > maxExprNodes) := by omega
  have hstkN : ¬(stackDepth f.body > maxStackDepth) := by omega
  have hctlN : ¬(controlDepth f.body > maxControlDepth) := by omega
  simp only [hver, hfeat, hf, hnameB, hparN, hlocN, hres, hwfB, hnodN, hstkN, hctlN,
             bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hcomp
  unfold compileFunctionToWasm at hcomp
  cases hce : compileExpr f.body with
  | none => simp [hce] at hcomp
  | some bodyInstrs =>
      simp only [hce, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hcomp
      subst hcomp
      have hextraCnt : CodeBody.extraLocalCount
          { locals := if (f.localCount == 0) = true then [] else [(f.localCount, ValType.i32)],
            body := bodyInstrs } = f.localCount := by
        by_cases h0 : (f.localCount == 0) = true
        · have h0n : f.localCount = 0 := by simpa using h0
          simp [CodeBody.extraLocalCount, h0n]
        · simp [CodeBody.extraLocalCount, h0]
      simp only [instantiate, emptyEnv, List.isEmpty_nil, Bool.not_true, Option.isSome_none,
                 Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
                 bne_self_eq_false, hextraCnt, Option.some.injEq] at hinst
      subst hinst
      let initLocals := args ++ List.replicate f.localCount 0
      have hinitLen : initLocals.length = f.paramCount + f.localCount := by
        simp [initLocals, hargs]
      have hwf' : ExprWellFormed initLocals.length f.body := by
        simpa [ExprWellFormed, hinitLen] using hwf
      rcases evalExpr_total f.body initLocals hwf' with ⟨result, env', heval, hlen'⟩
      let initState : ExecState := {
        stack := []
        locals := initLocals
        ctrlDepth := 1
        peakStack := 0
        peakCtrl := 1
        steps := 0
        effects := []
      }
      rcases execInstrs_compileExpr f.body bodyInstrs initState result env' hce heval with
        ⟨st', hex, hstk', hloc', _, hpstk', hpctl', hstp', heff'⟩
      have hlocCountEq : st'.locals.length = f.paramCount + f.localCount := by
        rw [hloc', hlen', hinitLen]
      have hstepsLe : st'.steps ≤ 2 * nodeCount f.body := by
        dsimp [initState] at hstp'; omega
      have hpeakStackLe : st'.peakStack ≤ stackDepth f.body := by
        dsimp [initState] at hpstk'; omega
      have hpeakCtrlLe : st'.peakCtrl ≤ 1 + controlDepth f.body := by
        dsimp [initState] at hpctl'; omega
      refine ⟨result, {
        steps := st'.steps
        localsCount := st'.locals.length
        peakStack := st'.peakStack
        peakCtrl := st'.peakCtrl
        effects := st'.effects
      }, ?_, ?_, hstepsLe, hlocCountEq, by dsimp only; omega, hpeakStackLe, by dsimp only; omega,
         hpeakCtrlLe, by dsimp only; omega, heff'⟩
      · simp [MiniIR.evalModule, hver, hfeat, hf, hres, hargs, initLocals, heval]
      · simp [invoke, List.find?, List.length_replicate, hargs, initLocals, initState, hex, hstk']

end Magnetite.Proofs.SemanticPreservation
