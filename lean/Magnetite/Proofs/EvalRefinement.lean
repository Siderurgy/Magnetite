import Aeneas
import Magnetite.Extracted.MagnetiteWasmCore
import Magnetite.MiniIR.Spec
import Magnetite.Proofs.RustRefinement

/-
  Magnetite Milestone 1 — Evaluator Refinement Proof (Rust `magnetite_ir::eval_module` ↔ Lean
  `MiniIR.evalModule`).

  Connects the Charon+Aeneas-extracted Rust reference evaluator to the Lean reference
  semantics that every other theorem is stated against, through the same `toIR*` bridges as
  the compiler refinement.

  Proves, for `eval_binop`, `eval_expr`, and `eval_module`:
  1. termination without panicking;
  2. `Ok(v)` exactly when the Lean evaluator returns `some v`, with the same value
     (and, for `eval_expr`, the same final local environment);
  3. `Err(_)` exactly when the Lean evaluator returns `none`.

  `eval_module` builds its local vector before checking its size, so on a target where
  `param_count + local_count` does not fit in `usize` it would exhaust memory instead of
  returning. The module-level theorem therefore assumes that sum fits; this always holds
  for supported modules (at most 20 locals) and on 64-bit targets.
-/

namespace Magnetite.Proofs.EvalRefinement

open Aeneas Aeneas.Std Result ControlFlow WP
open Magnetite.MiniIR
open Magnetite.Proofs.RustRefinement

/-- Bridge from a Rust `u32` list to the Lean spec's `UInt32` list. -/
def u32sToList (xs : List Std.U32) : List UInt32 := xs.map u32ToUInt32

/-- A Rust evaluation outcome agrees with a Lean reference outcome. -/
def EvalAgrees (r : core.result.Result Std.U32 magnetite_ir.EvalError) (o : Option UInt32) : Prop :=
  match r with
  | .Ok v => o = some (u32ToUInt32 v)
  | .Err _ => o = none

/-! ### Scalar bridge lemmas -/

private theorem toUInt32_of_bv (x : Std.U32) (y : UInt32) (h : x.bv = y.toBitVec) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq
  exact h

private theorem toUInt32_toNat (x : Std.U32) : (u32ToUInt32 x).toNat = x.val := rfl

private theorem toUInt32_inj {x y : Std.U32} : u32ToUInt32 x = u32ToUInt32 y ↔ x = y := by
  constructor
  · intro h
    have hbv : x.bv = y.bv := by
      have := congrArg UInt32.toBitVec h
      simpa [u32ToUInt32] using this
    cases x; cases y; congr
  · intro h; rw [h]

private theorem toUInt32_zero : u32ToUInt32 0#u32 = 0 := by
  apply toUInt32_of_bv; rfl

private theorem toUInt32_one : u32ToUInt32 1#u32 = 1 := by
  apply toUInt32_of_bv; rfl

private theorem toUInt32_wrapping_add (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y := by
  apply toUInt32_of_bv
  simp [u32ToUInt32]

private theorem toUInt32_wrapping_sub (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_sub x y) = u32ToUInt32 x - u32ToUInt32 y := by
  apply toUInt32_of_bv
  simp [u32ToUInt32]

private theorem toUInt32_and (x y : Std.U32) :
    u32ToUInt32 (x &&& y) = u32ToUInt32 x &&& u32ToUInt32 y := by
  apply toUInt32_of_bv
  simp [u32ToUInt32, UScalar.bv_and]

private theorem toUInt32_or (x y : Std.U32) :
    u32ToUInt32 (x ||| y) = u32ToUInt32 x ||| u32ToUInt32 y := by
  apply toUInt32_of_bv
  simp [u32ToUInt32, UScalar.bv_or]

private theorem toUInt32_xor (x y : Std.U32) :
    u32ToUInt32 (x ^^^ y) = u32ToUInt32 x ^^^ u32ToUInt32 y := by
  apply toUInt32_of_bv
  simp [u32ToUInt32, UScalar.bv_xor]

private theorem toUInt32_wrapping_shl (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_shl x y) = u32ToUInt32 x <<< (u32ToUInt32 y &&& 31) := by
  apply toUInt32_of_bv
  simp [u32ToUInt32]
  have h : (y.val &&& 31) = y.val % 32 := Nat.and_two_pow_sub_one_eq_mod y.val 5
  rw [h, Nat.mod_mod]

private theorem toUInt32_wrapping_shr (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_shr x y) = u32ToUInt32 x >>> (u32ToUInt32 y &&& 31) := by
  apply toUInt32_of_bv
  simp [u32ToUInt32]
  have h : (y.val &&& 31) = y.val % 32 := Nat.and_two_pow_sub_one_eq_mod y.val 5
  rw [h, Nat.mod_mod]

private theorem toUInt32_lt (x y : Std.U32) : u32ToUInt32 x < u32ToUInt32 y ↔ x.val < y.val := by
  rw [UInt32.lt_iff_toNat_lt, toUInt32_toNat, toUInt32_toNat]

private theorem toUInt32_le (x y : Std.U32) : u32ToUInt32 x ≤ u32ToUInt32 y ↔ x.val ≤ y.val := by
  rw [UInt32.le_iff_toNat_le, toUInt32_toNat, toUInt32_toNat]

/-! ### `eval_binop` -/

theorem eval_binop_spec (op : magnetite_ir.BinOp) (l r : Std.U32) :
    magnetite_ir.eval_binop op l r ⦃ res =>
      EvalAgrees res (evalBinOp (toIRBinOp op) (u32ToUInt32 l) (u32ToUInt32 r)) ⦄ := by
  cases op <;>
    simp [magnetite_ir.eval_binop, toIRBinOp, evalBinOp, EvalAgrees, lift,
          toUInt32_wrapping_add, toUInt32_wrapping_sub, toUInt32_and, toUInt32_or, toUInt32_xor,
          toUInt32_wrapping_shl, toUInt32_wrapping_shr]
  all_goals
    split <;> simp_all [toUInt32_inj, toUInt32_lt, toUInt32_le, toUInt32_zero, toUInt32_one]

/-! ### `eval_expr` -/

private theorem evalExpr_localLet_of {idx : Nat} {val body : MiniIR.Expr} {env env1 : List UInt32}
    {v : UInt32} (h : evalExpr val env = some (v, env1)) :
    evalExpr (.localLet idx val body) env =
      if idx < env1.length then evalExpr body (env1.set idx v) else none := by
  simp [evalExpr, h]

private theorem evalExpr_localLet_none {idx : Nat} {val body : MiniIR.Expr} {env : List UInt32}
    (h : evalExpr val env = none) : evalExpr (.localLet idx val body) env = none := by
  simp [evalExpr, h]

private theorem evalExpr_binary_of {op : MiniIR.BinOp} {l r : MiniIR.Expr}
    {env env1 env2 : List UInt32} {lv rv : UInt32}
    (hl : evalExpr l env = some (lv, env1)) (hr : evalExpr r env1 = some (rv, env2)) :
    evalExpr (.binary op l r) env = (evalBinOp op lv rv).map (fun res => (res, env2)) := by
  simp [evalExpr, hl, hr]
  cases evalBinOp op lv rv <;> rfl

private theorem evalExpr_binary_none_left {op : MiniIR.BinOp} {l r : MiniIR.Expr}
    {env : List UInt32} (hl : evalExpr l env = none) : evalExpr (.binary op l r) env = none := by
  simp [evalExpr, hl]

private theorem evalExpr_binary_none_right {op : MiniIR.BinOp} {l r : MiniIR.Expr}
    {env env1 : List UInt32} {lv : UInt32}
    (hl : evalExpr l env = some (lv, env1)) (hr : evalExpr r env1 = none) :
    evalExpr (.binary op l r) env = none := by
  simp [evalExpr, hl, hr]

private theorem evalExpr_ifElse_of {c t e : MiniIR.Expr} {env env1 : List UInt32} {cv : UInt32}
    (hc : evalExpr c env = some (cv, env1)) :
    evalExpr (.ifElse c t e) env = if cv ≠ 0 then evalExpr t env1 else evalExpr e env1 := by
  simp [evalExpr, hc]

private theorem evalExpr_ifElse_none {c t e : MiniIR.Expr} {env : List UInt32}
    (hc : evalExpr c env = none) : evalExpr (.ifElse c t e) env = none := by
  simp [evalExpr, hc]

theorem eval_expr_spec (e : magnetite_ir.Expr) (locals : Slice Std.U32) :
    magnetite_ir.eval_expr e locals ⦃ p =>
      match p.1 with
      | .Ok v =>
          evalExpr (toIRExpr e) (u32sToList locals.val) =
            some (u32ToUInt32 v, u32sToList p.2.val)
      | .Err _ => evalExpr (toIRExpr e) (u32sToList locals.val) = none ⦄ := by
  induction e generalizing locals with
  | Const v =>
      unfold magnetite_ir.eval_expr
      simp [toIRExpr, evalExpr]
  | LocalGet idx =>
      unfold magnetite_ir.eval_expr
      have hc : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
      have hlen : (Slice.len locals).val = locals.val.length := Slice.len_val locals
      simp only [lift, bind_ok]
      split
      · rename_i hlt
        have hltN : idx.val < locals.val.length := by scalar_tac
        step as ⟨x, hx⟩
        simp [toIRExpr, evalExpr, u32sToList, hltN, hx, hc]
      · rename_i hge
        have hgeN : ¬ (idx.val < locals.val.length) := by scalar_tac
        have hnone : locals.val[idx.val]? = none := by
          rw [List.getElem?_eq_none_iff]; omega
        simp [toIRExpr, evalExpr, u32sToList, hnone]
  | LocalLet idx val body ihv ihb =>
      unfold magnetite_ir.eval_expr
      apply WP.spec_bind (ihv locals)
      rintro ⟨r, locals1⟩ hr
      cases r with
      | Ok v =>
          simp only at hr
          have hc : (UScalar.cast .Usize idx).val = idx.val := U32.cast_Usize_val_eq idx
          have hlen : (Slice.len locals1).val = locals1.val.length := Slice.len_val locals1
          have hmapLen : (u32sToList locals1.val).length = locals1.val.length := List.length_map _
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          split
          · rename_i hlt
            have hltN : idx.val < locals1.val.length := by scalar_tac
            step as ⟨locals2, hl2⟩
            have hset : u32sToList locals2.val = (u32sToList locals1.val).set idx.val (u32ToUInt32 v) := by
              simp [hl2, u32sToList, List.map_set, hc]
            have hL : evalExpr (toIRExpr (magnetite_ir.Expr.LocalLet idx val body)) (u32sToList locals.val) =
                evalExpr (toIRExpr body) (u32sToList locals2.val) := by
              simp only [toIRExpr, evalExpr_localLet_of hr, hmapLen, hltN, ↓reduceIte, hset]
            apply WP.spec_mono (ihb locals2)
            rintro ⟨rb, locals3⟩ hrb
            rw [hL]
            exact hrb
          · rename_i hge
            have hgeN : ¬ (idx.val < locals1.val.length) := by scalar_tac
            simp [toIRExpr, evalExpr_localLet_of hr, hmapLen, hgeN]
      | Err err =>
          simp only at hr
          simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                toIRExpr, evalExpr_localLet_none hr]
  | Binary op l r ihl ihr =>
      unfold magnetite_ir.eval_expr
      apply WP.spec_bind (ihl locals)
      rintro ⟨rl, locals1⟩ hl
      cases rl with
      | Ok lv =>
          simp only at hl
          simp [core.result.Result.Insts.CoreOpsTry.branch]
          apply WP.spec_bind (ihr locals1)
          rintro ⟨rr, locals2⟩ hr
          cases rr with
          | Ok rv =>
              simp only at hr
              simp
              apply WP.spec_bind (eval_binop_spec op lv rv)
              intro res hres
              simp only [spec_ok, toIRExpr, evalExpr_binary_of hl hr]
              cases res with
              | Ok v => simp [EvalAgrees] at hres; simp [hres]
              | Err err => simp [EvalAgrees] at hres; simp [hres]
          | Err err =>
              simp only at hr
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    toIRExpr, evalExpr_binary_none_right hl hr]
      | Err err =>
          simp only at hl
          simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                toIRExpr, evalExpr_binary_none_left hl]
  | IfElse c t e ihc iht ihe =>
      unfold magnetite_ir.eval_expr
      apply WP.spec_bind (ihc locals)
      rintro ⟨rc, locals1⟩ hc
      cases rc with
      | Ok cv =>
          simp only at hc
          simp [core.result.Result.Insts.CoreOpsTry.branch]
          split
          · rename_i hz
            have hz' : cv = 0#u32 := by scalar_tac
            have hL : evalExpr (toIRExpr (magnetite_ir.Expr.IfElse c t e)) (u32sToList locals.val) =
                evalExpr (toIRExpr e) (u32sToList locals1.val) := by
              rw [toIRExpr, evalExpr_ifElse_of hc, hz', toUInt32_zero]; simp
            apply WP.spec_mono (ihe locals1)
            rintro ⟨rb, locals2⟩ hrb
            rw [hL]
            exact hrb
          · rename_i hnz
            have hnz' : u32ToUInt32 cv ≠ 0 := by
              rw [← toUInt32_zero]
              intro hx
              apply hnz
              rw [toUInt32_inj.mp hx]
              rfl
            have hL : evalExpr (toIRExpr (magnetite_ir.Expr.IfElse c t e)) (u32sToList locals.val) =
                evalExpr (toIRExpr t) (u32sToList locals1.val) := by
              simp only [toIRExpr, evalExpr_ifElse_of hc, hnz', ne_eq, not_false_eq_true, ↓reduceIte]
            apply WP.spec_mono (iht locals1)
            rintro ⟨rb, locals2⟩ hrb
            rw [hL]
            exact hrb
      | Err err =>
          simp only at hc
          simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                toIRExpr, evalExpr_ifElse_none hc]
  | Unsupported tag =>
      unfold magnetite_ir.eval_expr
      simp [toIRExpr, evalExpr]

/-! ### `eval_module` -/

private theorem eval_module_loop0_spec
    (args : Slice Std.U32) (locals : alloc.vec.Vec Std.U32) (i : Std.Usize)
    (hi : i.val ≤ args.val.length)
    (hcap : locals.val.length + (args.val.length - i.val) ≤ Usize.max) :
    magnetite_ir.eval_module_loop0 args locals i ⦃ locals' =>
      locals'.val = locals.val ++ args.val.drop i.val ⦄ := by
  unfold magnetite_ir.eval_module_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, idx) => args.val.length - idx.val)
    (inv := fun (cur, idx) =>
      idx.val ≤ args.val.length ∧
      cur.val ++ args.val.drop idx.val = locals.val ++ args.val.drop i.val ∧
      cur.val.length + (args.val.length - idx.val) ≤ Usize.max)
  · rintro ⟨cur, idx⟩ ⟨hidx, hinv, hcurCap⟩
    dsimp only
    unfold magnetite_ir.eval_module_loop0.body
    have hlen : (Slice.len args).val = args.val.length := Slice.len_val args
    dsimp only
    split
    · rename_i hlt
      have hidx_lt : idx.val < args.val.length := by scalar_tac
      step as ⟨b, hb⟩
      have hb_eq : b = args.val[idx.val] := by simp [hb]
      have hpushBound : cur.val.length < Usize.max := by omega
      step as ⟨cur1, hcur1⟩
      step as ⟨idx1, hidx1⟩
      have hdrop : args.val.drop idx.val = args.val[idx.val] :: args.val.drop (idx.val + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [← hinv, hcur1, hb_eq, hdrop, hidx1]
        simp [List.append_assoc]
      · rw [hcur1, hidx1]
        simp; omega
    · rename_i hge
      have heq : idx.val = args.val.length := by scalar_tac
      simp only [spec_ok]
      rw [← hinv, heq, List.drop_length, List.append_nil]
  · exact ⟨hi, rfl, hcap⟩

private theorem eval_module_loop1_spec
    (locals : alloc.vec.Vec Std.U32) (j extra : Std.Usize)
    (hj : j.val ≤ extra.val)
    (hcap : locals.val.length + (extra.val - j.val) ≤ Usize.max) :
    magnetite_ir.eval_module_loop1 locals j extra ⦃ locals' =>
      locals'.val = locals.val ++ List.replicate (extra.val - j.val) 0#u32 ⦄ := by
  unfold magnetite_ir.eval_module_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, idx) => extra.val - idx.val)
    (inv := fun (cur, idx) =>
      idx.val ≤ extra.val ∧
      cur.val ++ List.replicate (extra.val - idx.val) 0#u32 =
        locals.val ++ List.replicate (extra.val - j.val) 0#u32 ∧
      cur.val.length + (extra.val - idx.val) ≤ Usize.max)
  · rintro ⟨cur, idx⟩ ⟨hidx, hinv, hcurCap⟩
    dsimp only
    unfold magnetite_ir.eval_module_loop1.body
    split
    · rename_i hlt
      have hidx_lt : idx.val < extra.val := by scalar_tac
      have hpushBound : cur.val.length < Usize.max := by omega
      step as ⟨cur1, hcur1⟩
      step as ⟨idx1, hidx1⟩
      have hrep : List.replicate (extra.val - idx.val) 0#u32 =
          0#u32 :: List.replicate (extra.val - (idx.val + 1)) 0#u32 := by
        have : extra.val - idx.val = (extra.val - (idx.val + 1)) + 1 := by omega
        rw [this, List.replicate_succ]
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [← hinv, hcur1, hrep, hidx1]
        simp [List.append_assoc]
      · rw [hcur1, hidx1]
        simp; omega
    · rename_i hge
      have heq : idx.val = extra.val := by scalar_tac
      simp only [spec_ok]
      rw [← hinv, heq]
      simp
  · exact ⟨hj, rfl, hcap⟩

private theorem evalModule_single (m : MiniIR.Module) (f : MiniIR.Function) (args : List UInt32)
    (hver : m.version = miniIRVersion) (hfeat : m.featureFlags = 0) (hf : m.functions = [f]) :
    evalModule m args =
      if f.resultCount ≠ 1 then none
      else if args.length ≠ f.paramCount then none
      else (evalExpr f.body (args ++ List.replicate f.localCount 0)).map Prod.fst := by
  simp [evalModule, hver, hfeat, hf]

/--
  Evaluator Refinement Theorem for `magnetite_ir::eval_module`:
  whenever the function's `param_count + local_count` fits in `usize`, `eval_module`
  terminates without panicking, returns `Ok(v)` exactly when `MiniIR.evalModule` returns
  `some v` (with the same value), and returns `Err(_)` exactly when it returns `none`.
-/
theorem eval_module_spec (m : magnetite_ir.Module) (args : Slice Std.U32)
    (hfit : ∀ f, m.functions.val = [f] → f.param_count.val + f.local_count.val ≤ Usize.max) :
    magnetite_ir.eval_module m args ⦃ res =>
      EvalAgrees res (evalModule (toIRModule m) (u32sToList args.val)) ⦄ := by
  unfold magnetite_ir.eval_module
  split
  · rename_i hverNe
    have hverBad : m.version.val ≠ miniIRVersion := by
      simp [magnetite_ir.MINI_IR_VERSION, miniIRVersion] at hverNe ⊢; scalar_tac
    simp [EvalAgrees, evalModule, toIRModule, hverBad]
  · rename_i hverEq
    have hverOk : m.version.val = miniIRVersion := by
      simp [magnetite_ir.MINI_IR_VERSION, miniIRVersion] at hverEq ⊢; scalar_tac
    split
    · rename_i hfeatNe
      have hfeatBad : m.feature_flags.val ≠ 0 := by scalar_tac
      simp [EvalAgrees, evalModule, toIRModule, hverOk, hfeatBad]
    · rename_i hfeatEq
      have hfeatOk : m.feature_flags.val = 0 := by scalar_tac
      dsimp only
      split
      · rename_i hlenNe
        have hlenBad : m.functions.val.length ≠ 1 := by
          have hvecLen : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
          scalar_tac
        have hnone : evalModule (toIRModule m) (u32sToList args.val) = none := by
          simp only [evalModule, toIRModule, hverOk, hfeatOk]
          cases hflist : m.functions.val with
          | nil => simp
          | cons f0 tail =>
              cases tail with
              | nil => simp [hflist] at hlenBad
              | cons _ _ => simp
        simp [EvalAgrees, hnone]
      · rename_i hlenEq
        have hlen1 : m.functions.val.length = 1 := by
          have hvecLen : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
          scalar_tac
        cases hflist : m.functions.val with
        | nil => simp [hflist] at hlen1
        | cons f0 tail =>
            cases tail with
            | cons _ _ => simp [hflist] at hlen1
            | nil =>
                step as ⟨f, hf⟩
                have hfEq : f = f0 := by
                  simp [hf, hflist]
                subst hfEq
                clear hf
                have hfitf := hfit f hflist
                have hEM := evalModule_single (toIRModule m) (toIRFunction f) (u32sToList args.val)
                  hverOk hfeatOk (by simp [toIRModule, hflist])
                have hrc : (toIRFunction f).resultCount = f.result_count.val := rfl
                have hpcN : (toIRFunction f).paramCount = f.param_count.val := rfl
                have hlcN : (toIRFunction f).localCount = f.local_count.val := rfl
                have hbody : (toIRFunction f).body = toIRExpr f.body := rfl
                have hmapLen : (u32sToList args.val).length = args.val.length := List.length_map _
                rw [hrc, hpcN, hlcN, hbody, hmapLen] at hEM
                split
                · rename_i hresNe
                  have hresBad : f.result_count.val ≠ 1 := by scalar_tac
                  simp [hEM, hresBad, EvalAgrees]
                · rename_i hresEq
                  have hresOk : ¬ (f.result_count.val ≠ 1) := by scalar_tac
                  simp only [hresOk, ↓reduceIte] at hEM
                  have hpc : (UScalar.cast .Usize f.param_count).val = f.param_count.val :=
                    U32.cast_Usize_val_eq _
                  have hlc : (UScalar.cast .Usize f.local_count).val = f.local_count.val :=
                    U32.cast_Usize_val_eq _
                  have hargsLen : (Slice.len args).val = args.val.length := Slice.len_val args
                  simp only [lift, bind_ok]
                  split
                  · rename_i hne
                    have harBad : args.val.length ≠ f.param_count.val := by scalar_tac
                    simp [hEM, harBad, EvalAgrees]
                  · rename_i heq
                    have hargs : ¬ (args.val.length ≠ f.param_count.val) := by scalar_tac
                    simp only [hargs, ↓reduceIte] at hEM
                    have hargs' : args.val.length = f.param_count.val := by omega
                    have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize f.param_count)
                        (UScalar.cast .Usize f.local_count)).val =
                        f.param_count.val + f.local_count.val := by
                      have hmax : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
                      have hmin : min (UScalar.max .Usize)
                          ((UScalar.cast .Usize f.param_count).val +
                            (UScalar.cast .Usize f.local_count).val) =
                          f.param_count.val + f.local_count.val := by
                        rw [hpc, hlc, hmax]; omega
                      simp only [core.num.Usize.saturating_add, UScalar.saturating_add, hmin]
                      show (BitVec.ofNat UScalarTy.Usize.numBits
                        (f.param_count.val + f.local_count.val)).toNat = _
                      rw [BitVec.toNat_ofNat]
                      apply Nat.mod_eq_of_lt
                      have hmaxEq : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
                        rw [← hmax]; simp [UScalar.max]
                      have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
                      omega
                    have h0 : (0#usize).val = 0 := rfl
                    have hnew : (alloc.vec.Vec.new Std.U32).val = [] := rfl
                    apply WP.spec_bind (eval_module_loop0_spec args (alloc.vec.Vec.new Std.U32) 0#usize
                      (by rw [h0]; omega) (by rw [hnew, h0, hargs']; simp; omega))
                    intro locals hlocals
                    rw [hnew, h0, List.drop_zero, List.nil_append] at hlocals
                    apply WP.spec_bind (eval_module_loop1_spec locals 0#usize
                      (UScalar.cast .Usize f.local_count) (by rw [h0]; omega)
                      (by rw [hlocals, hlc, h0, hargs']; omega))
                    intro locals1 hlocals1
                    rw [hlocals, hlc, h0, Nat.sub_zero] at hlocals1
                    have hl1len : locals1.val.length = f.param_count.val + f.local_count.val := by
                      rw [hlocals1, List.length_append, List.length_replicate, hargs']
                    have hvecLen : (alloc.vec.Vec.len locals1).val = locals1.val.length := by simp
                    split
                    · rename_i hbad
                      exfalso
                      scalar_tac
                    · simp only [alloc.vec.Vec.deref_mut]
                      apply WP.spec_bind (eval_expr_spec f.body locals1.slice)
                      rintro ⟨r, s'⟩ hr
                      have henv : u32sToList locals1.slice.val =
                          u32sToList args.val ++ List.replicate f.local_count.val 0 := by
                        have hsl : locals1.slice.val = locals1.val := rfl
                        rw [hsl, hlocals1]
                        simp [u32sToList, toUInt32_zero]
                      rw [henv] at hr
                      simp only [hEM]
                      cases r with
                      | Ok v => simp only at hr; simp [EvalAgrees, hr]
                      | Err err => simp only at hr; simp [EvalAgrees, hr]

/--
  For supported modules the size assumption of `eval_module_spec` always holds
  (at most `maxParams + maxExtraLocals = 20` locals), so the refinement is unconditional.
-/
theorem eval_module_spec_of_supported (m : magnetite_ir.Module) (args : Slice Std.U32)
    (hsupp : SupportedModule (toIRModule m)) :
    magnetite_ir.eval_module m args ⦃ res =>
      EvalAgrees res (evalModule (toIRModule m) (u32sToList args.val)) ⦄ := by
  apply eval_module_spec
  intro f hf
  rcases hsupp with ⟨_, _, f', hf', _, hpar, hloc, _⟩
  have hfs : (toIRModule m).functions = [toIRFunction f] := by simp [toIRModule, hf]
  rw [hfs] at hf'
  injection hf' with hfeq
  subst hfeq
  have hpar' : f.param_count.val ≤ 4 := hpar
  have hloc' : f.local_count.val ≤ 16 := hloc
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> omega

end Magnetite.Proofs.EvalRefinement
