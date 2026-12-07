import Magnetite.MiniIR.Spec
import Magnetite.Wasm.Syntax
import Magnetite.Wasm.Binary

/-
  Magnetite Milestone 1 — Clean Functional Reference Compiler (`MiniIR v1 -> Wasm Core 1.0`).

  Compiles MiniIR expressions both to structured `Wasm.Module` ASTs and directly
  to final `.wasm` byte streams, and proves that direct byte emission agrees
  identically with `Wasm.Binary.encodeModule (compileToWasm m)`.
-/

namespace Magnetite.Compiler

open Magnetite.MiniIR
open Magnetite.Wasm
open Magnetite.Wasm.Binary

/-- Translate a supported MiniIR `BinOp` to its WebAssembly Core 1.0 `Wasm.BinOp`. -/
def compileBinOp : MiniIR.BinOp → Option Wasm.BinOp
  | .add => some .i32Add
  | .sub => some .i32Sub
  | .and => some .i32And
  | .or => some .i32Or
  | .xor => some .i32Xor
  | .shl => some .i32Shl
  | .shrU => some .i32ShrU
  | .eq => some .i32Eq
  | .ne => some .i32Ne
  | .ltU => some .i32LtU
  | .leU => some .i32LeU
  | .gtU => some .i32GtU
  | .geU => some .i32GeU
  | .divS => none

/-- Compile a MiniIR expression into a structured WebAssembly Core 1.0 instruction list. -/
def compileExpr : MiniIR.Expr → Option (List Wasm.Instr)
  | .const v => some [.i32Const v]
  | .localGet idx => some [.localGet idx]
  | .localLet idx val body => do
      let valInstrs ← compileExpr val
      let bodyInstrs ← compileExpr body
      some (valInstrs ++ [.localSet idx] ++ bodyInstrs)
  | .binary op l r => do
      let lInstrs ← compileExpr l
      let rInstrs ← compileExpr r
      let wop ← compileBinOp op
      some (lInstrs ++ rInstrs ++ [.binop wop])
  | .ifElse c t e => do
      let cInstrs ← compileExpr c
      let tInstrs ← compileExpr t
      let eInstrs ← compileExpr e
      some (cInstrs ++ [.ifElse (.val .i32) tInstrs eInstrs])
  | .unsupported _ => none

/-- Direct bytecode emission of a MiniIR expression (mirrors Rust `emit_expr`). -/
def emitExprBytes : MiniIR.Expr → Option (List UInt8)
  | .const v => some (opI32Const :: encodeS32 v)
  | .localGet idx => some (opLocalGet :: encodeU32 (UInt32.ofNat idx))
  | .localLet idx val body => do
      let vb ← emitExprBytes val
      let bb ← emitExprBytes body
      some (vb ++ (opLocalSet :: encodeU32 (UInt32.ofNat idx)) ++ bb)
  | .binary op l r => do
      let lb ← emitExprBytes l
      let rb ← emitExprBytes r
      let wop ← compileBinOp op
      some (lb ++ rb ++ [encodeBinOp wop])
  | .ifElse c t e => do
      let cb ← emitExprBytes c
      let tb ← emitExprBytes t
      let eb ← emitExprBytes e
      some (cb ++ [opIf, tagValI32] ++ tb ++ [opElse] ++ eb ++ [opEnd])
  | .unsupported _ => none

/-- Compile a single validated MiniIR function into the intended `Wasm.Module`. -/
def compileFunctionToWasm (f : MiniIR.Function) : Option Wasm.Module := do
  let bodyInstrs ← compileExpr f.body
  let localGroups : List (Nat × ValType) :=
    if f.localCount == 0 then [] else [(f.localCount, .i32)]
  some {
    types := [{ params := List.replicate f.paramCount .i32, results := [.i32] }]
    imports := []
    funcs := [0]
    tables := []
    memories := []
    globals := []
    exports := [{ name := f.name, desc := .func 0 }]
    start := none
    elements := []
    codes := [{ locals := localGroups, body := bodyInstrs }]
    datas := []
  }

/-- Reference compiler from `MiniIR.Module` to `Wasm.Module`. -/
def compileToWasm (m : MiniIR.Module) : Option Wasm.Module :=
  if m.version != miniIRVersion then none
  else if m.featureFlags != 0 then none
  else match m.functions with
  | [f] =>
      if !isValidExportName f.name then none
      else if f.paramCount > maxParams then none
      else if f.localCount > maxExtraLocals then none
      else if f.resultCount != 1 then none
      else if !exprWellFormedB (f.paramCount + f.localCount) f.body then none
      else if nodeCount f.body > maxExprNodes then none
      else if stackDepth f.body > maxStackDepth then none
      else if controlDepth f.body > maxControlDepth then none
      else compileFunctionToWasm f
  | _ => none

/-- Reference compiler directly to final `.wasm` bytes. -/
def compileModuleBytes (m : MiniIR.Module) : Option (List UInt8) :=
  (compileToWasm m).map encodeModule

theorem encodeInstrs_append (xs ys : List Wasm.Instr) :
    encodeInstrs (xs ++ ys) = encodeInstrs xs ++ encodeInstrs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [encodeInstrs, ih, List.append_assoc]

/-- Direct bytecode emission `emitExprBytes` equals `encodeInstrs` of `compileExpr`. -/
theorem emitExprBytes_eq_encodeInstrs (e : MiniIR.Expr) :
    emitExprBytes e = (compileExpr e).map encodeInstrs := by
  induction e with
  | const v =>
      simp [emitExprBytes, compileExpr, encodeInstrs, encodeInstr]
  | localGet idx =>
      simp [emitExprBytes, compileExpr, encodeInstrs, encodeInstr]
  | localLet idx val body ihv ihb =>
      simp only [emitExprBytes, compileExpr, Option.bind_eq_bind]
      rw [ihv, ihb]
      cases compileExpr val <;> cases compileExpr body <;>
        simp [encodeInstrs_append, encodeInstrs, encodeInstr, List.append_assoc]
  | binary op l r ihl ihr =>
      simp only [emitExprBytes, compileExpr, Option.bind_eq_bind]
      rw [ihl, ihr]
      cases compileExpr l <;> cases compileExpr r <;> cases compileBinOp op <;>
        simp [encodeInstrs_append, encodeInstrs, encodeInstr, List.append_assoc]
  | ifElse c t e ihc iht ihe =>
      simp only [emitExprBytes, compileExpr, Option.bind_eq_bind]
      rw [ihc, iht, ihe]
      cases compileExpr c <;> cases compileExpr t <;> cases compileExpr e <;>
        simp [encodeInstrs_append, encodeInstrs, encodeInstr, encodeBlockType, encodeValType,
              List.append_assoc]
  | unsupported _ =>
      simp [emitExprBytes, compileExpr]

/-- Every well-formed expression compiles cleanly to Wasm instructions. -/
theorem compileExpr_total (totalLocals : Nat) (e : MiniIR.Expr)
    (hwf : ExprWellFormed totalLocals e) :
    ∃ instrs, compileExpr e = some instrs := by
  induction e with
  | const v => exact ⟨[.i32Const v], rfl⟩
  | localGet idx => exact ⟨[.localGet idx], rfl⟩
  | localLet idx val body ihv ihb =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨_, hv⟩, hb⟩
      rcases ihv hv with ⟨vi, hvi⟩
      rcases ihb hb with ⟨bi, hbi⟩
      exact ⟨vi ++ [.localSet idx] ++ bi, by simp [compileExpr, hvi, hbi]⟩
  | binary op l r ihl ihr =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hop, hl⟩, hr⟩
      rcases ihl hl with ⟨li, hli⟩
      rcases ihr hr with ⟨ri, hri⟩
      have hbo : ∃ wop, compileBinOp op = some wop := by
        cases op <;> simp [isSupportedBinOp, compileBinOp] at hop ⊢
      rcases hbo with ⟨wop, hwop⟩
      exact ⟨li ++ ri ++ [.binop wop], by simp [compileExpr, hli, hri, hwop]⟩
  | ifElse c t e ihc iht ihe =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht⟩, he⟩
      rcases ihc hc with ⟨ci, hci⟩
      rcases iht ht with ⟨ti, hti⟩
      rcases ihe he with ⟨ei, hei⟩
      exact ⟨ci ++ [.ifElse (.val .i32) ti ei], by simp [compileExpr, hci, hti, hei]⟩
  | unsupported _ =>
      simp [ExprWellFormed, exprWellFormedB] at hwf

/-- Exact iff characterization of `compileToWasm` success vs `SupportedModule`. -/
theorem compileToWasm_isSome_iff (m : MiniIR.Module) :
    (compileToWasm m).isSome = true ↔ SupportedModule m := by
  constructor
  · intro h
    unfold compileToWasm at h
    split at h
    · simp at h
    · rename_i hver
      split at h
      · simp at h
      · rename_i hfeat
        cases hfs : m.functions with
        | nil => simp [hfs] at h
        | cons f tail =>
            cases tail with
            | cons _ _ => simp [hfs] at h
            | nil =>
                simp only [hfs] at h
                split at h; · simp at h
                split at h; · simp at h
                split at h; · simp at h
                split at h; · simp at h
                split at h; · simp at h
                split at h; · simp at h
                split at h; · simp at h
                split at h; · simp at h
                rename_i hname hpar hloc hres hwf hnod hstk hctl
                refine ⟨?_, ?_, f, hfs, ?_⟩
                · simp at hver; exact hver
                · simp at hfeat; exact hfeat
                · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [ValidExportName] at hname ⊢; exact hname
                  · omega
                  · omega
                  · simp at hres; exact hres
                  · simp [ExprWellFormed] at hwf ⊢; exact hwf
                  · omega
                  · omega
                  · omega
  · intro hsupp
    rcases hsupp with ⟨hver, hfeat, f, hfs, hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
    rcases compileExpr_total (f.paramCount + f.localCount) f.body hwf with ⟨instrs, hinstrs⟩
    have hname' : isValidExportName f.name = true := hname
    have hwf' : exprWellFormedB (f.paramCount + f.localCount) f.body = true := hwf
    have hpar' : ¬(f.paramCount > maxParams) := by omega
    have hloc' : ¬(f.localCount > maxExtraLocals) := by omega
    have hnod' : ¬(nodeCount f.body > maxExprNodes) := by omega
    have hstk' : ¬(stackDepth f.body > maxStackDepth) := by omega
    have hctl' : ¬(controlDepth f.body > maxControlDepth) := by omega
    simp [compileToWasm, compileFunctionToWasm, hver, hfeat, hfs, hname', hpar', hloc',
          hres, hwf', hnod', hstk', hctl', hinstrs]

end Magnetite.Compiler
