import Magnetite.WasmV2.Syntax

/-!
# WebAssembly Core 1.0 v2 Profile Validator (`Magnetite.WasmV2.Validate`)

Establishes WebAssembly Core 1.0 structural framing and static validity for the v2 profile:
- `structureBody` parses the flat decoded `List Instr` strictly into nested `List SInstr`
  (balanced `block`/`loop`/`if`/`else`/`end`, `else` only inside `if` and at most once,
  ending cleanly at the function-closing `end` with no trailing tokens).
- `validateModule` checks:
  - at most 1 linear memory (`memory 0`) with Core 1.0 page limits (`min ≤ max ≤ 65536`);
  - `funcs.length == codes.length`, every type index valid;
  - unique export names, valid exported function and memory indices;
  - every function body expands locals cleanly (`expandLocalGroups`), frames cleanly
    (`structureBody`), and passes Core 1.0 stack/type/local/label/memory-alignment/call validation
    (with standard unreachable-state stack polymorphism).
- No imports, tables, globals, start section, elements, or data segments exist in `Module`
  (rejected directly by `Binary.decodeWasmV2Module`).
-/

namespace Magnetite.WasmV2.Validate

open Magnetite.WasmV2

/-- Structured WebAssembly Core 1.0 instruction derived deterministically from flat `List Instr`. -/
inductive SInstr where
  | plain (instr : Instr)
  | block (bt : BlockType) (body : List SInstr)
  | loop (bt : BlockType) (body : List SInstr)
  | ifElse (bt : BlockType) (thenBody : List SInstr) (elseBody : List SInstr)
  deriving Repr

/-- Open control-frame accumulator used by `structureLoop`. -/
inductive OpenFrame where
  | block (bt : BlockType) (before : List SInstr)
  | loop (bt : BlockType) (before : List SInstr)
  | ifThen (bt : BlockType) (before : List SInstr)
  | ifElse (bt : BlockType) (before : List SInstr) (thenBody : List SInstr)
  deriving Repr

/-- Structurally parse a flat WebAssembly instruction stream into nested `SInstr` nodes.
    The stream must terminate with the function-closing `.end` token at empty frame stack. -/
def structureLoop : List OpenFrame → List SInstr → List Instr → Option (List SInstr)
  | [], acc, [.end] => some acc.reverse
  | frames, acc, instr :: rest =>
      match instr with
      | .block bt => structureLoop (.block bt acc :: frames) [] rest
      | .loop bt => structureLoop (.loop bt acc :: frames) [] rest
      | .if_ bt => structureLoop (.ifThen bt acc :: frames) [] rest
      | .else_ =>
          match frames with
          | .ifThen bt before :: frames' =>
              structureLoop (.ifElse bt before acc.reverse :: frames') [] rest
          | _ => none
      | .end =>
          match frames with
          | .block bt before :: frames' =>
              structureLoop frames' (.block bt acc.reverse :: before) rest
          | .loop bt before :: frames' =>
              structureLoop frames' (.loop bt acc.reverse :: before) rest
          | .ifThen bt before :: frames' =>
              structureLoop frames' (.ifElse bt acc.reverse [] :: before) rest
          | .ifElse bt before thenBody :: frames' =>
              structureLoop frames' (.ifElse bt thenBody acc.reverse :: before) rest
          | [] => none
      | other => structureLoop frames (.plain other :: acc) rest
  | _, _, _ => none

/-- Deterministically structure a decoded function body ending at the function-closing `.end`. -/
def structureBody (body : List Instr) : Option (List SInstr) :=
  structureLoop [] [] body

/-- Result types of a `BlockType`. -/
def blockResultTypes : BlockType → List ValType
  | .empty => []
  | .val t => [t]

/-- Natural alignment `log2(bytes)` for a memory load/store instruction, or `none` if not a memory op. -/
def memOpMaxAlignLog2 : Instr → Option Nat
  | .i32Load8S _ | .i32Load8U _ | .i64Load8S _ | .i64Load8U _
  | .i32Store8 _ | .i64Store8 _ => some 0
  | .i32Load16S _ | .i32Load16U _ | .i64Load16S _ | .i64Load16U _
  | .i32Store16 _ | .i64Store16 _ => some 1
  | .i32Load _ | .i64Load32S _ | .i64Load32U _
  | .i32Store _ | .i64Store32 _ => some 2
  | .i64Load _ | .i64Store _ => some 3
  | _ => none

/-- Static validation state for a single structured block sequence. -/
structure ValidState where
  stack : List ValType
  unreachable : Bool
  deriving DecidableEq, Repr

/-- Pop an expected operand type from a (possibly polymorphic unreachable) operand stack. -/
def popExpect (st : ValidState) (expected : ValType) : Option ValidState :=
  if st.unreachable then
    match st.stack with
    | [] => some st
    | t :: rest => if t == expected then some { st with stack := rest } else none
  else
    match st.stack with
    | t :: rest => if t == expected then some { st with stack := rest } else none
    | [] => none

/-- Pop a list of expected operand types (rightmost operand is on top of stack). -/
def popExpectListRev (st : ValidState) : List ValType → Option ValidState
  | [] => some st
  | t :: ts =>
      match popExpect st t with
      | none => none
      | some st' => popExpectListRev st' ts

/-- Pop a list of expected operand types given in parameter order (left-to-right push order). -/
def popExpectList (st : ValidState) (tys : List ValType) : Option ValidState :=
  popExpectListRev st tys.reverse

/-- Push a list of result types (left-to-right push order; last element ends on top). -/
def pushList (st : ValidState) (tys : List ValType) : ValidState :=
  { st with stack := tys.reverse ++ st.stack }

/-- Lookup a function's `FuncType` in a `Module`. -/
def moduleFuncType (m : Module) (fidx : Nat) : Option FuncType :=
  match m.funcs[fidx]? with
  | none => none
  | some tidx => m.types[tidx.toNat]?

/-- Validate a single non-control plain instruction. -/
def validatePlain (m : Module) (locals : List ValType) (labels : List (List ValType))
    (retTys : List ValType) (st : ValidState) (instr : Instr) : Option ValidState :=
  match instr with
  | .unreachable => some { stack := [], unreachable := true }
  | .br lbl =>
      match labels[lbl.toNat]? with
      | none => none
      | some ltys =>
          match popExpectList st ltys with
          | none => none
          | some _ => some { stack := [], unreachable := true }
  | .brTable tbl defLbl =>
      match popExpect st .i32 with
      | none => none
      | some st1 =>
          match labels[defLbl.toNat]? with
          | none => none
          | some defTys =>
              if tbl.all (fun l => labels[l.toNat]? == some defTys) then
                match popExpectList st1 defTys with
                | none => none
                | some _ => some { stack := [], unreachable := true }
              else none
  | .ret =>
      match popExpectList st retTys with
      | none => none
      | some _ => some { stack := [], unreachable := true }
  | .call fidx =>
      match moduleFuncType m fidx.toNat with
      | none => none
      | some ft =>
          match popExpectList st ft.params with
          | none => none
          | some st1 => some (pushList st1 ft.results)
  | .localGet idx =>
      match locals[idx.toNat]? with
      | none => none
      | some t => some (pushList st [t])
  | .localSet idx =>
      match locals[idx.toNat]? with
      | none => none
      | some t => popExpect st t
  | .i32Const _ => some (pushList st [.i32])
  | .i64Const _ => some (pushList st [.i64])
  | .i32Load ma | .i32Load8S ma | .i32Load8U ma | .i32Load16S ma | .i32Load16U ma =>
      match memOpMaxAlignLog2 instr with
      | some maxAl =>
          if m.memories.isEmpty || ma.align.toNat > maxAl then none
          else (popExpect st .i32).map (fun s => pushList s [.i32])
      | none => none
  | .i64Load ma | .i64Load8S ma | .i64Load8U ma | .i64Load16S ma | .i64Load16U ma
  | .i64Load32S ma | .i64Load32U ma =>
      match memOpMaxAlignLog2 instr with
      | some maxAl =>
          if m.memories.isEmpty || ma.align.toNat > maxAl then none
          else (popExpect st .i32).map (fun s => pushList s [.i64])
      | none => none
  | .i32Store ma | .i32Store8 ma | .i32Store16 ma =>
      match memOpMaxAlignLog2 instr with
      | some maxAl =>
          if m.memories.isEmpty || ma.align.toNat > maxAl then none
          else popExpectList st [.i32, .i32]
      | none => none
  | .i64Store ma | .i64Store8 ma | .i64Store16 ma | .i64Store32 ma =>
      match memOpMaxAlignLog2 instr with
      | some maxAl =>
          if m.memories.isEmpty || ma.align.toNat > maxAl then none
          else popExpectList st [.i32, .i64]
      | none => none
  | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
  | .i32LeS | .i32LeU | .i32GeS | .i32GeU
  | .i32Add | .i32Sub | .i32And | .i32Or | .i32Xor
  | .i32Shl | .i32ShrS | .i32ShrU =>
      (popExpectList st [.i32, .i32]).map (fun s => pushList s [.i32])
  | .i64Eq | .i64Ne | .i64LtS | .i64LtU | .i64GtS | .i64GtU
  | .i64LeS | .i64LeU | .i64GeS | .i64GeU =>
      (popExpectList st [.i64, .i64]).map (fun s => pushList s [.i32])
  | .i64Add | .i64Sub | .i64And | .i64Or | .i64Xor
  | .i64Shl | .i64ShrS | .i64ShrU =>
      (popExpectList st [.i64, .i64]).map (fun s => pushList s [.i64])
  | .i32WrapI64 =>
      (popExpect st .i64).map (fun s => pushList s [.i32])
  | .i64ExtendI32S | .i64ExtendI32U =>
      (popExpect st .i32).map (fun s => pushList s [.i64])
  | .block _ | .loop _ | .if_ _ | .else_ | .end => none

/-- Check that a block body terminates matching `expected`. -/
def checkEndStack (st : ValidState) (expected : List ValType) : Bool :=
  match popExpectList st expected with
  | some st' => st'.stack.isEmpty
  | none => false

mutual
  /-- Validate a single structured instruction. -/
  def validateSInstr (m : Module) (locals : List ValType) (labels : List (List ValType))
      (retTys : List ValType) (st : ValidState) : SInstr → Option ValidState
    | .plain i => validatePlain m locals labels retTys st i
    | .block bt body =>
        let rt := blockResultTypes bt
        match validateSInstrs m locals (rt :: labels) retTys { stack := [], unreachable := false } body with
        | some endSt =>
            if checkEndStack endSt rt then some (pushList st rt) else none
        | none => none
    | .loop bt body =>
        let rt := blockResultTypes bt
        match validateSInstrs m locals ([] :: labels) retTys { stack := [], unreachable := false } body with
        | some endSt =>
            if checkEndStack endSt rt then some (pushList st rt) else none
        | none => none
    | .ifElse bt thenBody elseBody =>
        let rt := blockResultTypes bt
        match popExpect st .i32 with
        | none => none
        | some st1 =>
            match validateSInstrs m locals (rt :: labels) retTys { stack := [], unreachable := false } thenBody,
                  validateSInstrs m locals (rt :: labels) retTys { stack := [], unreachable := false } elseBody with
            | some endT, some endE =>
                if checkEndStack endT rt && checkEndStack endE rt then
                  some (pushList st1 rt)
                else none
            | _, _ => none

  /-- Validate a sequence of structured instructions left-to-right. -/
  def validateSInstrs (m : Module) (locals : List ValType) (labels : List (List ValType))
      (retTys : List ValType) (st : ValidState) : List SInstr → Option ValidState
    | [] => some st
    | i :: is =>
        match validateSInstr m locals labels retTys st i with
        | none => none
        | some st' => validateSInstrs m locals labels retTys st' is
end

/-- Validate a single memory limits entry (Core 1.0 §3.3.1: `min ≤ max ≤ 65536`). -/
def validMemLimits (lim : MemLimits) : Bool :=
  lim.min.toNat ≤ maxWasmPages &&
  match lim.max with
  | none => true
  | some mx => lim.min ≤ mx && mx.toNat ≤ maxWasmPages

/-- Check that export names are pairwise distinct. -/
def uniqueExportNames : List Export → Bool
  | [] => true
  | e :: es => !es.any (fun e' => e'.name == e.name) && uniqueExportNames es

/-- Validate a single export entry against module function and memory counts. -/
def validExport (m : Module) (ex : Export) : Bool :=
  match ex.desc with
  | .func idx => decide (idx.toNat < m.funcs.length)
  | .mem idx => decide (idx.toNat < m.memories.length)

/-- Validate a single function definition at index `i`. -/
def validateFuncBody (m : Module) (tidx : UInt32) (cb : CodeBody) : Bool :=
  match m.types[tidx.toNat]? with
  | none => false
  | some ft =>
      match expandLocalGroups cb.localGroups with
      | none => false
      | some extra =>
          match structureBody cb.body with
          | none => false
          | some sbody =>
              let locals := ft.params ++ extra
              match validateSInstrs m locals [ft.results] ft.results
                  { stack := [], unreachable := false } sbody with
              | some endSt => checkEndStack endSt ft.results
              | none => false

def validateAllFuncs (m : Module) : List UInt32 → List CodeBody → Bool
  | [], [] => true
  | tidx :: tidxs, cb :: cbs => validateFuncBody m tidx cb && validateAllFuncs m tidxs cbs
  | _, _ => false

/-- Validate a decoded WebAssembly Core 1.0 v2 module. -/
def validateModule (m : Module) : Bool :=
  m.memories.length ≤ 1 &&
  m.memories.all validMemLimits &&
  m.funcs.length == m.codes.length &&
  uniqueExportNames m.exports &&
  m.exports.all (validExport m) &&
  validateAllFuncs m m.funcs m.codes

/-- Prop wrapper for module validity. -/
def ValidModule (m : Module) : Prop :=
  validateModule m = true

/-- Helper lemmas for `structureLoop` composition. -/
theorem structureLoop_plain_append (frames : List OpenFrame) (acc : List SInstr)
    (xs ys : List Instr)
    (hplain : ∀ i ∈ xs, match i with
      | .block _ | .loop _ | .if_ _ | .else_ | .end => False
      | _ => True) :
    structureLoop frames acc (xs ++ ys) =
      structureLoop frames ((xs.map SInstr.plain).reverse ++ acc) ys := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      have hx := hplain x (by simp)
      have hxs : ∀ i ∈ xs, match i with
          | .block _ | .loop _ | .if_ _ | .else_ | .end => False
          | _ => True := fun i hi => hplain i (by simp [hi])
      simp only [List.cons_append, List.map_cons, List.reverse_cons, List.append_assoc]
      cases x <;> simp_all [structureLoop]

theorem structureLoop_block (frames : List OpenFrame) (acc body : List SInstr)
    (xs ys : List Instr) (bt : BlockType)
    (hbody : structureLoop (.block bt acc :: frames) [] (xs ++ [.end] ++ ys) =
      structureLoop frames (.block bt body :: acc) ys) :
    structureLoop frames acc (.block bt :: (xs ++ [.end] ++ ys)) =
      structureLoop frames (.block bt body :: acc) ys := by
  simpa [structureLoop] using hbody

theorem structureLoop_loop (frames : List OpenFrame) (acc body : List SInstr)
    (xs ys : List Instr) (bt : BlockType)
    (hbody : structureLoop (.loop bt acc :: frames) [] (xs ++ [.end] ++ ys) =
      structureLoop frames (.loop bt body :: acc) ys) :
    structureLoop frames acc (.loop bt :: (xs ++ [.end] ++ ys)) =
      structureLoop frames (.loop bt body :: acc) ys := by
  simpa [structureLoop] using hbody

end Magnetite.WasmV2.Validate
