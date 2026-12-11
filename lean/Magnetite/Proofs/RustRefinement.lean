import Aeneas
import Magnetite.Extracted.MagnetiteWasmCore
import Magnetite.MiniIR.Spec
import Magnetite.Wasm.Syntax
import Magnetite.Wasm.Binary
import Magnetite.Compiler.Spec
import Magnetite.Proofs.Leb128
import Magnetite.Proofs.BinaryRoundTrip

/-
  Magnetite Milestone 1 — Implementation Refinement Proof (Rust Core ↔ Lean Model).

  Connects the actual Charon+Aeneas-extracted Rust backend core
  (`magnetite_wasm_core.compile_module` and `magnetite_wasm_core.compile_module_with_config`)
  directly to the verified Lean 4 compiler specification (`Magnetite.Compiler.compileModuleBytes`).

  Proves:
  1. Panic-freedom and termination on ALL Rust inputs and configurations;
  2. Bit-for-bit byte equality between the Rust-emitted `Vec<u8>` and `compileModuleBytes`;
  3. Exact supported-domain completeness (every supported input yields `Ok(bytes)`);
  4. Explicit rejection of every unsupported input or config (`Err(e)` without panicking).
-/

namespace Magnetite.Proofs.RustRefinement

open Aeneas Aeneas.Std Result ControlFlow WP
open magnetite_ir.magnetite_wasm_core
open Magnetite.MiniIR
open Magnetite.Wasm
open Magnetite.Wasm.Binary
open Magnetite.Compiler
open Magnetite.Proofs.Leb128
open Magnetite.Proofs.BinaryRoundTrip

/-! ### Exact Structural Bridges from Extracted Rust Types to Pure Lean Spec Types -/

def u8ToUInt8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv
def u32ToUInt32 (x : Std.U32) : UInt32 := UInt32.ofBitVec x.bv
def bytesToList (xs : List Std.U8) : List UInt8 := xs.map u8ToUInt8

def toIRBinOp : magnetite_ir.BinOp → MiniIR.BinOp
  | .Add => .add
  | .Sub => .sub
  | .And => .and
  | .Or => .or
  | .Xor => .xor
  | .Shl => .shl
  | .ShrU => .shrU
  | .Eq => .eq
  | .Ne => .ne
  | .LtU => .ltU
  | .LeU => .leU
  | .GtU => .gtU
  | .GeU => .geU
  | .DivS => .divS

def toIRExpr : magnetite_ir.Expr → MiniIR.Expr
  | .Const v => .const (u32ToUInt32 v)
  | .LocalGet idx => .localGet idx.val
  | .LocalLet idx val body => .localLet idx.val (toIRExpr val) (toIRExpr body)
  | .Binary op l r => .binary (toIRBinOp op) (toIRExpr l) (toIRExpr r)
  | .IfElse c t e => .ifElse (toIRExpr c) (toIRExpr t) (toIRExpr e)
  | .Unsupported tag => .unsupported tag.val

def toIRFunction (f : magnetite_ir.Function) : MiniIR.Function :=
  { «name» := bytesToList f.«name».val
    paramCount := f.param_count.val
    localCount := f.local_count.val
    resultCount := f.result_count.val
    body := toIRExpr f.body }

def toIRModule (m : magnetite_ir.Module) : MiniIR.Module :=
  { version := m.version.val
    featureFlags := m.feature_flags.val
    functions := m.functions.val.map toIRFunction }

def toIRConfig (c : CompileConfig) : MiniIR.Config :=
  { profileId := c.profile_id.val
    maxParams := c.max_params.val
    maxExtraLocals := c.max_extra_locals.val
    maxStackDepth := c.max_stack_depth.val
    maxControlDepth := c.max_control_depth.val
    maxExprNodes := c.max_expr_nodes.val
    maxExportNameLen := c.max_export_name_len.val }

/-! ### Scalar, Bitwise, and Constant Conversion Lemmas -/

private theorem usize_max_ge_u32_max : 4294967295 ≤ Usize.max := by
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rcases Usize.bounds_eq with h | h <;> rw [h]
  · omega
  · omega

private theorem u32_max_eq : U32.max = 4294967295 := by
  simp [U32.max, U32.numBits]

private theorem u8_eq_of_bv {a b : Std.U8} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; congr

private theorem u32_eq_of_bv {a b : Std.U32} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; congr

private theorem u8ToUInt8_eq_of_val {x : Std.U8} {y : UInt8} (h : x.val = y.toNat) :
    u8ToUInt8 x = y := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change x.val = y.toNat
  exact h

private theorem u32ToUInt32_eq_of_val {x : Std.U32} {y : UInt32} (h : x.val = y.toNat) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change x.val = y.toNat
  exact h

private theorem u8ToUInt8_of_bv (x : Std.U8) (y : UInt8) (h : x.bv = y.toBitVec) :
    u8ToUInt8 x = y := by
  apply UInt8.eq_of_toBitVec_eq
  exact h

private theorem u32ToUInt32_of_bv (x : Std.U32) (y : UInt32) (h : x.bv = y.toBitVec) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq
  exact h

private theorem u32_cast_u8_toUInt8 (x : Std.U32) :
    u8ToUInt8 (UScalar.cast .U8 x) = (u32ToUInt32 x).toUInt8 := by
  apply u8ToUInt8_eq_of_val
  simp [UScalar.cast_val_eq]
  rfl

private theorem u32_and_toUInt32 (x y : Std.U32) :
    u32ToUInt32 (x &&& y) = u32ToUInt32 x &&& u32ToUInt32 y := by
  apply u32ToUInt32_of_bv
  simp [u32ToUInt32, UScalar.bv_and]

private theorem u32_or_toUInt32 (x y : Std.U32) :
    u32ToUInt32 (x ||| y) = u32ToUInt32 x ||| u32ToUInt32 y := by
  apply u32ToUInt32_of_bv
  simp [u32ToUInt32, UScalar.bv_or]

private theorem u8_and_toUInt8 (x y : Std.U8) :
    u8ToUInt8 (x &&& y) = u8ToUInt8 x &&& u8ToUInt8 y := by
  apply u8ToUInt8_of_bv
  simp [u8ToUInt8, UScalar.bv_and]

private theorem u8_or_toUInt8 (x y : Std.U8) :
    u8ToUInt8 (x ||| y) = u8ToUInt8 x ||| u8ToUInt8 y := by
  apply u8ToUInt8_of_bv
  simp [u8ToUInt8, UScalar.bv_or]

private theorem u32_shr7_spec (x : Std.U32) :
    (x >>> 7#i32) ⦃ r => u32ToUInt32 r = u32ToUInt32 x >>> 7 ⦄ := by
  step
  apply u32ToUInt32_of_bv
  simp [u32ToUInt32, *]

private theorem bytesToList_append (xs ys : List Std.U8) :
    bytesToList (xs ++ ys) = bytesToList xs ++ bytesToList ys :=
  List.map_append

private theorem const_sec_type : u8ToUInt8 WASM_SECTION_TYPE = secIdType := by
  unfold WASM_SECTION_TYPE; rfl
private theorem const_sec_func : u8ToUInt8 WASM_SECTION_FUNCTION = secIdFunction := by
  unfold WASM_SECTION_FUNCTION; rfl
private theorem const_sec_export : u8ToUInt8 WASM_SECTION_EXPORT = secIdExport := by
  unfold WASM_SECTION_EXPORT; rfl
private theorem const_sec_code : u8ToUInt8 WASM_SECTION_CODE = secIdCode := by
  unfold WASM_SECTION_CODE; rfl
private theorem const_functype : u8ToUInt8 WASM_FUNCTYPE = tagFuncType := by
  unfold WASM_FUNCTYPE; rfl
private theorem const_val_i32 : u8ToUInt8 WASM_VALTYPE_I32 = encodeValType .i32 := by
  unfold WASM_VALTYPE_I32; rfl
private theorem const_val_i32_tag : u8ToUInt8 WASM_VALTYPE_I32 = tagValI32 := by
  unfold WASM_VALTYPE_I32; rfl
private theorem const_export_func : u8ToUInt8 WASM_EXPORT_FUNC = tagExportFunc := by
  unfold WASM_EXPORT_FUNC; rfl
private theorem const_op_if : u8ToUInt8 OP_IF = opIf := by unfold OP_IF; rfl
private theorem const_op_else : u8ToUInt8 OP_ELSE = opElse := by unfold OP_ELSE; rfl
private theorem const_op_end : u8ToUInt8 OP_END = opEnd := by unfold OP_END; rfl
private theorem const_op_local_get : u8ToUInt8 OP_LOCAL_GET = opLocalGet := by
  unfold OP_LOCAL_GET; rfl
private theorem const_op_local_set : u8ToUInt8 OP_LOCAL_SET = opLocalSet := by
  unfold OP_LOCAL_SET; rfl
private theorem const_op_i32_const : u8ToUInt8 OP_I32_CONST = opI32Const := by
  unfold OP_I32_CONST; rfl

/-! ### Helper Function Specifications -/

@[step]
theorem sat_add_u32_spec (a b : Std.U32) :
    sat_add_u32 a b ⦃ r => r.val = min (a.val + b.val) U32.max ⦄ := by
  unfold sat_add_u32
  have hEq : core.num.U32.MAX.val = U32.max := by
    rw [u32_max_eq]; unfold core.num.U32.MAX; decide
  have hmax : a.val ≤ core.num.U32.MAX.val := by scalar_tac
  step
  split
  · simp only [spec_ok]; scalar_tac
  · step; scalar_tac

@[step]
theorem max_u32_spec (a b : Std.U32) :
    max_u32 a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold max_u32
  split <;> simp <;> scalar_tac

@[step]
theorem is_valid_config_spec (cfg : CompileConfig) :
    is_valid_config cfg ⦃ b => b = true ↔ ValidConfig (toIRConfig cfg) ⦄ := by
  unfold is_valid_config ValidConfig toIRConfig Config.milestone1
  simp only [PROFILE_ID_WASM10_PURE, MAX_PARAMS, MAX_EXTRA_LOCALS, MAX_STACK_DEPTH,
             MAX_CONTROL_DEPTH, MAX_EXPR_NODES, MAX_EXPORT_NAME_LEN,
             profileIdWasm10Pure, maxParams, maxExtraLocals, maxStackDepth,
             maxControlDepth, maxExprNodes, maxExportNameLen]
  by_cases h1 : cfg.profile_id = 1#u32
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cfg.max_params = 4#u32
    · simp only [h2, ↓reduceIte]
      by_cases h3 : cfg.max_extra_locals = 16#u32
      · simp only [h3, ↓reduceIte]
        by_cases h4 : cfg.max_stack_depth = 64#u32
        · simp only [h4, ↓reduceIte]
          by_cases h5 : cfg.max_control_depth = 32#u32
          · simp only [h5, ↓reduceIte]
            by_cases h6 : cfg.max_expr_nodes = 1024#u32
            · simp only [h6, ↓reduceIte, spec_ok, decide_eq_true_eq]
              constructor
              · intro h7; rw [h7]; rfl
              · intro heq
                have h7v : cfg.max_export_name_len.val = 64 := congrArg MiniIR.Config.maxExportNameLen heq
                apply UScalar.eq_of_val_eq; exact h7v
            · simp only [h6, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
              intro heq; apply h6; apply UScalar.eq_of_val_eq
              exact congrArg MiniIR.Config.maxExprNodes heq
          · simp only [h5, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
            intro heq; apply h5; apply UScalar.eq_of_val_eq
            exact congrArg MiniIR.Config.maxControlDepth heq
        · simp only [h4, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
          intro heq; apply h4; apply UScalar.eq_of_val_eq
          exact congrArg MiniIR.Config.maxStackDepth heq
      · simp only [h3, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        intro heq; apply h3; apply UScalar.eq_of_val_eq
        exact congrArg MiniIR.Config.maxExtraLocals heq
    · simp only [h2, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
      intro heq; apply h2; apply UScalar.eq_of_val_eq
      exact congrArg MiniIR.Config.maxParams heq
  · simp only [h1, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
    intro heq; apply h1; apply UScalar.eq_of_val_eq
    exact congrArg MiniIR.Config.profileId heq

private theorem is_valid_export_name_loop_spec
    (nm : Slice Std.U8) (len i : Std.Usize) (ok1 : Bool)
    (hlen : len.val = nm.val.length)
    (hi : i.val ≤ nm.val.length) :
    is_valid_export_name_loop nm len i ok1 ⦃ r =>
      r = (ok1 && (bytesToList (nm.val.drop i.val)).all isPrintableAsciiByte) ⦄ := by
  unfold is_valid_export_name_loop
  apply loop.spec_decr_nat
    (measure := fun (idx, _) => nm.val.length - idx.val)
    (inv := fun (idx, acc) =>
      idx.val ≤ nm.val.length ∧
      (acc && (bytesToList (nm.val.drop idx.val)).all isPrintableAsciiByte) =
      (ok1 && (bytesToList (nm.val.drop i.val)).all isPrintableAsciiByte))
  · rintro ⟨idx, acc⟩ ⟨hidx, hinv⟩
    dsimp only
    unfold is_valid_export_name_loop.body
    split
    · rename_i hlt
      have hltVal : idx.val < len.val := hlt
      have hidx_lt : idx.val < nm.val.length := by omega
      step as ⟨b, hb⟩
      have hb_eq : b = nm.val[idx.val] := by simp [hb]
      have hdrop : nm.val.drop idx.val = nm.val[idx.val] :: nm.val.drop (idx.val + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      have hpa : isPrintableAsciiByte (u8ToUInt8 b) = decide (33 ≤ b.val ∧ b.val ≤ 126) := by
        unfold isPrintableAsciiByte
        change (decide (33 ≤ b.val) && decide (b.val ≤ 126)) = decide (33 ≤ b.val ∧ b.val ≤ 126)
        by_cases h1 : 33 ≤ b.val <;> by_cases h2 : b.val ≤ 126 <;> simp [h1, h2]
      have hok2_step :
          (if b < 33#u8 then ok false else if b > 126#u8 then ok false else ok acc) ⦃ ok2 =>
            ok2 = (acc && isPrintableAsciiByte (u8ToUInt8 b)) ⦄ := by
        split
        · rename_i hlt33
          simp only [spec_ok, hpa]
          have : ¬(33 ≤ b.val ∧ b.val ≤ 126) := by scalar_tac
          simp [this]
        · split
          · rename_i hge33 hgt126
            simp only [spec_ok, hpa]
            have : ¬(33 ≤ b.val ∧ b.val ≤ 126) := by scalar_tac
            simp [this]
          · rename_i hge33 hle126
            simp only [spec_ok, hpa]
            have : 33 ≤ b.val ∧ b.val ≤ 126 := by scalar_tac
            simp [this]
      apply WP.spec_bind hok2_step
      intro ok2 hok2
      step as ⟨idx1, hidx1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← hinv, hdrop]
      simp only [bytesToList, List.map_cons, List.all_cons, hok2, ← hb_eq, hidx1, Bool.and_assoc]
    · rename_i hge
      have hgeVal : ¬(idx.val < len.val) := hge
      have heq : idx.val = nm.val.length := by omega
      simp only [spec_ok]
      rw [← hinv, heq, List.drop_length]
      simp [bytesToList]
  · exact ⟨hi, rfl⟩

@[step]
theorem is_valid_export_name_spec (nm : Slice Std.U8) :
    is_valid_export_name nm ⦃ b => b = isValidExportName (bytesToList nm.val) ⦄ := by
  unfold is_valid_export_name isValidExportName
  simp only [lift, bind_ok]
  have hlen : (Slice.len nm).val = nm.val.length := Slice.len_val nm
  have hmapLen : (bytesToList nm.val).length = nm.val.length := List.length_map _
  split
  · rename_i h0
    simp only [spec_ok]
    have hz : nm.val.length = 0 := by scalar_tac
    simp [hmapLen, hz]
  · rename_i hnz
    have hmaxVal : (UScalar.cast .Usize MAX_EXPORT_NAME_LEN).val = maxExportNameLen := by
      have h1 : MAX_EXPORT_NAME_LEN.val = 64 := by unfold MAX_EXPORT_NAME_LEN; rfl
      have h2 := usize_max_ge_u32_max
      have h3 : (UScalar.cast .Usize MAX_EXPORT_NAME_LEN).val = MAX_EXPORT_NAME_LEN.val % (Usize.max + 1) := by
        simp [UScalar.cast_val_eq, Usize.max, Usize.numBits]
      rw [h3, h1]
      unfold maxExportNameLen
      exact Nat.mod_eq_of_lt (by omega)
    split
    · rename_i hgt
      simp only [spec_ok]
      have hgtV : (Slice.len nm).val > (UScalar.cast .Usize MAX_EXPORT_NAME_LEN).val := hgt
      have : ¬(nm.val.length ≤ maxExportNameLen) := by omega
      simp [hmapLen, this]
    · rename_i hle
      have hleV : ¬((Slice.len nm).val > (UScalar.cast .Usize MAX_EXPORT_NAME_LEN).val) := hle
      have h1 : 1 ≤ nm.val.length := by scalar_tac
      have h2 : nm.val.length ≤ maxExportNameLen := by omega
      apply WP.spec_mono (is_valid_export_name_loop_spec nm (Slice.len nm) 0#usize true hlen (by simp))
      intro r hr
      simp [hr, hmapLen, h1, h2]

@[step]
theorem binop_opcode_spec (op : magnetite_ir.BinOp) :
    binop_opcode op ⦃ r =>
      match r with
      | .Ok b => ∃ wop, compileBinOp (toIRBinOp op) = some wop ∧ u8ToUInt8 b = encodeBinOp wop
      | .Err _ => compileBinOp (toIRBinOp op) = none ⦄ := by
  cases op <;>
    simp [binop_opcode, toIRBinOp, compileBinOp, encodeBinOp, u8ToUInt8,
          OP_I32_ADD, OP_I32_SUB, OP_I32_AND, OP_I32_OR, OP_I32_XOR, OP_I32_SHL, OP_I32_SHR_U,
          OP_I32_EQ, OP_I32_NE, OP_I32_LT_U, OP_I32_LE_U, OP_I32_GT_U, OP_I32_GE_U,
          opI32Add, opI32Sub, opI32And, opI32Or, opI32Xor, opI32Shl, opI32ShrU,
          opI32Eq, opI32Ne, opI32LtU, opI32LeU, opI32GtU, opI32GeU]

@[step]
theorem check_expr_well_formed_spec (e : magnetite_ir.Expr) (total : Std.U32) :
    check_expr_well_formed e total ⦃ r =>
      (match r with | .Ok () => True | .Err _ => False) ↔
      ExprWellFormed total.val (toIRExpr e) ⦄ := by
  induction e with
  | Const v =>
      unfold check_expr_well_formed
      simp [toIRExpr, ExprWellFormed, exprWellFormedB]
  | LocalGet idx =>
      unfold check_expr_well_formed
      split <;> simp [toIRExpr, ExprWellFormed, exprWellFormedB] <;> scalar_tac
  | LocalLet idx val body ihv ihb =>
      unfold check_expr_well_formed
      split
      · rename_i hlt
        have hltN : idx.val < total.val := by scalar_tac
        apply WP.spec_bind ihv
        intro rv hrv
        cases rv with
        | Ok u =>
            apply WP.spec_mono ihb
            intro rb hrb
            simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true,
                       decide_eq_true hltN, true_and]
            have hv : exprWellFormedB total.val (toIRExpr val) = true := hrv.mp trivial
            simp only [hv, true_and]
            exact hrb
        | Err err =>
            simp only [spec_ok, toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true]
            constructor
            · intro hf; exact False.elim hf
            · intro ⟨⟨_, hv⟩, _⟩; exact hrv.mpr hv
      · rename_i hge
        have hgeN : ¬(idx.val < total.val) := by scalar_tac
        simp [toIRExpr, ExprWellFormed, exprWellFormedB, hgeN]
  | Binary op l r ihl ihr =>
      unfold check_expr_well_formed
      apply WP.spec_bind (binop_opcode_spec op)
      intro rop hrop
      cases rop with
      | Ok b =>
          rcases hrop with ⟨wop, hwop, _⟩
          have hsuppOp : isSupportedBinOp (toIRBinOp op) = true := by
            cases op <;> simp [toIRBinOp, compileBinOp] at hwop <;> rfl
          apply WP.spec_bind ihl
          intro rl hrl
          cases rl with
          | Ok u =>
              apply WP.spec_mono ihr
              intro rr hrr
              have hl : exprWellFormedB total.val (toIRExpr l) = true := hrl.mp trivial
              simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true,
                         hsuppOp, hl, true_and]
              exact hrr
          | Err err =>
              simp only [spec_ok, toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true]
              constructor
              · intro hf; exact False.elim hf
              · intro ⟨⟨_, hl⟩, _⟩; exact hrl.mpr hl
      | Err err =>
          have hunsuppOp : isSupportedBinOp (toIRBinOp op) = false := by
            cases op <;> simp [toIRBinOp, compileBinOp] at hrop
            rfl
          simp [toIRExpr, ExprWellFormed, exprWellFormedB, hunsuppOp]
  | IfElse c t e ihc iht ihe =>
      unfold check_expr_well_formed
      apply WP.spec_bind ihc
      intro rc hrc
      cases rc with
      | Ok u =>
          apply WP.spec_bind iht
          intro rt hrt
          cases rt with
          | Ok u2 =>
              apply WP.spec_mono ihe
              intro re hre
              have hc : exprWellFormedB total.val (toIRExpr c) = true := hrc.mp trivial
              have ht : exprWellFormedB total.val (toIRExpr t) = true := hrt.mp trivial
              simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true,
                         hc, ht, true_and]
              exact hre
          | Err err =>
              simp only [spec_ok, toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true]
              constructor
              · intro hf; exact False.elim hf
              · intro ⟨⟨_, ht⟩, _⟩; exact hrt.mpr ht
      | Err err =>
          simp only [spec_ok, toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true]
          constructor
          · intro hf; exact False.elim hf
          · intro ⟨⟨hc, _⟩, _⟩; exact hrc.mpr hc
  | Unsupported _ =>
      unfold check_expr_well_formed
      simp [toIRExpr, ExprWellFormed, exprWellFormedB]

@[step]
theorem expr_node_count_spec (e : magnetite_ir.Expr) :
    expr_node_count e ⦃ r => r.val = min (nodeCount (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const _ => unfold expr_node_count; simp [toIRExpr, nodeCount, u32_max_eq]
  | LocalGet _ => unfold expr_node_count; simp [toIRExpr, nodeCount, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      unfold expr_node_count
      apply WP.spec_bind ihv; intro rv hrv
      apply WP.spec_bind ihb; intro rb hrb
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      simp only [toIRExpr, nodeCount]
      omega
  | Binary _ l r ihl ihr =>
      unfold expr_node_count
      apply WP.spec_bind ihl; intro rl hrl
      apply WP.spec_bind ihr; intro rr hrr
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      simp only [toIRExpr, nodeCount]
      omega
  | IfElse c t e ihc iht ihe =>
      unfold expr_node_count
      apply WP.spec_bind ihc; intro rc hrc
      apply WP.spec_bind iht; intro rt hrt
      apply WP.spec_bind ihe; intro re hre
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      step as ⟨s3, hs3⟩
      simp only [toIRExpr, nodeCount]
      omega
  | Unsupported _ => unfold expr_node_count; simp [toIRExpr, nodeCount, u32_max_eq]

@[step]
theorem expr_stack_depth_spec (e : magnetite_ir.Expr) :
    expr_stack_depth e ⦃ r => r.val = min (stackDepth (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const _ => unfold expr_stack_depth; simp [toIRExpr, stackDepth, u32_max_eq]
  | LocalGet _ => unfold expr_stack_depth; simp [toIRExpr, stackDepth, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      unfold expr_stack_depth
      apply WP.spec_bind ihv; intro rv hrv
      apply WP.spec_bind ihb; intro rb hrb
      step as ⟨m, hm⟩
      simp only [toIRExpr, stackDepth]
      omega
  | Binary _ l r ihl ihr =>
      unfold expr_stack_depth
      apply WP.spec_bind ihl; intro rl hrl
      apply WP.spec_bind ihr; intro rr hrr
      step as ⟨s1, hs1⟩
      step as ⟨m, hm⟩
      simp only [toIRExpr, stackDepth]
      omega
  | IfElse c t e ihc iht ihe =>
      unfold expr_stack_depth
      apply WP.spec_bind ihc; intro rc hrc
      apply WP.spec_bind iht; intro rt hrt
      apply WP.spec_bind ihe; intro re hre
      step as ⟨m1, hm1⟩
      step as ⟨m2, hm2⟩
      simp only [toIRExpr, stackDepth]
      omega
  | Unsupported _ => unfold expr_stack_depth; simp [toIRExpr, stackDepth, u32_max_eq]

@[step]
theorem expr_control_depth_spec (e : magnetite_ir.Expr) :
    expr_control_depth e ⦃ r => r.val = min (controlDepth (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const _ => unfold expr_control_depth; simp [toIRExpr, controlDepth, u32_max_eq]
  | LocalGet _ => unfold expr_control_depth; simp [toIRExpr, controlDepth, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      unfold expr_control_depth
      apply WP.spec_bind ihv; intro rv hrv
      apply WP.spec_bind ihb; intro rb hrb
      step as ⟨m, hm⟩
      simp only [toIRExpr, controlDepth]
      omega
  | Binary _ l r ihl ihr =>
      unfold expr_control_depth
      apply WP.spec_bind ihl; intro rl hrl
      apply WP.spec_bind ihr; intro rr hrr
      step as ⟨m, hm⟩
      simp only [toIRExpr, controlDepth]
      omega
  | IfElse c t e ihc iht ihe =>
      unfold expr_control_depth
      apply WP.spec_bind ihc; intro rc hrc
      apply WP.spec_bind iht; intro rt hrt
      apply WP.spec_bind ihe; intro re hre
      step as ⟨m1, hm1⟩
      step as ⟨s1, hs1⟩
      step as ⟨m2, hm2⟩
      simp only [toIRExpr, controlDepth]
      omega
  | Unsupported _ => unfold expr_control_depth; simp [toIRExpr, controlDepth, u32_max_eq]

@[step]
theorem validate_function_spec (f : magnetite_ir.Function) :
    validate_function f ⦃ r =>
      (match r with | .Ok () => True | .Err _ => False) ↔
      SupportedFunction (toIRFunction f) ⦄ := by
  unfold validate_function
  step as ⟨bname, hbname⟩
  have hnameEq : bname = isValidExportName (toIRFunction f).«name» := by
    simpa [toIRFunction, alloc.vec.Vec.deref] using hbname
  split
  · rename_i hbn
    have hvalidName : ValidExportName (toIRFunction f).«name» := by
      rw [ValidExportName, ← hnameEq]; exact hbn
    split
    · rename_i hparGt
      simp only [spec_ok, SupportedFunction, toIRFunction, MAX_PARAMS, maxParams] at hparGt ⊢
      constructor
      · intro hf; exact False.elim hf
      · intro ⟨_, hle, _⟩; scalar_tac
    · rename_i hparLe
      have hparOk : f.param_count.val ≤ maxParams := by
        simp [MAX_PARAMS, maxParams] at hparLe ⊢; scalar_tac
      split
      · rename_i hlocGt
        simp only [spec_ok, SupportedFunction, toIRFunction, MAX_EXTRA_LOCALS, maxExtraLocals] at hlocGt ⊢
        constructor
        · intro hf; exact False.elim hf
        · intro ⟨_, _, hle, _⟩; scalar_tac
      · rename_i hlocLe
        have hlocOk : f.local_count.val ≤ maxExtraLocals := by
          simp [MAX_EXTRA_LOCALS, maxExtraLocals] at hlocLe ⊢; scalar_tac
        split
        · rename_i hresNe
          simp only [spec_ok, SupportedFunction, toIRFunction]
          constructor
          · intro hf; exact False.elim hf
          · intro ⟨_, _, _, hres, _⟩; scalar_tac
        · rename_i hresEq
          have hresOk : f.result_count.val = 1 := by scalar_tac
          have hsumBound : f.param_count.val + f.local_count.val ≤ U32.max := by
            unfold maxParams at hparOk
            unfold maxExtraLocals at hlocOk
            scalar_tac
          step as ⟨total, htotal⟩
          have htotalVal : total.val = f.param_count.val + f.local_count.val := by
            scalar_tac
          step as ⟨rwf, hrwf⟩
          cases rwf with
          | Err err =>
              simp only [spec_ok, SupportedFunction, toIRFunction]
              constructor
              · intro hf; exact False.elim hf
              · intro ⟨_, _, _, _, hwf, _⟩
                rw [← htotalVal] at hwf
                exact hrwf.mpr hwf
          | Ok u =>
              have hwfOk : ExprWellFormed (f.param_count.val + f.local_count.val) (toIRExpr f.body) := by
                rw [← htotalVal]; exact hrwf.mp trivial
              step as ⟨nc, hnc⟩
              split
              · rename_i hncGt
                simp only [spec_ok, SupportedFunction, toIRFunction, MAX_EXPR_NODES, maxExprNodes] at hncGt ⊢
                constructor
                · intro hf; exact False.elim hf
                · intro ⟨_, _, _, _, _, hnod, _⟩
                  rw [u32_max_eq] at hnc; scalar_tac
              · rename_i hncLe
                have hnodOk : nodeCount (toIRExpr f.body) ≤ maxExprNodes := by
                  simp [MAX_EXPR_NODES, maxExprNodes, u32_max_eq] at hncLe hnc ⊢; scalar_tac
                step as ⟨sd, hsd⟩
                split
                · rename_i hsdGt
                  simp only [spec_ok, SupportedFunction, toIRFunction, MAX_STACK_DEPTH, maxStackDepth] at hsdGt ⊢
                  constructor
                  · intro hf; exact False.elim hf
                  · intro ⟨_, _, _, _, _, _, hstk, _⟩
                    rw [u32_max_eq] at hsd; scalar_tac
                · rename_i hsdLe
                  have hstkOk : stackDepth (toIRExpr f.body) ≤ maxStackDepth := by
                    simp [MAX_STACK_DEPTH, maxStackDepth, u32_max_eq] at hsdLe hsd ⊢; scalar_tac
                  step as ⟨cd, hcd⟩
                  split
                  · rename_i hcdGt
                    simp only [spec_ok, SupportedFunction, toIRFunction, MAX_CONTROL_DEPTH, maxControlDepth] at hcdGt ⊢
                    constructor
                    · intro hf; exact False.elim hf
                    · intro ⟨_, _, _, _, _, _, _, hctl⟩
                      rw [u32_max_eq] at hcd; scalar_tac
                  · rename_i hcdLe
                    have hctlOk : controlDepth (toIRExpr f.body) ≤ maxControlDepth := by
                      simp [MAX_CONTROL_DEPTH, maxControlDepth, u32_max_eq] at hcdLe hcd ⊢; scalar_tac
                    simp only [spec_ok]
                    constructor
                    · intro _
                      exact ⟨hvalidName, hparOk, hlocOk, hresOk, hwfOk, hnodOk, hstkOk, hctlOk⟩
                    · intro _; trivial
  · rename_i hbn
    simp only [spec_ok, SupportedFunction, ValidExportName]
    constructor
    · intro hf; exact False.elim hf
    · intro ⟨hn, _⟩
      rw [← hnameEq] at hn
      exact hbn hn

@[step]
theorem validate_module_spec (m : magnetite_ir.Module) :
    validate_module m ⦃ r =>
      (match r with | .Ok () => True | .Err _ => False) ↔
      SupportedModule (toIRModule m) ⦄ := by
  unfold validate_module
  split
  · rename_i hverNe
    simp only [spec_ok, SupportedModule, toIRModule, magnetite_ir.MINI_IR_VERSION, miniIRVersion] at hverNe ⊢
    constructor
    · intro hf; exact False.elim hf
    · intro ⟨hver, _⟩; scalar_tac
  · rename_i hverEq
    have hverOk : m.version.val = miniIRVersion := by
      simp [magnetite_ir.MINI_IR_VERSION, miniIRVersion] at hverEq ⊢; scalar_tac
    split
    · rename_i hfeatNe
      simp only [spec_ok, SupportedModule, toIRModule]
      constructor
      · intro hf; exact False.elim hf
      · intro ⟨_, hfeat, _⟩; scalar_tac
    · rename_i hfeatEq
      have hfeatOk : m.feature_flags.val = 0 := by scalar_tac
      dsimp only
      split
      · rename_i hlenNe
        simp only [spec_ok, SupportedModule, toIRModule]
        constructor
        · intro hf; exact False.elim hf
        · intro ⟨_, _, f, hfs, _⟩
          have hlen1 : m.functions.val.length = 1 := by
            have := congrArg List.length hfs
            simp at this; exact this
          have hvecLen : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
          scalar_tac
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
                apply WP.spec_mono (validate_function_spec f)
                intro r hr
                simp only [SupportedModule, toIRModule, hverOk, hfeatOk, hflist, List.map_cons,
                           List.map_nil, true_and]
                constructor
                · intro hok
                  exact ⟨toIRFunction f, rfl, hr.mp hok⟩
                · intro ⟨f', hfeq, hsf⟩
                  injection hfeq with hfeq'
                  subst hfeq'
                  exact hr.mpr hsf

/-! ### Byte Emission Specifications -/

private theorem append_slice_loop_spec
    (dst : alloc.vec.Vec Std.U8) (src : Slice Std.U8) (i len : Std.Usize)
    (hlen : len.val = src.val.length)
    (hi : i.val ≤ src.val.length)
    (hcap : dst.val.length + (src.val.length - i.val) ≤ Usize.max) :
    append_slice_loop dst src i len ⦃ dst' =>
      dst'.val = dst.val ++ src.val.drop i.val ⦄ := by
  unfold append_slice_loop
  apply loop.spec_decr_nat
    (measure := fun (_, idx) => src.val.length - idx.val)
    (inv := fun (cur, idx) =>
      idx.val ≤ src.val.length ∧
      cur.val ++ src.val.drop idx.val = dst.val ++ src.val.drop i.val ∧
      cur.val.length + (src.val.length - idx.val) ≤ Usize.max)
  · rintro ⟨cur, idx⟩ ⟨hidx, hinv, hcurCap⟩
    dsimp only
    unfold append_slice_loop.body
    split
    · rename_i hlt
      have hltVal : idx.val < len.val := hlt
      have hidx_lt : idx.val < src.val.length := by omega
      step as ⟨b, hb⟩
      have hb_eq : b = src.val[idx.val] := by simp [hb]
      have hpushBound : cur.val.length < Usize.max := by omega
      step as ⟨cur1, hcur1⟩
      step as ⟨idx1, hidx1⟩
      have hdrop : src.val.drop idx.val = src.val[idx.val] :: src.val.drop (idx.val + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [← hinv, hcur1, hb_eq, hdrop, hidx1]
        simp [List.append_assoc]
      · rw [hcur1, hidx1]
        simp; omega
    · rename_i hge
      have hgeVal : ¬(idx.val < len.val) := hge
      have heq : idx.val = src.val.length := by omega
      simp only [spec_ok]
      rw [← hinv, heq, List.drop_length, List.append_nil]
  · exact ⟨hi, rfl, hcap⟩

@[step]
theorem append_slice_spec (dst : alloc.vec.Vec Std.U8) (src : Slice Std.U8)
    (hcap : dst.val.length + src.val.length ≤ Usize.max) :
    append_slice dst src ⦃ dst' => dst'.val = dst.val ++ src.val ⦄ := by
  unfold append_slice
  have hlen : (Slice.len src).val = src.val.length := Slice.len_val src
  apply WP.spec_mono (append_slice_loop_spec dst src 0#usize (Slice.len src) hlen (by simp) (by simpa using hcap))
  intro dst' h
  simpa using h

@[step]
theorem encode_u32_leb_spec (val : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hcap : out.val.length + 5 ≤ Usize.max) :
    encode_u32_leb val out ⦃ out' =>
      bytesToList out'.val = bytesToList out.val ++ encodeU32 (u32ToUInt32 val) ⦄ := by
  unfold encode_u32_leb
  simp only [lift, bind_ok]
  split
  · rename_i h0
    have h0' : u32ToUInt32 val < 0x80 := by change val.val < 128; scalar_tac
    have hcap1 : out.val.length < Usize.max := by omega
    step as ⟨out1, hout1⟩
    simp only [encodeU32, h0', ↓reduceIte, hout1, bytesToList, List.map_append,
               List.map_cons, List.map_nil, u32_cast_u8_toUInt8]
  · rename_i h0
    have h0' : ¬(u32ToUInt32 val < 0x80) := by change ¬(val.val < 128); scalar_tac
    have hcap1 : out.val.length < Usize.max := by omega
    step as ⟨out1, hout1⟩
    have hb0Eq : u8ToUInt8 (UScalar.cast .U8 (val &&& 127#u32) ||| 128#u8) =
        ((u32ToUInt32 val &&& 0x7F).toUInt8 ||| 0x80) := by
      rw [u8_or_toUInt8, u32_cast_u8_toUInt8, u32_and_toUInt32]; rfl
    apply WP.spec_bind (u32_shr7_spec val)
    intro v1 hv1
    split
    · rename_i h1
      have h1' : u32ToUInt32 val >>> 7 < 0x80 := by
        rw [← hv1]; change v1.val < 128; scalar_tac
      have hcap2 : out1.val.length < Usize.max := by rw [hout1]; simp; omega
      step as ⟨out2, hout2⟩
      simp only [encodeU32, h0', h1', ↓reduceIte, hout2, hout1, bytesToList, List.map_append,
                 List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
                 hb0Eq, u32_cast_u8_toUInt8, hv1]
    · rename_i h1
      have h1' : ¬(u32ToUInt32 val >>> 7 < 0x80) := by
        rw [← hv1]; change ¬(v1.val < 128); scalar_tac
      have hcap2 : out1.val.length < Usize.max := by rw [hout1]; simp; omega
      step as ⟨out2, hout2⟩
      have hb1Eq : u8ToUInt8 (UScalar.cast .U8 (v1 &&& 127#u32) ||| 128#u8) =
          (((u32ToUInt32 val >>> 7) &&& 0x7F).toUInt8 ||| 0x80) := by
        rw [u8_or_toUInt8, u32_cast_u8_toUInt8, u32_and_toUInt32, hv1]; rfl
      apply WP.spec_bind (u32_shr7_spec v1)
      intro v2 hv2
      have hv2' : u32ToUInt32 v2 = u32ToUInt32 val >>> 7 >>> 7 := by rw [hv2, hv1]
      split
      · rename_i h2
        have h2' : u32ToUInt32 val >>> 7 >>> 7 < 0x80 := by
          rw [← hv2']; change v2.val < 128; scalar_tac
        have hcap3 : out2.val.length < Usize.max := by rw [hout2, hout1]; simp; omega
        step as ⟨out3, hout3⟩
        simp only [encodeU32, h0', h1', h2', ↓reduceIte, hout3, hout2, hout1, bytesToList,
                   List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                   List.cons_append, List.nil_append, hb0Eq, hb1Eq, u32_cast_u8_toUInt8, hv2']
      · rename_i h2
        have h2' : ¬(u32ToUInt32 val >>> 7 >>> 7 < 0x80) := by
          rw [← hv2']; change ¬(v2.val < 128); scalar_tac
        have hcap3 : out2.val.length < Usize.max := by rw [hout2, hout1]; simp; omega
        step as ⟨out3, hout3⟩
        have hb2Eq : u8ToUInt8 (UScalar.cast .U8 (v2 &&& 127#u32) ||| 128#u8) =
            (((u32ToUInt32 val >>> 7 >>> 7) &&& 0x7F).toUInt8 ||| 0x80) := by
          rw [u8_or_toUInt8, u32_cast_u8_toUInt8, u32_and_toUInt32, hv2']; rfl
        apply WP.spec_bind (u32_shr7_spec v2)
        intro v3 hv3
        have hv3' : u32ToUInt32 v3 = u32ToUInt32 val >>> 7 >>> 7 >>> 7 := by rw [hv3, hv2']
        split
        · rename_i h3
          have h3' : u32ToUInt32 val >>> 7 >>> 7 >>> 7 < 0x80 := by
            rw [← hv3']; change v3.val < 128; scalar_tac
          have hcap4 : out3.val.length < Usize.max := by rw [hout3, hout2, hout1]; simp; omega
          step as ⟨out4, hout4⟩
          simp only [encodeU32, h0', h1', h2', h3', ↓reduceIte, hout4, hout3, hout2, hout1,
                     bytesToList, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                     List.cons_append, List.nil_append, hb0Eq, hb1Eq, hb2Eq, u32_cast_u8_toUInt8, hv3']
        · rename_i h3
          have h3' : ¬(u32ToUInt32 val >>> 7 >>> 7 >>> 7 < 0x80) := by
            rw [← hv3']; change ¬(v3.val < 128); scalar_tac
          have hcap4 : out3.val.length < Usize.max := by rw [hout3, hout2, hout1]; simp; omega
          step as ⟨out4, hout4⟩
          have hb3Eq : u8ToUInt8 (UScalar.cast .U8 (v3 &&& 127#u32) ||| 128#u8) =
              (((u32ToUInt32 val >>> 7 >>> 7 >>> 7) &&& 0x7F).toUInt8 ||| 0x80) := by
            rw [u8_or_toUInt8, u32_cast_u8_toUInt8, u32_and_toUInt32, hv3']; rfl
          apply WP.spec_bind (u32_shr7_spec v3)
          intro v4 hv4
          have hv4' : u32ToUInt32 v4 = u32ToUInt32 val >>> 7 >>> 7 >>> 7 >>> 7 := by rw [hv4, hv3']
          have hcap5 : out4.val.length < Usize.max := by rw [hout4, hout3, hout2, hout1]; simp; omega
          step as ⟨out5, hout5⟩
          simp only [encodeU32, h0', h1', h2', h3', ↓reduceIte, hout5, hout4, hout3, hout2, hout1,
                     bytesToList, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                     List.cons_append, List.nil_append, hb0Eq, hb1Eq, hb2Eq, hb3Eq, u32_cast_u8_toUInt8, hv4']

@[step]
theorem asr7_u32_spec (x : Std.U32) :
    asr7_u32 x ⦃ r => u32ToUInt32 r = asr7 (u32ToUInt32 x) ⦄ := by
  unfold asr7_u32 asr7
  simp only [lift, bind_ok]
  have hmEq : u32ToUInt32 (x &&& 2147483648#u32) = (u32ToUInt32 x &&& 0x80000000) := by
    rw [u32_and_toUInt32]; rfl
  have hcond : ((x &&& 2147483648#u32) != 0#u32) = ((u32ToUInt32 x &&& 0x80000000) != 0) := by
    rw [← hmEq]
    by_cases h : (x &&& 2147483648#u32) = 0#u32
    · rw [h]; decide
    · have hne : u32ToUInt32 (x &&& 2147483648#u32) ≠ 0 := by
        intro hz; apply h; apply u32_eq_of_bv
        exact congrArg UInt32.toBitVec hz
      simp [bne, beq_false_of_ne h, beq_false_of_ne hne]
  split
  · rename_i hnz
    have hnz' : ((u32ToUInt32 x &&& 0x80000000) != 0) = true := by rw [← hcond]; exact hnz
    simp only [hnz', ↓reduceIte]
    apply WP.spec_bind (u32_shr7_spec x)
    intro s hs
    simp only [spec_ok]
    rw [u32_or_toUInt32, hs]; rfl
  · rename_i hz
    have hz' : ((u32ToUInt32 x &&& 0x80000000) != 0) = false := by
      rw [← hcond]; cases hb : ((x &&& 2147483648#u32) != 0#u32) <;> simp_all
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    exact u32_shr7_spec x

@[step]
theorem sleb_done_spec (b : Std.U8) (next : Std.U32) :
    sleb_done b next ⦃ r => r = slebDone (u8ToUInt8 b) (u32ToUInt32 next) ⦄ := by
  unfold sleb_done slebDone
  simp only [lift, bind_ok]
  have hnext0 : (next = 0#u32) ↔ (u32ToUInt32 next == 0) = true := by
    constructor
    · intro h; subst h; decide
    · intro h; have heq : u32ToUInt32 next = 0 := beq_iff_eq.mp h
      apply u32_eq_of_bv; exact congrArg UInt32.toBitVec heq
  have hnextF : (next = 4294967295#u32) ↔ (u32ToUInt32 next == 0xFFFFFFFF) = true := by
    constructor
    · intro h; subst h; decide
    · intro h; have heq : u32ToUInt32 next = 0xFFFFFFFF := beq_iff_eq.mp h
      apply u32_eq_of_bv; exact congrArg UInt32.toBitVec heq
  have hbit0 : ((b &&& 64#u8) = 0#u8) ↔ ((u8ToUInt8 b &&& 0x40) == 0) = true := by
    have hbv : u8ToUInt8 (b &&& 64#u8) = (u8ToUInt8 b &&& 0x40) := by
      rw [u8_and_toUInt8]; rfl
    constructor
    · intro h; rw [← hbv, h]; decide
    · intro h; have heq : u8ToUInt8 (b &&& 64#u8) = 0 := by rw [hbv]; exact beq_iff_eq.mp h
      apply u8_eq_of_bv; exact congrArg UInt8.toBitVec heq
  split
  · rename_i h0
    split
    · rename_i hm0
      simp only [spec_ok, hnext0.mp h0, hbit0.mp hm0, Bool.and_self, Bool.true_or]
    · rename_i hmnz
      split
      · rename_i hF
        exfalso; rw [h0] at hF; cases hF
      · rename_i hneF
        have hFfalse : (u32ToUInt32 next == 0xFFFFFFFF) = false := by
          cases hc : (u32ToUInt32 next == 0xFFFFFFFF)
          · rfl
          · exact False.elim (hneF (hnextF.mpr hc))
        have hb0false : ((u8ToUInt8 b &&& 0x40) == 0) = false := by
          cases hc : ((u8ToUInt8 b &&& 0x40) == 0)
          · rfl
          · exact False.elim (hmnz (hbit0.mpr hc))
        simp [hFfalse, hb0false]
  · rename_i hne0
    have h0false : (u32ToUInt32 next == 0) = false := by
      cases hc : (u32ToUInt32 next == 0)
      · rfl
      · exact False.elim (hne0 (hnext0.mpr hc))
    split
    · rename_i hF
      simp only [spec_ok, h0false, Bool.false_and, Bool.false_or, hnextF.mp hF, Bool.true_and]
      have hmEq : u8ToUInt8 (b &&& 64#u8) = (u8ToUInt8 b &&& 0x40) := by rw [u8_and_toUInt8]; rfl
      rw [← hmEq]
      by_cases hz : (b &&& 64#u8) = 0#u8
      · rw [hz]; decide
      · have hne : u8ToUInt8 (b &&& 64#u8) ≠ 0 := by
          intro h; apply hz; apply u8_eq_of_bv; exact congrArg UInt8.toBitVec h
        simp [bne, beq_false_of_ne hz, beq_false_of_ne hne]
    · rename_i hneF
      have hFfalse : (u32ToUInt32 next == 0xFFFFFFFF) = false := by
        cases hc : (u32ToUInt32 next == 0xFFFFFFFF)
        · rfl
        · exact False.elim (hneF (hnextF.mpr hc))
      simp [h0false, hFfalse]

@[step]
theorem encode_i32_sleb_spec (bits : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hcap : out.val.length + 5 ≤ Usize.max) :
    encode_i32_sleb bits out ⦃ out' =>
      bytesToList out'.val = bytesToList out.val ++ encodeS32 (u32ToUInt32 bits) ⦄ := by
  unfold encode_i32_sleb
  simp only [lift, bind_ok]
  have hb0Eq : u8ToUInt8 (UScalar.cast .U8 (bits &&& 127#u32)) = (u32ToUInt32 bits &&& 0x7F).toUInt8 := by
    rw [u32_cast_u8_toUInt8, u32_and_toUInt32]; rfl
  step as ⟨v1, hv1⟩
  step as ⟨d0, hd0⟩
  rw [hb0Eq, hv1] at hd0
  split
  · rename_i ht0
    have ht0' : slebDone (u32ToUInt32 bits &&& 0x7F).toUInt8 (asr7 (u32ToUInt32 bits)) = true := by
      rw [← hd0]; exact ht0
    have hcap1 : out.val.length < Usize.max := by omega
    step as ⟨out1, hout1⟩
    simp only [encodeS32, ht0', ↓reduceIte, hout1, bytesToList, List.map_append,
               List.map_cons, List.map_nil, hb0Eq]
  · rename_i hf0
    have hf0' : ¬(slebDone (u32ToUInt32 bits &&& 0x7F).toUInt8 (asr7 (u32ToUInt32 bits)) = true) := by
      rw [← hd0]; exact hf0
    have hcap1 : out.val.length < Usize.max := by omega
    step as ⟨out1, hout1⟩
    have hc0Eq : u8ToUInt8 (UScalar.cast .U8 (bits &&& 127#u32) ||| 128#u8) =
        ((u32ToUInt32 bits &&& 0x7F).toUInt8 ||| 0x80) := by
      rw [u8_or_toUInt8, hb0Eq]; rfl
    have hb1Eq : u8ToUInt8 (UScalar.cast .U8 (v1 &&& 127#u32)) =
        ((asr7 (u32ToUInt32 bits)) &&& 0x7F).toUInt8 := by
      rw [u32_cast_u8_toUInt8, u32_and_toUInt32, hv1]; rfl
    step as ⟨v2, hv2⟩
    rw [hv1] at hv2
    step as ⟨d1, hd1⟩
    rw [hb1Eq, hv2] at hd1
    split
    · rename_i ht1
      have ht1' : slebDone ((asr7 (u32ToUInt32 bits)) &&& 0x7F).toUInt8
          (asr7 (asr7 (u32ToUInt32 bits))) = true := by rw [← hd1]; exact ht1
      have hcap2 : out1.val.length < Usize.max := by rw [hout1]; simp; omega
      step as ⟨out2, hout2⟩
      simp only [encodeS32, hf0', ht1', Bool.false_eq_true, ↓reduceIte, hout2, hout1, bytesToList,
                 List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                 List.singleton_append, hc0Eq, hb1Eq]
    · rename_i hf1
      have hf1' : ¬(slebDone ((asr7 (u32ToUInt32 bits)) &&& 0x7F).toUInt8
          (asr7 (asr7 (u32ToUInt32 bits))) = true) := by rw [← hd1]; exact hf1
      have hcap2 : out1.val.length < Usize.max := by rw [hout1]; simp; omega
      step as ⟨out2, hout2⟩
      have hc1Eq : u8ToUInt8 (UScalar.cast .U8 (v1 &&& 127#u32) ||| 128#u8) =
          (((asr7 (u32ToUInt32 bits)) &&& 0x7F).toUInt8 ||| 0x80) := by
        rw [u8_or_toUInt8, hb1Eq]; rfl
      have hb2Eq : u8ToUInt8 (UScalar.cast .U8 (v2 &&& 127#u32)) =
          ((asr7 (asr7 (u32ToUInt32 bits))) &&& 0x7F).toUInt8 := by
        rw [u32_cast_u8_toUInt8, u32_and_toUInt32, hv2]; rfl
      step as ⟨v3, hv3⟩
      rw [hv2] at hv3
      step as ⟨d2, hd2⟩
      rw [hb2Eq, hv3] at hd2
      split
      · rename_i ht2
        have ht2' : slebDone ((asr7 (asr7 (u32ToUInt32 bits))) &&& 0x7F).toUInt8
            (asr7 (asr7 (asr7 (u32ToUInt32 bits)))) = true := by rw [← hd2]; exact ht2
        have hcap3 : out2.val.length < Usize.max := by rw [hout2, hout1]; simp; omega
        step as ⟨out3, hout3⟩
        simp only [encodeS32, hf0', hf1', ht2', Bool.false_eq_true, ↓reduceIte, hout3, hout2, hout1,
                   bytesToList, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                   List.cons_append, List.nil_append, hc0Eq, hc1Eq, hb2Eq]
      · rename_i hf2
        have hf2' : ¬(slebDone ((asr7 (asr7 (u32ToUInt32 bits))) &&& 0x7F).toUInt8
            (asr7 (asr7 (asr7 (u32ToUInt32 bits)))) = true) := by rw [← hd2]; exact hf2
        have hcap3 : out2.val.length < Usize.max := by rw [hout2, hout1]; simp; omega
        step as ⟨out3, hout3⟩
        have hc2Eq : u8ToUInt8 (UScalar.cast .U8 (v2 &&& 127#u32) ||| 128#u8) =
            (((asr7 (asr7 (u32ToUInt32 bits))) &&& 0x7F).toUInt8 ||| 0x80) := by
          rw [u8_or_toUInt8, hb2Eq]; rfl
        have hb3Eq : u8ToUInt8 (UScalar.cast .U8 (v3 &&& 127#u32)) =
            ((asr7 (asr7 (asr7 (u32ToUInt32 bits)))) &&& 0x7F).toUInt8 := by
          rw [u32_cast_u8_toUInt8, u32_and_toUInt32, hv3]; rfl
        step as ⟨v4, hv4⟩
        rw [hv3] at hv4
        step as ⟨d3, hd3⟩
        rw [hb3Eq, hv4] at hd3
        split
        · rename_i ht3
          have ht3' : slebDone ((asr7 (asr7 (asr7 (u32ToUInt32 bits)))) &&& 0x7F).toUInt8
              (asr7 (asr7 (asr7 (asr7 (u32ToUInt32 bits))))) = true := by rw [← hd3]; exact ht3
          have hcap4 : out3.val.length < Usize.max := by rw [hout3, hout2, hout1]; simp; omega
          step as ⟨out4, hout4⟩
          simp only [encodeS32, hf0', hf1', hf2', ht3', Bool.false_eq_true, ↓reduceIte, hout4, hout3,
                     hout2, hout1, bytesToList, List.map_append, List.map_cons, List.map_nil,
                     List.append_assoc, List.cons_append, List.nil_append, hc0Eq, hc1Eq, hc2Eq, hb3Eq]
        · rename_i hf3
          have hf3' : ¬(slebDone ((asr7 (asr7 (asr7 (u32ToUInt32 bits)))) &&& 0x7F).toUInt8
              (asr7 (asr7 (asr7 (asr7 (u32ToUInt32 bits))))) = true) := by rw [← hd3]; exact hf3
          have hcap4 : out3.val.length < Usize.max := by rw [hout3, hout2, hout1]; simp; omega
          step as ⟨out4, hout4⟩
          have hc3Eq : u8ToUInt8 (UScalar.cast .U8 (v3 &&& 127#u32) ||| 128#u8) =
              (((asr7 (asr7 (asr7 (u32ToUInt32 bits)))) &&& 0x7F).toUInt8 ||| 0x80) := by
            rw [u8_or_toUInt8, hb3Eq]; rfl
          have hb4Eq : u8ToUInt8 (UScalar.cast .U8 (v4 &&& 127#u32)) =
              ((asr7 (asr7 (asr7 (asr7 (u32ToUInt32 bits))))) &&& 0x7F).toUInt8 := by
            rw [u32_cast_u8_toUInt8, u32_and_toUInt32, hv4]; rfl
          have hcap5 : out4.val.length < Usize.max := by rw [hout4, hout3, hout2, hout1]; simp; omega
          step as ⟨out5, hout5⟩
          simp only [encodeS32, hf0', hf1', hf2', hf3', Bool.false_eq_true, ↓reduceIte, hout5, hout4,
                     hout3, hout2, hout1, bytesToList, List.map_append, List.map_cons, List.map_nil,
                     List.append_assoc, List.cons_append, List.nil_append, hc0Eq, hc1Eq, hc2Eq, hc3Eq, hb4Eq]

/-- Extracted Rust `emit_expr` refines `emitExprBytes` bit-for-bit without panicking. -/
theorem emit_expr_spec
    (e : magnetite_ir.Expr) (out : alloc.vec.Vec Std.U8) (total : Nat)
    (hwf : ExprWellFormed total (toIRExpr e))
    (hcap : out.val.length + 6 * nodeCount (toIRExpr e) ≤ Usize.max) :
    emit_expr e out ⦃ r out' =>
      r = .Ok () ∧
      ∃ bs, emitExprBytes (toIRExpr e) = some bs ∧
        bytesToList out'.val = bytesToList out.val ++ bs ∧
        out'.val.length ≤ out.val.length + 6 * nodeCount (toIRExpr e) ⦄ := by
  induction e generalizing out with
  | Const v =>
      unfold emit_expr
      have hcap1 : out.val.length < Usize.max := by simp [toIRExpr, nodeCount] at hcap; omega
      step as ⟨out1, hout1⟩
      have hcap2 : out1.val.length + 5 ≤ Usize.max := by
        simp [toIRExpr, nodeCount] at hcap; rw [hout1]; simp; omega
      step as ⟨out2, hout2⟩
      refine ⟨opI32Const :: encodeS32 (u32ToUInt32 v), rfl, ?_, ?_⟩
      · rw [hout2, hout1, bytesToList_append, List.append_assoc]
        simp only [bytesToList, List.map_cons, List.map_nil, List.singleton_append, const_op_i32_const]
      · have hlen := congrArg List.length hout2
        have hb := encodeS32_length_bounds (u32ToUInt32 v)
        simp only [bytesToList, List.length_map, List.length_append, hout1, List.length_cons,
                   List.length_nil] at hlen
        simp only [toIRExpr, nodeCount]
        omega
  | LocalGet idx =>
      unfold emit_expr
      have hcap1 : out.val.length < Usize.max := by simp [toIRExpr, nodeCount] at hcap; omega
      step as ⟨out1, hout1⟩
      have hcap2 : out1.val.length + 5 ≤ Usize.max := by
        simp [toIRExpr, nodeCount] at hcap; rw [hout1]; simp; omega
      step as ⟨out2, hout2⟩
      have hidxEq : u32ToUInt32 idx = UInt32.ofNat idx.val := by
        apply u32ToUInt32_eq_of_val
        have hlt : idx.val < 4294967296 := by scalar_tac
        change idx.val = idx.val % 4294967296
        exact (Nat.mod_eq_of_lt hlt).symm
      refine ⟨opLocalGet :: encodeU32 (UInt32.ofNat idx.val), rfl, ?_, ?_⟩
      · rw [hout2, hout1, bytesToList_append, List.append_assoc, hidxEq]
        simp only [bytesToList, List.map_cons, List.map_nil, List.singleton_append, const_op_local_get]
      · have hlen := congrArg List.length hout2
        have hb := encodeU32_length_bounds (u32ToUInt32 idx)
        simp only [bytesToList, List.length_map, List.length_append, hout1, List.length_cons,
                   List.length_nil] at hlen
        simp only [toIRExpr, nodeCount]
        omega
  | LocalLet idx val body ihv ihb =>
      unfold emit_expr
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨_, hval⟩, hbody⟩
      have hnc : nodeCount (toIRExpr (.LocalLet idx val body)) =
          1 + nodeCount (toIRExpr val) + nodeCount (toIRExpr body) := rfl
      have hcapV : out.val.length + 6 * nodeCount (toIRExpr val) ≤ Usize.max := by omega
      apply WP.spec_bind (ihv out hval hcapV)
      rintro ⟨rv, out1⟩ ⟨rfl, vb, hvb, hout1Bytes, hout1Len⟩
      have hcapPush : out1.val.length < Usize.max := by omega
      step as ⟨out2, hout2⟩
      have hcapIdx : out2.val.length + 5 ≤ Usize.max := by rw [hout2]; simp; omega
      step as ⟨out3, hout3⟩
      have hout3Len : out3.val.length ≤ out.val.length + 6 * nodeCount (toIRExpr val) + 6 := by
        have hlen := congrArg List.length hout3
        have hb := encodeU32_length_bounds (u32ToUInt32 idx)
        simp only [bytesToList, List.length_map, List.length_append, hout2, List.length_cons,
                   List.length_nil] at hlen
        omega
      have hcapB : out3.val.length + 6 * nodeCount (toIRExpr body) ≤ Usize.max := by omega
      apply WP.spec_mono (ihb out3 hbody hcapB)
      rintro ⟨rb, out4⟩ ⟨rfl, bb, hbb, hout4Bytes, hout4Len⟩
      have hidxEq : u32ToUInt32 idx = UInt32.ofNat idx.val := by
        apply u32ToUInt32_eq_of_val
        have hlt : idx.val < 4294967296 := by scalar_tac
        change idx.val = idx.val % 4294967296
        exact (Nat.mod_eq_of_lt hlt).symm
      refine ⟨rfl, vb ++ (opLocalSet :: encodeU32 (UInt32.ofNat idx.val)) ++ bb, ?_, ?_, ?_⟩
      · simp [toIRExpr, emitExprBytes, hvb, hbb]
      · rw [hout4Bytes, hout3, hout2, bytesToList_append, hout1Bytes, hidxEq]
        simp only [bytesToList, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
                   const_op_local_set]
      · omega
  | Binary op l r ihl ihr =>
      unfold emit_expr
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hop, hl⟩, hr⟩
      have hnc : nodeCount (toIRExpr (.Binary op l r)) =
          1 + nodeCount (toIRExpr l) + nodeCount (toIRExpr r) := rfl
      have hcapL : out.val.length + 6 * nodeCount (toIRExpr l) ≤ Usize.max := by omega
      apply WP.spec_bind (ihl out hl hcapL)
      rintro ⟨rl, out1⟩ ⟨rfl, lb, hlb, hout1Bytes, hout1Len⟩
      have hcapR : out1.val.length + 6 * nodeCount (toIRExpr r) ≤ Usize.max := by omega
      apply WP.spec_bind (ihr out1 hr hcapR)
      rintro ⟨rr, out2⟩ ⟨rfl, rb, hrb, hout2Bytes, hout2Len⟩
      step as ⟨rop, hrop⟩
      cases rop with
      | Err err =>
          exfalso
          cases op <;> simp [toIRBinOp, isSupportedBinOp, compileBinOp] at hop hrop
      | Ok opcode =>
          rcases hrop with ⟨wop, hwop, hopByte⟩
          have hcapPush : out2.val.length < Usize.max := by omega
          step as ⟨out3, hout3⟩
          refine ⟨lb ++ rb ++ [encodeBinOp wop], ?_, ?_, ?_⟩
          · simp [toIRExpr, emitExprBytes, hlb, hrb, hwop]
          · rw [hout3, bytesToList_append, hout2Bytes, hout1Bytes]
            simp only [bytesToList, List.map_cons, List.map_nil, List.append_assoc, hopByte]
          · rw [hout3]; simp; omega
  | IfElse c t e ihc iht ihe =>
      unfold emit_expr
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht⟩, he⟩
      have hnc : nodeCount (toIRExpr (.IfElse c t e)) =
          1 + nodeCount (toIRExpr c) + nodeCount (toIRExpr t) + nodeCount (toIRExpr e) := rfl
      have hcapC : out.val.length + 6 * nodeCount (toIRExpr c) ≤ Usize.max := by omega
      apply WP.spec_bind (ihc out hc hcapC)
      rintro ⟨rc, out1⟩ ⟨rfl, cb, hcb, hout1Bytes, hout1Len⟩
      have hcapIf1 : out1.val.length < Usize.max := by omega
      step as ⟨out2, hout2⟩
      have hcapIf2 : out2.val.length < Usize.max := by rw [hout2]; simp; omega
      step as ⟨out3, hout3⟩
      have hout3Len : out3.val.length ≤ out.val.length + 6 * nodeCount (toIRExpr c) + 2 := by
        rw [hout3, hout2]; simp; omega
      have hcapT : out3.val.length + 6 * nodeCount (toIRExpr t) ≤ Usize.max := by omega
      apply WP.spec_bind (iht out3 ht hcapT)
      rintro ⟨rt, out4⟩ ⟨rfl, tb, htb, hout4Bytes, hout4Len⟩
      have hcapElse : out4.val.length < Usize.max := by omega
      step as ⟨out5, hout5⟩
      have hout5Len : out5.val.length ≤ out.val.length + 6 * nodeCount (toIRExpr c) + 6 * nodeCount (toIRExpr t) + 3 := by
        rw [hout5]; simp; omega
      have hcapE : out5.val.length + 6 * nodeCount (toIRExpr e) ≤ Usize.max := by omega
      apply WP.spec_bind (ihe out5 he hcapE)
      rintro ⟨re, out6⟩ ⟨rfl, eb, heb, hout6Bytes, hout6Len⟩
      have hcapEnd : out6.val.length < Usize.max := by omega
      step as ⟨out7, hout7⟩
      refine ⟨cb ++ [opIf, tagValI32] ++ tb ++ [opElse] ++ eb ++ [opEnd], ?_, ?_, ?_⟩
      · simp [toIRExpr, emitExprBytes, hcb, htb, heb]
      · rw [hout7, bytesToList_append, hout6Bytes, hout5, bytesToList_append, hout4Bytes,
            hout3, bytesToList_append, hout2, bytesToList_append, hout1Bytes]
        simp only [bytesToList, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
                   const_op_if, const_val_i32_tag, const_op_else, const_op_end]
      · rw [hout7]; simp; omega
  | Unsupported _ =>
      simp [toIRExpr, ExprWellFormed, exprWellFormedB] at hwf

@[step]
theorem emit_section_spec (sid : Std.U8) (payload : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (hlen : payload.val.length < 4294967296)
    (hcap : out.val.length + 6 + payload.val.length ≤ Usize.max) :
    emit_section sid payload out ⦃ out' =>
      bytesToList out'.val =
        bytesToList out.val ++ encodeSection (u8ToUInt8 sid) (bytesToList payload.val) ∧
      out'.val.length ≤ out.val.length + 6 + payload.val.length ⦄ := by
  unfold emit_section encodeSection
  simp only [lift, bind_ok]
  have hcap1 : out.val.length < Usize.max := by omega
  step as ⟨out1, hout1⟩
  have hplenEq : u32ToUInt32 (UScalar.cast .U32 (Slice.len payload)) =
      UInt32.ofNat (bytesToList payload.val).length := by
    apply u32ToUInt32_eq_of_val
    have hsl : (Slice.len payload).val = payload.val.length := Slice.len_val payload
    have hml : (bytesToList payload.val).length = payload.val.length := List.length_map _
    rw [hml]
    have hc : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length % 4294967296 := by
      simp [UScalar.cast_val_eq, hsl]
    rw [hc]; rfl
  have hcap2 : out1.val.length + 5 ≤ Usize.max := by rw [hout1]; simp; omega
  step as ⟨out2, hout2⟩
  have hout2Len : out2.val.length ≤ out.val.length + 6 := by
    have hlen2 := congrArg List.length hout2
    have hb := encodeU32_length_bounds (u32ToUInt32 (UScalar.cast .U32 (Slice.len payload)))
    simp only [bytesToList, List.length_map, List.length_append, hout1, List.length_cons,
               List.length_nil] at hlen2
    omega
  have hcap3 : out2.val.length + payload.val.length ≤ Usize.max := by omega
  step as ⟨out3, hout3⟩
  constructor
  · rw [hout3, bytesToList_append, hout2, hout1, bytesToList_append, hplenEq]
    simp [bytesToList, List.append_assoc]
  · rw [hout3]; simp; omega

@[step]
theorem emit_param_types_spec (p : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hp : p.val ≤ 4)
    (hcap : out.val.length + 4 ≤ Usize.max) :
    emit_param_types p out ⦃ out' =>
      bytesToList out'.val =
        bytesToList out.val ++ (List.replicate p.val ValType.i32).flatMap (fun t => [encodeValType t]) ∧
      out'.val.length = out.val.length + p.val ⦄ := by
  unfold emit_param_types
  have hval : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 := by omega
  rcases hval with h | h | h | h | h
  · have h1 : ¬(p ≥ 1#u32) := by scalar_tac
    have h2 : ¬(p ≥ 2#u32) := by scalar_tac
    have h3 : ¬(p ≥ 3#u32) := by scalar_tac
    have h4 : ¬(p ≥ 4#u32) := by scalar_tac
    simp [h1, h2, h3, h4, h]
  · have h1 : p ≥ 1#u32 := by scalar_tac
    have h2 : ¬(p ≥ 2#u32) := by scalar_tac
    have h3 : ¬(p ≥ 3#u32) := by scalar_tac
    have h4 : ¬(p ≥ 4#u32) := by scalar_tac
    simp only [h1, h2, h3, h4, ↓reduceIte, h]
    have hc1 : out.val.length < Usize.max := by omega
    step as ⟨o1, ho1⟩
    simp [ho1, bytesToList, const_val_i32]
  · have h1 : p ≥ 1#u32 := by scalar_tac
    have h2 : p ≥ 2#u32 := by scalar_tac
    have h3 : ¬(p ≥ 3#u32) := by scalar_tac
    have h4 : ¬(p ≥ 4#u32) := by scalar_tac
    simp only [h1, h2, h3, h4, ↓reduceIte, h]
    have hc1 : out.val.length < Usize.max := by omega
    step as ⟨o1, ho1⟩
    have hc2 : o1.val.length < Usize.max := by rw [ho1]; simp; omega
    step as ⟨o2, ho2⟩
    simp [ho2, ho1, bytesToList, const_val_i32, List.append_assoc]
  · have h1 : p ≥ 1#u32 := by scalar_tac
    have h2 : p ≥ 2#u32 := by scalar_tac
    have h3 : p ≥ 3#u32 := by scalar_tac
    have h4 : ¬(p ≥ 4#u32) := by scalar_tac
    simp only [h1, h2, h3, h4, ↓reduceIte, h]
    have hc1 : out.val.length < Usize.max := by omega
    step as ⟨o1, ho1⟩
    have hc2 : o1.val.length < Usize.max := by rw [ho1]; simp; omega
    step as ⟨o2, ho2⟩
    have hc3 : o2.val.length < Usize.max := by rw [ho2, ho1]; simp; omega
    step as ⟨o3, ho3⟩
    simp [ho3, ho2, ho1, bytesToList, const_val_i32, List.append_assoc]
  · have h1 : p ≥ 1#u32 := by scalar_tac
    have h2 : p ≥ 2#u32 := by scalar_tac
    have h3 : p ≥ 3#u32 := by scalar_tac
    have h4 : p ≥ 4#u32 := by scalar_tac
    simp only [h1, h2, h3, h4, ↓reduceIte, h]
    have hc1 : out.val.length < Usize.max := by omega
    step as ⟨o1, ho1⟩
    have hc2 : o1.val.length < Usize.max := by rw [ho1]; simp; omega
    step as ⟨o2, ho2⟩
    have hc3 : o2.val.length < Usize.max := by rw [ho2, ho1]; simp; omega
    step as ⟨o3, ho3⟩
    have hc4 : o3.val.length < Usize.max := by rw [ho3, ho2, ho1]; simp; omega
    step as ⟨o4, ho4⟩
    simp [ho4, ho3, ho2, ho1, bytesToList, const_val_i32, List.append_assoc]

@[step]
theorem emit_locals_header_spec (lc : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hcap : out.val.length + 7 ≤ Usize.max) :
    emit_locals_header lc out ⦃ out' =>
      bytesToList out'.val =
        bytesToList out.val ++
        encodeVec encodeLocalGroup (if lc.val == 0 then [] else [(lc.val, .i32)]) ∧
      out'.val.length ≤ out.val.length + 7 ⦄ := by
  unfold emit_locals_header
  split
  · rename_i h0
    have h0n : lc.val = 0 := by scalar_tac
    have hc1 : out.val.length < Usize.max := by omega
    step as ⟨o1, ho1⟩
    constructor
    · rw [ho1, bytesToList_append]
      simp only [h0n, beq_self_eq_true, ↓reduceIte, encodeVec, List.length_nil, List.flatMap_nil,
                 List.append_nil, bytesToList, List.map_cons, List.map_nil]
      rfl
    · rw [ho1]; simp
  · rename_i hnz
    have hnzN : lc.val ≠ 0 := by
      intro h; apply hnz; apply UScalar.eq_of_val_eq; simpa using h
    have hbeq : (lc.val == 0) = false := beq_false_of_ne hnzN
    have hc1 : out.val.length < Usize.max := by omega
    step as ⟨o1, ho1⟩
    have hc2 : o1.val.length + 5 ≤ Usize.max := by rw [ho1]; simp; omega
    step as ⟨o2, ho2⟩
    have ho2Len : o2.val.length ≤ out.val.length + 6 := by
      have hlen := congrArg List.length ho2
      have hb := encodeU32_length_bounds (u32ToUInt32 lc)
      simp only [bytesToList, List.length_map, List.length_append, ho1, List.length_cons,
                 List.length_nil] at hlen
      omega
    have hc3 : o2.val.length < Usize.max := by omega
    step as ⟨o3, ho3⟩
    have hlcEq : u32ToUInt32 lc = UInt32.ofNat lc.val := by
      apply u32ToUInt32_eq_of_val
      have hlt : lc.val < 4294967296 := by scalar_tac
      change lc.val = lc.val % 4294967296
      exact (Nat.mod_eq_of_lt hlt).symm
    constructor
    · rw [ho3, bytesToList_append, ho2, ho1, bytesToList_append, hlcEq]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, encodeVec, encodeLocalGroup,
                 List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
                 List.length_nil, Nat.zero_add, List.append_assoc]
      have h1 : encodeU32 (UInt32.ofNat 1) = [0x01] := rfl
      have hb1 : u8ToUInt8 1#u8 = 0x01 := rfl
      rw [h1]
      simp [bytesToList, hb1, const_val_i32]
    · rw [ho3]; simp; omega

/-! ### Top-Level Rust Refinement Theorems -/

/--
  Implementation Refinement Theorem for `magnetite_wasm_core::compile_module`:
  For EVERY Rust `magnetite_ir::Module`, `compile_module` terminates without panicking,
  succeeds with `Ok(bytes)` iff `SupportedModule (toIRModule m)`, and when it succeeds
  emits the exact byte-for-byte `.wasm` artifact of `Magnetite.Compiler.compileModuleBytes`.
-/
theorem compile_module_spec (m : magnetite_ir.Module) :
    compile_module m ⦃ r =>
      match r with
      | .Ok rustBytes =>
          SupportedModule (toIRModule m) ∧
          compileModuleBytes (toIRModule m) = some (bytesToList rustBytes.val)
      | .Err _ =>
          ¬ SupportedModule (toIRModule m) ⦄ := by
  unfold compile_module
  simp only [lift, bind_ok]
  step as ⟨rv, hrv⟩
  cases rv with
  | Err err =>
      simp only [spec_ok]
      intro hsupp
      exact hrv.mpr hsupp
  | Ok u =>
      have hsupp : SupportedModule (toIRModule m) := hrv.mp trivial
      rcases hsupp with ⟨hver, hfeat, fIR, hfsIR, hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
      have hlen1 : m.functions.val.length = 1 := by
        have := congrArg List.length hfsIR
        simp [toIRModule] at this; exact this
      cases hflist : m.functions.val with
      | nil => simp [hflist] at hlen1
      | cons f0 tail =>
          cases tail with
          | cons _ _ => simp [hflist] at hlen1
          | nil =>
              have hfIREq : fIR = toIRFunction f0 := by
                simp [toIRModule, hflist] at hfsIR
                exact hfsIR.symm
              subst hfIREq
              have hnameLen : f0.«name».val.length ≤ maxExportNameLen := by
                simp [ValidExportName, isValidExportName, toIRFunction, bytesToList,
                      Bool.and_eq_true] at hname
                exact hname.2.1
              have hparLe : f0.param_count.val ≤ 4 := by
                simpa [toIRFunction, maxParams] using hpar
              have hlocLe : f0.local_count.val ≤ 16 := by
                simpa [toIRFunction, maxExtraLocals] using hloc
              have hnodLe : nodeCount (toIRExpr f0.body) ≤ 1024 := by
                simpa [toIRFunction, maxExprNodes] using hnod
              have hUsz := usize_max_ge_u32_max
              -- Step through module.functions[0]
              step as ⟨func, hfunc⟩
              have hfuncEq : func = f0 := by simp [hfunc, hflist]
              subst hfuncEq
              -- Magic + Version (8 bytes)
              have hc_m0 : (alloc.vec.Vec.new Std.U8).val.length < Usize.max := by simp; omega
              step as ⟨o0, ho0⟩
              have hc_m1 : o0.val.length < Usize.max := by rw [ho0]; simp; omega
              step as ⟨o1, ho1⟩
              have hc_m2 : o1.val.length < Usize.max := by rw [ho1, ho0]; simp; omega
              step as ⟨o2, ho2⟩
              have hc_m3 : o2.val.length < Usize.max := by rw [ho2, ho1, ho0]; simp; omega
              step as ⟨o3, ho3⟩
              have hc_m4 : o3.val.length < Usize.max := by rw [ho3, ho2, ho1, ho0]; simp; omega
              step as ⟨o4, ho4⟩
              have hc_m5 : o4.val.length < Usize.max := by rw [ho4, ho3, ho2, ho1, ho0]; simp; omega
              step as ⟨o5, ho5⟩
              have hc_m6 : o5.val.length < Usize.max := by rw [ho5, ho4, ho3, ho2, ho1, ho0]; simp; omega
              step as ⟨o6, ho6⟩
              have hc_m7 : o6.val.length < Usize.max := by rw [ho6, ho5, ho4, ho3, ho2, ho1, ho0]; simp; omega
              step as ⟨o7, ho7⟩
              have ho7Bytes : bytesToList o7.val = wasmMagicVersion := by
                rw [ho7, ho6, ho5, ho4, ho3, ho2, ho1, ho0]
                rfl
              have ho7Len : o7.val.length = 8 := by
                have := congrArg List.length ho7Bytes; simp [bytesToList, wasmMagicVersion] at this; exact this
              -- Section 1: Type section
              step as ⟨tp0, htp0⟩
              have htp0Len : tp0.val.length = 1 := by rw [htp0]; simp
              have hc_tp1 : tp0.val.length < Usize.max := by omega
              step as ⟨tp1, htp1⟩
              have htp1Len : tp1.val.length = 2 := by rw [htp1]; simp; omega
              have hc_tp2 : tp1.val.length + 5 ≤ Usize.max := by omega
              step as ⟨tp2, htp2⟩
              have htp2Len : tp2.val.length ≤ 7 := by
                have hl := congrArg List.length htp2
                have hb := encodeU32_length_bounds (u32ToUInt32 func.param_count)
                simp [bytesToList, htp1, htp0] at hl; omega
              have hc_tp3 : tp2.val.length + 4 ≤ Usize.max := by omega
              step as ⟨tp3, htp3, htp3Len⟩
              have hc_tp4 : tp3.val.length < Usize.max := by omega
              step as ⟨tp4, htp4⟩
              have hc_tp5 : tp4.val.length < Usize.max := by rw [htp4]; simp; omega
              step as ⟨tp5, htp5⟩
              have htp5Len : tp5.val.length ≤ 13 := by rw [htp5, htp4]; simp; omega
              have htp5Bytes : bytesToList tp5.val =
                  encodeVec encodeFuncType
                    [{ params := List.replicate func.param_count.val .i32, results := [.i32] }] := by
                rw [htp5, bytesToList_append, htp4, bytesToList_append, htp3, htp2, htp1, htp0]
                have hpcEq : u32ToUInt32 func.param_count = UInt32.ofNat func.param_count.val := by
                  apply u32ToUInt32_eq_of_val; change func.param_count.val = func.param_count.val % 4294967296
                  omega
                rw [hpcEq]
                simp only [encodeVec, encodeFuncType, List.flatMap_cons, List.flatMap_nil,
                           List.append_nil, List.length_cons, List.length_nil, List.length_replicate,
                           Nat.zero_add, List.append_assoc, bytesToList_append]
                have h1 : encodeU32 (UInt32.ofNat 1) = [0x01] := rfl
                have hb1 : u8ToUInt8 1#u8 = 0x01 := rfl
                rw [h1]
                simp [bytesToList, hb1, const_functype, const_val_i32]
              have hsec1Cap : o7.val.length + 6 + (alloc.vec.Vec.deref tp5).val.length ≤ Usize.max := by
                simp [alloc.vec.Vec.deref]; omega
              have hsec1Len : (alloc.vec.Vec.deref tp5).val.length < 4294967296 := by
                simp [alloc.vec.Vec.deref]; omega
              step as ⟨o8, ho8, ho8Len⟩
              -- Section 3: Function section
              step as ⟨fp, hfp⟩
              have hfpLen : fp.val.length = 2 := by rw [hfp, htp0]; simp
              have hfpBytes : bytesToList fp.val =
                  encodeVec (fun idx => encodeU32 (UInt32.ofNat idx)) [0] := by
                rw [hfp, htp0]; rfl
              have hsec3Cap : o8.val.length + 6 + (alloc.vec.Vec.deref fp).val.length ≤ Usize.max := by
                simp [alloc.vec.Vec.deref] at ho8Len ⊢; omega
              have hsec3Len : (alloc.vec.Vec.deref fp).val.length < 4294967296 := by
                simp [alloc.vec.Vec.deref]; omega
              step as ⟨o9, ho9, ho9Len⟩
              -- Section 7: Export section
              have hnlenEq : u32ToUInt32 (UScalar.cast .U32 (alloc.vec.Vec.len func.«name»)) =
                  UInt32.ofNat (bytesToList func.«name».val).length := by
                apply u32ToUInt32_eq_of_val
                have hml : (bytesToList func.«name».val).length = func.«name».val.length := List.length_map _
                have hvl : (alloc.vec.Vec.len func.«name»).val = func.«name».val.length := by simp
                rw [hml]
                have hc : (UScalar.cast .U32 (alloc.vec.Vec.len func.«name»)).val =
                    func.«name».val.length % 4294967296 := by
                  simp [UScalar.cast_val_eq, hvl]
                rw [hc]; rfl
              have hc_ep0 : tp0.val.length + 5 ≤ Usize.max := by omega
              step as ⟨ep0, hep0⟩
              have hep0Len : ep0.val.length ≤ 6 := by
                have hl := congrArg List.length hep0
                have hb := encodeU32_length_bounds (u32ToUInt32 (UScalar.cast .U32 (alloc.vec.Vec.len func.«name»)))
                simp only [bytesToList, List.length_map, List.length_append, htp0Len] at hl
                omega
              have hep1Cap : ep0.val.length + (alloc.vec.Vec.deref func.«name»).val.length ≤ Usize.max := by
                simp [alloc.vec.Vec.deref]; unfold maxExportNameLen at hnameLen; omega
              step as ⟨ep1, hep1⟩
              have hep1Len : ep1.val.length ≤ 70 := by
                rw [hep1]; simp [alloc.vec.Vec.deref]; unfold maxExportNameLen at hnameLen; omega
              have hc_ep2 : ep1.val.length < Usize.max := by omega
              step as ⟨ep2, hep2⟩
              have hc_ep3 : ep2.val.length < Usize.max := by rw [hep2]; simp; omega
              step as ⟨ep3, hep3⟩
              have hep3Len : ep3.val.length ≤ 72 := by rw [hep3, hep2]; simp; omega
              have hep3Bytes : bytesToList ep3.val =
                  encodeVec encodeExport [{ «name» := bytesToList func.«name».val, desc := .func 0 }] := by
                rw [hep3, bytesToList_append, hep2, bytesToList_append, hep1, bytesToList_append,
                    hep0, htp0, hnlenEq]
                simp only [encodeVec, encodeExport, List.flatMap_cons, List.flatMap_nil,
                           List.append_nil, List.length_cons, List.length_nil, Nat.zero_add,
                           List.append_assoc, alloc.vec.Vec.deref]
                have h1 : encodeU32 (UInt32.ofNat 1) = [0x01] := rfl
                have h0 : encodeU32 (UInt32.ofNat 0) = [0x00] := rfl
                have hb1 : u8ToUInt8 1#u8 = 0x01 := rfl
                have hb0 : u8ToUInt8 0#u8 = 0x00 := rfl
                rw [h1, h0]
                simp [bytesToList, hb1, hb0, const_export_func]
              have hsec7Cap : o9.val.length + 6 + (alloc.vec.Vec.deref ep3).val.length ≤ Usize.max := by
                simp [alloc.vec.Vec.deref] at ho8Len ho9Len ⊢; omega
              have hsec7Len : (alloc.vec.Vec.deref ep3).val.length < 4294967296 := by
                simp [alloc.vec.Vec.deref]; omega
              step as ⟨o10, ho10, ho10Len⟩
              -- Section 10: Code section
              have hc_fb0 : (alloc.vec.Vec.new Std.U8).val.length + 7 ≤ Usize.max := by simp; omega
              step as ⟨fb0, hfb0, hfb0Len⟩
              have hfb0Len7 : fb0.val.length ≤ 7 := by simp at hfb0Len; exact hfb0Len
              have hwfBody : ExprWellFormed (func.param_count.val + func.local_count.val) (toIRExpr func.body) := by
                simpa [toIRFunction] using hwf
              have hcapBody : fb0.val.length + 6 * nodeCount (toIRExpr func.body) ≤ Usize.max := by omega
              apply WP.spec_bind (emit_expr_spec func.body fb0 (func.param_count.val + func.local_count.val) hwfBody hcapBody)
              rintro ⟨rBody, fb1⟩ ⟨rfl, exprBs, hExprBs, hfb1Bytes, hfb1Len⟩
              have hfb1Bound : fb1.val.length ≤ 6151 := by omega
              have hc_fb2 : fb1.val.length < Usize.max := by omega
              step as ⟨fb2, hfb2⟩
              have hfb2Bound : fb2.val.length ≤ 6152 := by rw [hfb2]; simp; omega
              have hfblenEq : u32ToUInt32 (UScalar.cast .U32 (alloc.vec.Vec.len fb2)) =
                  UInt32.ofNat (bytesToList fb2.val).length := by
                apply u32ToUInt32_eq_of_val
                have hml : (bytesToList fb2.val).length = fb2.val.length := List.length_map _
                have hvl : (alloc.vec.Vec.len fb2).val = fb2.val.length := by simp
                rw [hml]
                have hc : (UScalar.cast .U32 (alloc.vec.Vec.len fb2)).val = fb2.val.length % 4294967296 := by
                  simp [UScalar.cast_val_eq, hvl]
                rw [hc]; rfl
              step as ⟨cp0, hcp0⟩
              have hcp0Len : cp0.val.length ≤ 6 := by
                have hl := congrArg List.length hcp0
                have hb := encodeU32_length_bounds (u32ToUInt32 (UScalar.cast .U32 (alloc.vec.Vec.len fb2)))
                simp only [bytesToList, List.length_map, List.length_append, htp0Len] at hl
                omega
              have hcp1Cap : cp0.val.length + (alloc.vec.Vec.deref fb2).val.length ≤ Usize.max := by
                simp [alloc.vec.Vec.deref]; omega
              step as ⟨cp1, hcp1⟩
              have hcp1Len : cp1.val.length ≤ 6158 := by
                rw [hcp1]; simp [alloc.vec.Vec.deref]; omega
              have hsec10Cap : o10.val.length + 6 + (alloc.vec.Vec.deref cp1).val.length ≤ Usize.max := by
                simp [alloc.vec.Vec.deref] at ho8Len ho9Len ho10Len ⊢; omega
              have hsec10Len : (alloc.vec.Vec.deref cp1).val.length < 4294967296 := by
                simp [alloc.vec.Vec.deref]; omega
              step as ⟨o11, ho11, _⟩
              -- Connect emitted bytes identically to `compileModuleBytes (toIRModule m)`
              have hsuppFull : SupportedModule (toIRModule m) :=
                ⟨hver, hfeat, toIRFunction func, by simp [toIRModule, hflist],
                 hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
              refine ⟨hsuppFull, ?_⟩
              rcases compileExpr_total (func.param_count.val + func.local_count.val) (toIRExpr func.body) hwfBody
                with ⟨bodyInstrs, hbodyInstrs⟩
              have hExprBsEq : exprBs = encodeInstrs bodyInstrs := by
                rw [emitExprBytes_eq_encodeInstrs, hbodyInstrs] at hExprBs
                simp at hExprBs
                exact hExprBs.symm
              subst hExprBsEq
              have hfb2Bytes : bytesToList fb2.val =
                  encodeVec encodeLocalGroup (if func.local_count.val == 0 then [] else [(func.local_count.val, .i32)]) ++
                  encodeInstrs bodyInstrs ++ [opEnd] := by
                rw [hfb2, bytesToList_append, hfb1Bytes, hfb0]
                simp [bytesToList, const_op_end, List.append_assoc]
              have hcp1Bytes : bytesToList cp1.val =
                  encodeVec encodeCodeBody
                    [{ locals := if func.local_count.val == 0 then [] else [(func.local_count.val, .i32)],
                       body := bodyInstrs }] := by
                rw [hcp1, bytesToList_append, hcp0, htp0, hfblenEq]
                simp only [alloc.vec.Vec.deref, Slice.from_val, encodeVec, encodeCodeBody, List.flatMap_cons,
                           List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil,
                           Nat.zero_add, hfb2Bytes]
                have h1 : encodeU32 (UInt32.ofNat 1) = [0x01] := rfl
                have hb1 : u8ToUInt8 1#u8 = 0x01 := rfl
                rw [h1]
                simp [bytesToList, hb1, List.append_assoc]
              have hcompWasm : compileToWasm (toIRModule m) =
                  some {
                    types := [{ params := List.replicate func.param_count.val .i32, results := [.i32] }]
                    imports := []
                    funcs := [0]
                    tables := []
                    memories := []
                    globals := []
                    exports := [{ «name» := bytesToList func.«name».val, desc := .func 0 }]
                    start := none
                    elements := []
                    codes := [{ locals := if func.local_count.val == 0 then [] else [(func.local_count.val, .i32)],
                                body := bodyInstrs }]
                    datas := []
                  } := by
                unfold compileToWasm compileFunctionToWasm
                have hnameB : isValidExportName (bytesToList func.«name».val) = true := hname
                have hwfB : exprWellFormedB (func.param_count.val + func.local_count.val) (toIRExpr func.body) = true := hwfBody
                have hparN : ¬(func.param_count.val > maxParams) := by unfold maxParams; omega
                have hlocN : ¬(func.local_count.val > maxExtraLocals) := by unfold maxExtraLocals; omega
                have hnodN : ¬(nodeCount (toIRExpr func.body) > maxExprNodes) := by unfold maxExprNodes; omega
                have hstkN : ¬(stackDepth (toIRExpr func.body) > maxStackDepth) := by
                  simpa [toIRFunction] using Nat.not_lt.mpr hstk
                have hctlN : ¬(controlDepth (toIRExpr func.body) > maxControlDepth) := by
                  simpa [toIRFunction] using Nat.not_lt.mpr hctl
                have hres1 : func.result_count.val = 1 := by simpa [toIRFunction] using hres
                have hver1 : m.version.val = miniIRVersion := by simpa [toIRModule] using hver
                have hfeat0 : m.feature_flags.val = 0 := by simpa [toIRModule] using hfeat
                simp [toIRModule, toIRFunction, hver1, hfeat0, hflist, hnameB, hparN, hlocN, hres1,
                      hwfB, hnodN, hstkN, hctlN, hbodyInstrs]
              unfold compileModuleBytes
              rw [hcompWasm]
              simp only [Option.map_some, Option.some.injEq]
              unfold encodeModule
              rw [ho11, ho10, ho9, ho8, ho7Bytes]
              simp only [alloc.vec.Vec.deref, Slice.from_val, htp5Bytes, hfpBytes, hep3Bytes, hcp1Bytes,
                         const_sec_type, const_sec_func, const_sec_export, const_sec_code]

/--
  Implementation Refinement Theorem for `magnetite_wasm_core::compile_module_with_config`:
  Binds explicit configuration checking, supported-domain completeness, unsupported-input
  rejection, panic-freedom, and exact byte-for-byte agreement with `compileModuleBytes`.
-/
theorem compile_module_with_config_spec (m : magnetite_ir.Module) (cfg : CompileConfig) :
    compile_module_with_config m cfg ⦃ r =>
      match r with
      | .Ok rustBytes =>
          ValidConfig (toIRConfig cfg) ∧
          SupportedModule (toIRModule m) ∧
          compileModuleBytes (toIRModule m) = some (bytesToList rustBytes.val)
      | .Err _ =>
          ¬ (ValidConfig (toIRConfig cfg) ∧ SupportedModule (toIRModule m)) ⦄ := by
  unfold compile_module_with_config
  step as ⟨bcfg, hbcfg⟩
  split
  · rename_i hok
    have hcfg : ValidConfig (toIRConfig cfg) := hbcfg.mp hok
    apply WP.spec_mono (compile_module_spec m)
    intro r hr
    cases r with
    | Ok bytes => exact ⟨hcfg, hr.1, hr.2⟩
    | Err err => intro ⟨_, hsupp⟩; exact hr hsupp
  · rename_i hbad
    simp only [spec_ok]
    intro ⟨hcfg, _⟩
    exact hbad (hbcfg.mpr hcfg)

/-- Extract an explicit `Result.ok` witness from any Aeneas total-correctness `WP.spec`. -/
theorem result_eq_ok_of_spec {α : Type _} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ a, x = ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

end Magnetite.Proofs.RustRefinement
