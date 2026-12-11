import Aeneas
import Magnetite.Extracted.MagnetiteCore
import Magnetite.MiniIR.Spec
import Magnetite.Rv32i.Syntax
import Magnetite.Rv32i.Encode
import Magnetite.Rv32i.CompilerSpec
import Magnetite.Proofs.Rv32iEncodeRoundTrip
import Magnetite.Proofs.Rv32iSemanticPreservation
import Magnetite.Proofs.RustRefinement

/-!
# RV32I Implementation Refinement Proof (Rust `magnetite-rv32i-core` ↔ Lean Model)

Connects the actual Charon+Aeneas-extracted Rust RV32I backend core
(`magnetite_ir.magnetite_rv32i_core.compile_module` and `compile_module_with_config`)
directly to the verified Lean 4 compiler specification (`Magnetite.Rv32i.Compiler.compileToRv32i`).

Proves:
1. Panic-freedom and termination on ALL Rust inputs and configurations;
2. Bit-for-bit byte equality on `code_bytes`, exact `frame_bytes`, and exact
   DAL-A `branch_table` equality with `compileToRv32i`;
3. Exact supported-domain completeness (every supported input yields `Ok(compiled)`);
4. Explicit rejection of every unsupported input or config (`Err(e)` without panicking).
-/

namespace Magnetite.Proofs.Rv32iRefinement

open Aeneas Aeneas.Std Result ControlFlow WP
open magnetite_ir.magnetite_rv32i_core
open Magnetite.MiniIR
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Compiler
open Magnetite.Proofs.Rv32iEncodeRoundTrip
open Magnetite.Proofs.Rv32iSemanticPreservation
open Magnetite.Proofs.RustRefinement

/-! ### Exact Structural Bridges from Extracted Rust RV32I Types to Lean Spec Types -/

def toRv32iConfig (c : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) :
    Magnetite.Rv32i.Compiler.Rv32iConfig :=
  { profileId        := c.profile_id.val
    maxParams        := c.max_params.val
    maxExtraLocals   := c.max_extra_locals.val
    maxStackDepth    := c.max_stack_depth.val
    maxControlDepth  := c.max_control_depth.val
    maxExprNodes     := c.max_expr_nodes.val
    maxExportNameLen := c.max_export_name_len.val }

def toBranchTraceEntry (e : magnetite_ir.magnetite_rv32i_core.BranchTraceEntry) :
    Magnetite.Rv32i.BranchTraceEntry :=
  { ifIndex      := e.if_index.val
    beqPcOffset  := e.beq_pc_offset.val
    elsePcOffset := e.else_pc_offset.val
    joinPcOffset := e.join_pc_offset.val }

def toBranchTraceList (xs : List magnetite_ir.magnetite_rv32i_core.BranchTraceEntry) :
    List Magnetite.Rv32i.BranchTraceEntry :=
  xs.map toBranchTraceEntry

/-! ### Scalar, Bitwise, Shift, and Conversion Helpers -/

private theorem usize_max_ge_u32_max : 4294967295 ≤ Usize.max := by
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> omega

private theorem u32_max_eq : U32.max = 4294967295 := by
  simp [U32.max, U32.numBits]

private theorem u8ToUInt8_eq_of_val {x : Std.U8} {y : UInt8} (h : x.val = y.toNat) :
    u8ToUInt8 x = y := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.val = y.toNat; exact h

private theorem u32ToUInt32_eq_of_val {x : Std.U32} {y : UInt32} (h : x.val = y.toNat) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.val = y.toNat; exact h

private theorem u32ToUInt32_of_bv (x : Std.U32) (y : UInt32) (h : x.bv = y.toBitVec) :
    u32ToUInt32 x = y := by
  apply UInt32.eq_of_toBitVec_eq; exact h

private theorem u32_cast_u8_toUInt8 (x : Std.U32) :
    u8ToUInt8 (UScalar.cast .U8 x) = (u32ToUInt32 x).toUInt8 := by
  apply u8ToUInt8_eq_of_val; simp [UScalar.cast_val_eq]; rfl

private theorem u32_and_toUInt32 (x y : Std.U32) :
    u32ToUInt32 (x &&& y) = u32ToUInt32 x &&& u32ToUInt32 y := by
  apply u32ToUInt32_of_bv; simp [u32ToUInt32, UScalar.bv_and]

private theorem u32_or_toUInt32 (x y : Std.U32) :
    u32ToUInt32 (x ||| y) = u32ToUInt32 x ||| u32ToUInt32 y := by
  apply u32ToUInt32_of_bv; simp [u32ToUInt32, UScalar.bv_or]

private theorem u32_shl_spec (x : Std.U32) (s : Std.I32) (hs0 : 0 ≤ s.val) (hs32 : s.val < 32) :
    (x <<< s) ⦃ r => u32ToUInt32 r = u32ToUInt32 x <<< UInt32.ofNat s.val.toNat ⦄ := by
  step as ⟨r, _, hbv⟩
  apply u32ToUInt32_of_bv
  have hmod : s.val.toNat % 32 = s.val.toNat := Nat.mod_eq_of_lt (by omega)
  have hof : (UInt32.ofNat s.val.toNat).toBitVec.toNat % 32 = s.val.toNat := by
    have hlt : s.val.toNat < 4294967296 := by omega
    change (s.val.toNat % 4294967296) % 32 = s.val.toNat
    rw [Nat.mod_eq_of_lt hlt, hmod]
  change r.bv = x.bv <<< ((UInt32.ofNat s.val.toNat).toBitVec.toNat % 32)
  rw [hof]; exact hbv

private theorem u32_shr_spec (x : Std.U32) (s : Std.I32) (hs0 : 0 ≤ s.val) (hs32 : s.val < 32) :
    (x >>> s) ⦃ r => u32ToUInt32 r = u32ToUInt32 x >>> UInt32.ofNat s.val.toNat ⦄ := by
  step as ⟨r, _, hbv⟩
  apply u32ToUInt32_of_bv
  have hmod : s.val.toNat % 32 = s.val.toNat := Nat.mod_eq_of_lt (by omega)
  have hof : (UInt32.ofNat s.val.toNat).toBitVec.toNat % 32 = s.val.toNat := by
    have hlt : s.val.toNat < 4294967296 := by omega
    change (s.val.toNat % 4294967296) % 32 = s.val.toNat
    rw [Nat.mod_eq_of_lt hlt, hmod]
  change r.bv = x.bv >>> ((UInt32.ofNat s.val.toNat).toBitVec.toNat % 32)
  rw [hof]; exact hbv

private theorem u32_wrapping_add_toUInt32 (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y := by
  apply u32ToUInt32_of_bv
  simp [u32ToUInt32, core.num.U32.wrapping_add]

private theorem u32_wrapping_sub_toUInt32 (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_sub x y) = u32ToUInt32 x - u32ToUInt32 y := by
  apply u32ToUInt32_of_bv
  simp [u32ToUInt32, core.num.U32.wrapping_sub]

private theorem encodeI_mask12 (imm rs1 f3 rd op : UInt32) :
    encodeI (imm &&& 0xFFF) rs1 f3 rd op = encodeI imm rs1 f3 rd op := by
  unfold encodeI
  have h : (imm &&& 0xFFF) &&& 0xFFF = imm &&& 0xFFF := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq
    intro i; simp [Nat.testBit_and]
  rw [h]

private theorem ifCount_le_nodeCount (e : MiniIR.Expr) : ifCount e ≤ nodeCount e := by
  induction e with
  | const _ | localGet _ | unsupported _ => simp [ifCount, nodeCount]
  | localLet _ v b ihv ihb => simp [ifCount, nodeCount]; omega
  | binary _ l r ihl ihr => simp [ifCount, nodeCount]; omega
  | ifElse c t e ihc iht ihe => simp [ifCount, nodeCount]; omega

private theorem bytesToList_append (xs ys : List Std.U8) :
    bytesToList (xs ++ ys) = bytesToList xs ++ bytesToList ys := List.map_append

private theorem toBranchTraceList_append
    (xs ys : List magnetite_ir.magnetite_rv32i_core.BranchTraceEntry) :
    toBranchTraceList (xs ++ ys) = toBranchTraceList xs ++ toBranchTraceList ys := List.map_append

private theorem encodeProgram_nil : encodeProgram [] = [] := rfl

private theorem encodeProgram_cons (i : Instr) (is : List Instr) :
    encodeProgram (i :: is) = wordToBytesLE (encodeInstr i) ++ encodeProgram is := by
  simp [encodeProgram]

/-! ### Constant Bridges -/

private theorem const_reg_zero : u32ToUInt32 REG_ZERO = UInt32.ofNat regZero := by unfold REG_ZERO; rfl
private theorem const_reg_ra   : u32ToUInt32 REG_RA   = UInt32.ofNat regRa   := by unfold REG_RA; rfl
private theorem const_reg_sp   : u32ToUInt32 REG_SP   = UInt32.ofNat regSp   := by unfold REG_SP; rfl
private theorem const_reg_t0   : u32ToUInt32 REG_T0   = UInt32.ofNat regT0   := by unfold REG_T0; rfl
private theorem const_reg_a0   : u32ToUInt32 REG_A0   = UInt32.ofNat regA0   := by unfold REG_A0; rfl
private theorem const_reg_a1   : u32ToUInt32 REG_A1   = UInt32.ofNat regA1   := by unfold REG_A1; rfl
private theorem const_reg_a2   : u32ToUInt32 REG_A2   = UInt32.ofNat regA2   := by unfold REG_A2; rfl
private theorem const_reg_a3   : u32ToUInt32 REG_A3   = UInt32.ofNat regA3   := by unfold REG_A3; rfl

private theorem const_op_lui    : u32ToUInt32 OP_LUI    = opLui    := by unfold OP_LUI; rfl
private theorem const_op_jal    : u32ToUInt32 OP_JAL    = opJal    := by unfold OP_JAL; rfl
private theorem const_op_jalr   : u32ToUInt32 OP_JALR   = opJalr   := by unfold OP_JALR; rfl
private theorem const_op_branch : u32ToUInt32 OP_BRANCH = opBranch := by unfold OP_BRANCH; rfl
private theorem const_op_load   : u32ToUInt32 OP_LOAD   = opLoad   := by unfold OP_LOAD; rfl
private theorem const_op_store  : u32ToUInt32 OP_STORE  = opStore  := by unfold OP_STORE; rfl
private theorem const_op_imm    : u32ToUInt32 OP_IMM    = opImm    := by unfold OP_IMM; rfl
private theorem const_op_reg    : u32ToUInt32 OP_REG    = opReg    := by unfold OP_REG; rfl

private theorem const_f3_add_sub : u32ToUInt32 F3_ADD_SUB = f3AddSub := by unfold F3_ADD_SUB; rfl
private theorem const_f3_sll     : u32ToUInt32 F3_SLL     = f3Sll    := by unfold F3_SLL; rfl
private theorem const_f3_sltu    : u32ToUInt32 F3_SLTU    = f3Sltu   := by unfold F3_SLTU; rfl
private theorem const_f3_xor     : u32ToUInt32 F3_XOR     = f3Xor    := by unfold F3_XOR; rfl
private theorem const_f3_srl     : u32ToUInt32 F3_SRL     = f3SrlSra := by unfold F3_SRL; rfl
private theorem const_f3_or      : u32ToUInt32 F3_OR      = f3Or     := by unfold F3_OR; rfl
private theorem const_f3_and     : u32ToUInt32 F3_AND     = f3And    := by unfold F3_AND; rfl
private theorem const_f3_beq     : u32ToUInt32 F3_BEQ     = f3Beq    := by unfold F3_BEQ; rfl
private theorem const_f3_word    : u32ToUInt32 F3_WORD    = f3Word   := by unfold F3_WORD; rfl
private theorem const_f3_jalr    : u32ToUInt32 F3_JALR    = f3Jalr   := by unfold F3_JALR; rfl

private theorem const_f7_base : u32ToUInt32 F7_BASE = f7Base := by unfold F7_BASE; rfl
private theorem const_f7_sub  : u32ToUInt32 F7_SUB  = f7Alt  := by unfold F7_SUB; rfl

/-! ### Part 1: Validation, Metric, and Config Helper Specs -/

@[step]
theorem sat_add_u32_spec (a b : Std.U32) :
    sat_add_u32 a b ⦃ r => r.val = min (a.val + b.val) U32.max ⦄ := by
  unfold sat_add_u32
  have hEq : core.num.U32.MAX.val = U32.max := by rw [u32_max_eq]; unfold core.num.U32.MAX; decide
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
theorem is_valid_config_spec (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) :
    is_valid_config cfg ⦃ b => b = true ↔ ValidRv32iConfig (toRv32iConfig cfg) ⦄ := by
  unfold is_valid_config ValidRv32iConfig toRv32iConfig Magnetite.Rv32i.Compiler.Rv32iConfig.milestone2
  simp only [PROFILE_ID_RV32I_PURE, MAX_PARAMS, MAX_EXTRA_LOCALS, MAX_STACK_DEPTH,
             MAX_CONTROL_DEPTH, MAX_EXPR_NODES, MAX_EXPORT_NAME_LEN,
             profileIdRv32iPure, maxParams, maxExtraLocals, maxStackDepth,
             maxControlDepth, rv32iMaxExprNodes, maxExportNameLen]
  by_cases h1 : cfg.profile_id = 2#u32
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cfg.max_params = 4#u32
    · simp only [h2, ↓reduceIte]
      by_cases h3 : cfg.max_extra_locals = 16#u32
      · simp only [h3, ↓reduceIte]
        by_cases h4 : cfg.max_stack_depth = 64#u32
        · simp only [h4, ↓reduceIte]
          by_cases h5 : cfg.max_control_depth = 32#u32
          · simp only [h5, ↓reduceIte]
            by_cases h6 : cfg.max_expr_nodes = 256#u32
            · simp only [h6, ↓reduceIte, spec_ok, decide_eq_true_eq]
              constructor
              · intro h7; rw [h7]; rfl
              · intro heq
                apply UScalar.eq_of_val_eq
                exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.maxExportNameLen heq
            · simp only [h6, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
              intro heq; apply h6; apply UScalar.eq_of_val_eq
              exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.maxExprNodes heq
          · simp only [h5, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
            intro heq; apply h5; apply UScalar.eq_of_val_eq
            exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.maxControlDepth heq
        · simp only [h4, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
          intro heq; apply h4; apply UScalar.eq_of_val_eq
          exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.maxStackDepth heq
      · simp only [h3, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        intro heq; apply h3; apply UScalar.eq_of_val_eq
        exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.maxExtraLocals heq
    · simp only [h2, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
      intro heq; apply h2; apply UScalar.eq_of_val_eq
      exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.maxParams heq
  · simp only [h1, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
    intro heq; apply h1; apply UScalar.eq_of_val_eq
    exact congrArg Magnetite.Rv32i.Compiler.Rv32iConfig.profileId heq

private theorem is_valid_export_name_loop_spec
    (nm : Slice Std.U8) (len i : Std.Usize) (ok1 : Bool)
    (hlen : len.val = nm.val.length) (hi : i.val ≤ nm.val.length) :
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
        · simp only [spec_ok, hpa]; have : ¬(33 ≤ b.val ∧ b.val ≤ 126) := by scalar_tac
          simp [this]
        · split
          · simp only [spec_ok, hpa]; have : ¬(33 ≤ b.val ∧ b.val ≤ 126) := by scalar_tac
            simp [this]
          · simp only [spec_ok, hpa]; have : 33 ≤ b.val ∧ b.val ≤ 126 := by scalar_tac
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
      rw [h3, h1]; unfold maxExportNameLen; exact Nat.mod_eq_of_lt (by omega)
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
theorem is_supported_binop_spec (op : magnetite_ir.BinOp) :
    is_supported_binop op ⦃ b => b = isSupportedBinOp (toIRBinOp op) ⦄ := by
  cases op <;> simp [is_supported_binop, isSupportedBinOp, toIRBinOp]

@[step]
theorem check_expr_well_formed_spec (e : magnetite_ir.Expr) (total : Std.U32) :
    check_expr_well_formed e total ⦃ r =>
      (match r with | .Ok () => True | .Err _ => False) ↔
      ExprWellFormed total.val (toIRExpr e) ⦄ := by
  induction e with
  | Const _ => unfold check_expr_well_formed; simp [toIRExpr, ExprWellFormed, exprWellFormedB]
  | LocalGet idx =>
      unfold check_expr_well_formed
      split <;> simp [toIRExpr, ExprWellFormed, exprWellFormedB] <;> scalar_tac
  | LocalLet idx val body ihv ihb =>
      unfold check_expr_well_formed
      split
      · rename_i hge
        have hgeN : ¬(idx.val < total.val) := by scalar_tac
        simp [toIRExpr, ExprWellFormed, exprWellFormedB, hgeN]
      · rename_i hlt
        have hltN : idx.val < total.val := by scalar_tac
        apply WP.spec_bind ihv; intro rv hrv
        cases rv with
        | Ok u =>
            apply WP.spec_mono ihb; intro rb hrb
            have hv : exprWellFormedB total.val (toIRExpr val) = true := hrv.mp trivial
            simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true,
                       decide_eq_true hltN, hv, true_and]
            exact hrb
        | Err err =>
            simp only [spec_ok, toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true]
            constructor
            · intro hf; exact False.elim hf
            · intro ⟨⟨_, hv⟩, _⟩; exact hrv.mpr hv
  | Binary op l r ihl ihr =>
      unfold check_expr_well_formed
      step as ⟨bop, hbop⟩
      split
      · rename_i hsup
        have hsup' : isSupportedBinOp (toIRBinOp op) = true := by rw [← hbop]; exact hsup
        apply WP.spec_bind ihl; intro rl hrl
        cases rl with
        | Ok u =>
            apply WP.spec_mono ihr; intro rr hrr
            have hl : exprWellFormedB total.val (toIRExpr l) = true := hrl.mp trivial
            simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true, hsup', hl, true_and]
            exact hrr
        | Err err =>
            simp only [spec_ok, toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true]
            constructor
            · intro hf; exact False.elim hf
            · intro ⟨⟨_, hl⟩, _⟩; exact hrl.mpr hl
      · rename_i hunsup
        have hunsup' : isSupportedBinOp (toIRBinOp op) = false := by
          cases h : isSupportedBinOp (toIRBinOp op)
          · rfl
          · exfalso; exact hunsup (hbop.trans h)
        simp [toIRExpr, ExprWellFormed, exprWellFormedB, hunsup']
  | IfElse c t e ihc iht ihe =>
      unfold check_expr_well_formed
      apply WP.spec_bind ihc; intro rc hrc
      cases rc with
      | Ok u =>
          apply WP.spec_bind iht; intro rt hrt
          cases rt with
          | Ok u2 =>
              apply WP.spec_mono ihe; intro re hre
              have hc : exprWellFormedB total.val (toIRExpr c) = true := hrc.mp trivial
              have ht : exprWellFormedB total.val (toIRExpr t) = true := hrt.mp trivial
              simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true, hc, ht, true_and]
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
      unfold check_expr_well_formed; simp [toIRExpr, ExprWellFormed, exprWellFormedB]

@[step]
theorem expr_node_count_spec (e : magnetite_ir.Expr) :
    expr_node_count e ⦃ r => r.val = min (nodeCount (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const _ | LocalGet _ | Unsupported _ =>
      unfold expr_node_count; simp [toIRExpr, nodeCount, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      unfold expr_node_count
      apply WP.spec_bind ihv; intro rv hrv
      apply WP.spec_bind ihb; intro rb hrb
      step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩
      simp only [toIRExpr, nodeCount]; omega
  | Binary _ l r ihl ihr =>
      unfold expr_node_count
      apply WP.spec_bind ihl; intro rl hrl
      apply WP.spec_bind ihr; intro rr hrr
      step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩
      simp only [toIRExpr, nodeCount]; omega
  | IfElse c t e ihc iht ihe =>
      unfold expr_node_count
      apply WP.spec_bind ihc; intro rc hrc
      apply WP.spec_bind iht; intro rt hrt
      apply WP.spec_bind ihe; intro re hre
      step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩
      simp only [toIRExpr, nodeCount]; omega

theorem expr_stack_depth_spec (e : magnetite_ir.Expr) (total : Nat)
    (hwf : ExprWellFormed total (toIRExpr e)) :
    expr_stack_depth e ⦃ r => r.val = min (stackDepth (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const _ | LocalGet _ =>
      unfold expr_stack_depth; simp [toIRExpr, stackDepth, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      unfold expr_stack_depth
      apply WP.spec_bind (ihv hwf.1.2); intro rv hrv
      apply WP.spec_bind (ihb hwf.2); intro rb hrb
      step as ⟨m, hm⟩
      simp only [toIRExpr, stackDepth]; omega
  | Binary _ l r ihl ihr =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      unfold expr_stack_depth
      apply WP.spec_bind (ihl hwf.1.2); intro rl hrl
      apply WP.spec_bind (ihr hwf.2); intro rr hrr
      step as ⟨s1, hs1⟩; step as ⟨m, hm⟩
      simp only [toIRExpr, stackDepth]; omega
  | IfElse c t e ihc iht ihe =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      unfold expr_stack_depth
      apply WP.spec_bind (ihc hwf.1.1); intro rc hrc
      apply WP.spec_bind (iht hwf.1.2); intro rt hrt
      apply WP.spec_bind (ihe hwf.2); intro re hre
      step as ⟨m1, hm1⟩; step as ⟨m2, hm2⟩
      simp only [toIRExpr, stackDepth]; omega
  | Unsupported _ =>
      simp [toIRExpr, ExprWellFormed, exprWellFormedB] at hwf

@[step]
theorem expr_control_depth_spec (e : magnetite_ir.Expr) :
    expr_control_depth e ⦃ r => r.val = min (controlDepth (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const _ | LocalGet _ | Unsupported _ =>
      unfold expr_control_depth; simp [toIRExpr, controlDepth, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      unfold expr_control_depth
      apply WP.spec_bind ihv; intro rv hrv
      apply WP.spec_bind ihb; intro rb hrb
      step as ⟨m, hm⟩
      simp only [toIRExpr, controlDepth]; omega
  | Binary _ l r ihl ihr =>
      unfold expr_control_depth
      apply WP.spec_bind ihl; intro rl hrl
      apply WP.spec_bind ihr; intro rr hrr
      step as ⟨m, hm⟩
      simp only [toIRExpr, controlDepth]; omega
  | IfElse c t e ihc iht ihe =>
      unfold expr_control_depth
      apply WP.spec_bind ihc; intro rc hrc
      apply WP.spec_bind iht; intro rt hrt
      apply WP.spec_bind ihe; intro re hre
      step as ⟨m1, hm1⟩; step as ⟨s1, hs1⟩; step as ⟨m2, hm2⟩
      simp only [toIRExpr, controlDepth]; omega

@[step]
theorem validate_function_spec (f : magnetite_ir.Function) :
    validate_function f ⦃ r =>
      (match r with | .Ok () => True | .Err _ => False) ↔
      SupportedRv32iFunction (toIRFunction f) ⦄ := by
  unfold validate_function
  step as ⟨bname, hbname⟩
  have hnameEq : bname = isValidExportName (toIRFunction f).name := by
    simpa [toIRFunction, alloc.vec.Vec.deref] using hbname
  split
  · rename_i hname
    have hnameSpec : ValidExportName (toIRFunction f).name := by
      rw [ValidExportName, ← hnameEq]; exact hname
    split
    · rename_i hpar
      simp only [spec_ok, false_iff]
      intro hsf; rcases hsf with ⟨_, hparS, _⟩
      simp only [toIRFunction, maxParams] at hparS
      have : MAX_PARAMS.val = 4 := by unfold MAX_PARAMS; rfl
      have : f.param_count.val > MAX_PARAMS.val := hpar; omega
    · rename_i hparOk
      have hparVal : f.param_count.val ≤ maxParams := by
        have : MAX_PARAMS.val = 4 := by unfold MAX_PARAMS; rfl
        have : ¬(f.param_count.val > MAX_PARAMS.val) := hparOk
        unfold maxParams; omega
      split
      · rename_i hloc
        simp only [spec_ok, false_iff]
        intro hsf; rcases hsf with ⟨_, _, hlocS, _⟩
        simp only [toIRFunction, maxExtraLocals] at hlocS
        have : MAX_EXTRA_LOCALS.val = 16 := by unfold MAX_EXTRA_LOCALS; rfl
        have : f.local_count.val > MAX_EXTRA_LOCALS.val := hloc; omega
      · rename_i hlocOk
        have hlocVal : f.local_count.val ≤ maxExtraLocals := by
          have : MAX_EXTRA_LOCALS.val = 16 := by unfold MAX_EXTRA_LOCALS; rfl
          have : ¬(f.local_count.val > MAX_EXTRA_LOCALS.val) := hlocOk
          unfold maxExtraLocals; omega
        split
        · rename_i hres
          simp only [spec_ok, false_iff]
          intro hsf; rcases hsf with ⟨_, _, _, hresS, _⟩
          simp only [toIRFunction] at hresS
          have hne : f.result_count ≠ 1#u32 := by simpa using hres
          apply hne; apply UScalar.eq_of_val_eq; exact hresS
        · rename_i hresOk
          have hresVal : f.result_count.val = 1 := by scalar_tac
          have hsumBound : f.param_count.val + f.local_count.val ≤ U32.max := by
            rw [u32_max_eq]; unfold maxParams at hparVal; unfold maxExtraLocals at hlocVal; omega
          step as ⟨total_locals, htotal⟩
          step as ⟨rwf, hrwf⟩
          cases rwf with
          | Err _ =>
              simp only [spec_ok, false_iff]
              intro hsf; rcases hsf with ⟨_, _, _, _, hwfS, _⟩
              simp only [toIRFunction] at hwfS
              have : ExprWellFormed total_locals.val (toIRExpr f.body) := by simpa [htotal] using hwfS
              exact hrwf.mpr this
          | Ok _ =>
              have hwfSpec : ExprWellFormed (f.param_count.val + f.local_count.val) (toIRExpr f.body) := by
                have h1 := hrwf.mp trivial; simpa [htotal] using h1
              step as ⟨nc, hnc⟩
              have hmaxNodes : MAX_EXPR_NODES.val = rv32iMaxExprNodes := by
                unfold MAX_EXPR_NODES rv32iMaxExprNodes; rfl
              split
              · rename_i hgtN
                simp only [spec_ok, false_iff]
                intro hsf; rcases hsf with ⟨_, _, _, _, _, hnodS, _⟩
                simp only [toIRFunction] at hnodS
                have hgtV : nc.val > MAX_EXPR_NODES.val := hgtN
                rw [u32_max_eq] at hnc; unfold rv32iMaxExprNodes at hnodS hmaxNodes; omega
              · rename_i hleN
                have hnodSpec : nodeCount (toIRExpr f.body) ≤ rv32iMaxExprNodes := by
                  have hleV : ¬(nc.val > MAX_EXPR_NODES.val) := hleN
                  rw [u32_max_eq] at hnc; unfold rv32iMaxExprNodes at hmaxNodes ⊢; omega
                apply WP.spec_bind (expr_stack_depth_spec f.body _ hwfSpec)
                intro sd hsd
                have hmaxStk : MAX_STACK_DEPTH.val = maxStackDepth := by
                  unfold MAX_STACK_DEPTH maxStackDepth; rfl
                split
                · rename_i hgtS
                  simp only [spec_ok, false_iff]
                  intro hsf; rcases hsf with ⟨_, _, _, _, _, _, hstkS, _⟩
                  simp only [toIRFunction] at hstkS
                  have hgtV : sd.val > MAX_STACK_DEPTH.val := hgtS
                  rw [u32_max_eq] at hsd; unfold maxStackDepth at hstkS hmaxStk; omega
                · rename_i hleS
                  have hstkSpec : stackDepth (toIRExpr f.body) ≤ maxStackDepth := by
                    have hleV : ¬(sd.val > MAX_STACK_DEPTH.val) := hleS
                    rw [u32_max_eq] at hsd; unfold maxStackDepth at hmaxStk ⊢; omega
                  step as ⟨cd, hcd⟩
                  have hmaxCtrl : MAX_CONTROL_DEPTH.val = maxControlDepth := by
                    unfold MAX_CONTROL_DEPTH maxControlDepth; rfl
                  split
                  · rename_i hgtC
                    simp only [spec_ok, false_iff]
                    intro hsf; rcases hsf with ⟨_, _, _, _, _, _, _, hctlS⟩
                    simp only [toIRFunction] at hctlS
                    have hgtV : cd.val > MAX_CONTROL_DEPTH.val := hgtC
                    rw [u32_max_eq] at hcd; unfold maxControlDepth at hctlS hmaxCtrl; omega
                  · rename_i hleC
                    have hctlSpec : controlDepth (toIRExpr f.body) ≤ maxControlDepth := by
                      have hleV : ¬(cd.val > MAX_CONTROL_DEPTH.val) := hleC
                      rw [u32_max_eq] at hcd; unfold maxControlDepth at hmaxCtrl ⊢; omega
                    simp only [spec_ok, true_iff]
                    exact ⟨hnameSpec, hparVal, hlocVal, hresVal, hwfSpec, hnodSpec, hstkSpec, hctlSpec⟩
  · rename_i hbadName
    simp only [spec_ok, false_iff]
    intro hsf; rcases hsf with ⟨hnameS, _⟩
    rw [ValidExportName, ← hnameEq] at hnameS
    exact hbadName hnameS

@[step]
theorem validate_module_spec (m : magnetite_ir.Module) :
    validate_module m ⦃ r =>
      (match r with | .Ok () => True | .Err _ => False) ↔
      SupportedRv32iModule (toIRModule m) ⦄ := by
  unfold validate_module
  split
  · rename_i hbadVer
    simp only [spec_ok, false_iff]
    intro hsupp; rcases hsupp with ⟨hver, _⟩
    have hne : m.version ≠ magnetite_ir.MINI_IR_VERSION := by simpa using hbadVer
    apply hne; apply UScalar.eq_of_val_eq
    have hv : magnetite_ir.MINI_IR_VERSION.val = miniIRVersion := by
      unfold magnetite_ir.MINI_IR_VERSION miniIRVersion; rfl
    simpa [toIRModule, hv] using hver
  · rename_i hokVer
    have hverSpec : (toIRModule m).version = miniIRVersion := by
      simp [toIRModule, magnetite_ir.MINI_IR_VERSION, miniIRVersion] at hokVer ⊢; scalar_tac
    split
    · rename_i hbadFeat
      simp only [spec_ok, false_iff]
      intro hsupp; rcases hsupp with ⟨_, hfeat, _⟩
      have hne : m.feature_flags ≠ 0#u32 := by simpa using hbadFeat
      apply hne; apply UScalar.eq_of_val_eq
      simpa [toIRModule] using hfeat
    · rename_i hokFeat
      have hfeatSpec : (toIRModule m).featureFlags = 0 := by
        simp [toIRModule]; scalar_tac
      dsimp only
      split
      · rename_i hbadLen
        simp only [spec_ok, false_iff]
        intro hsupp; rcases hsupp with ⟨_, _, f, hf, _⟩
        have hlen1 : m.functions.val.length = 1 := by
          have := congrArg List.length hf; simp [toIRModule] at this; exact this
        have hvecLen : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
        scalar_tac
      · rename_i hokLen
        have hlen1 : m.functions.val.length = 1 := by
          have hvecLen : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
          scalar_tac
        step as ⟨f, hfGet⟩
        have hflist : m.functions.val = [f] := by
          cases h : m.functions.val with
          | nil => simp [h] at hlen1
          | cons f0 rest =>
              cases rest with
              | cons _ _ => simp [h] at hlen1
              | nil =>
                  have : f = f0 := by simpa [h] using hfGet
                  subst this; rfl
        apply WP.spec_mono (validate_function_spec f)
        intro rv hrv
        constructor
        · intro hok
          exact ⟨hverSpec, hfeatSpec, toIRFunction f, by simp [toIRModule, hflist], hrv.mp hok⟩
        · intro hsupp
          rcases hsupp with ⟨_, _, f', hf', hsf'⟩
          simp only [toIRModule, hflist, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hf'
          subst hf'
          exact hrv.mpr hsf'

/-! ### Part 2: Exact Bit-Level Instruction Encoder & Byte-Push Specs -/

@[step]
theorem encode_r_spec (f7 rs2 rs1 f3 rd op : Std.U32) :
    encode_r f7 rs2 rs1 f3 rd op ⦃ w =>
      u32ToUInt32 w = encodeR (u32ToUInt32 f7) (u32ToUInt32 rs2) (u32ToUInt32 rs1)
                              (u32ToUInt32 f3) (u32ToUInt32 rd) (u32ToUInt32 op) ⦄ := by
  unfold encode_r
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shl_spec _ 25#i32 (by decide) (by decide)); intro a1 ha1
  apply WP.spec_bind (u32_shl_spec _ 20#i32 (by decide) (by decide)); intro a2 ha2
  apply WP.spec_bind (u32_shl_spec _ 15#i32 (by decide) (by decide)); intro a3 ha3
  apply WP.spec_bind (u32_shl_spec _ 12#i32 (by decide) (by decide)); intro a4 ha4
  apply WP.spec_bind (u32_shl_spec _ 7#i32  (by decide) (by decide)); intro a5 ha5
  simp only [spec_ok, encodeR, u32_or_toUInt32, u32_and_toUInt32, ha1, ha2, ha3, ha4, ha5]
  rfl

@[step]
theorem encode_i_spec (imm rs1 f3 rd op : Std.U32) :
    encode_i imm rs1 f3 rd op ⦃ w =>
      u32ToUInt32 w = encodeI (u32ToUInt32 imm) (u32ToUInt32 rs1)
                              (u32ToUInt32 f3) (u32ToUInt32 rd) (u32ToUInt32 op) ⦄ := by
  unfold encode_i
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shl_spec _ 20#i32 (by decide) (by decide)); intro a1 ha1
  apply WP.spec_bind (u32_shl_spec _ 15#i32 (by decide) (by decide)); intro a2 ha2
  apply WP.spec_bind (u32_shl_spec _ 12#i32 (by decide) (by decide)); intro a3 ha3
  apply WP.spec_bind (u32_shl_spec _ 7#i32  (by decide) (by decide)); intro a4 ha4
  simp only [spec_ok, encodeI, u32_or_toUInt32, u32_and_toUInt32, ha1, ha2, ha3, ha4]
  rfl

@[step]
theorem encode_s_spec (imm rs2 rs1 f3 op : Std.U32) :
    encode_s imm rs2 rs1 f3 op ⦃ w =>
      u32ToUInt32 w = encodeS (u32ToUInt32 imm) (u32ToUInt32 rs2) (u32ToUInt32 rs1)
                              (u32ToUInt32 f3) (u32ToUInt32 op) ⦄ := by
  unfold encode_s
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shr_spec _ 5#i32  (by decide) (by decide)); intro s1 hs1
  apply WP.spec_bind (u32_shl_spec _ 25#i32 (by decide) (by decide)); intro a1 ha1
  apply WP.spec_bind (u32_shl_spec _ 20#i32 (by decide) (by decide)); intro a2 ha2
  apply WP.spec_bind (u32_shl_spec _ 15#i32 (by decide) (by decide)); intro a3 ha3
  apply WP.spec_bind (u32_shl_spec _ 12#i32 (by decide) (by decide)); intro a4 ha4
  apply WP.spec_bind (u32_shl_spec _ 7#i32  (by decide) (by decide)); intro a5 ha5
  simp only [spec_ok, encodeS, u32_or_toUInt32, u32_and_toUInt32, hs1, ha1, ha2, ha3, ha4, ha5]
  rfl

@[step]
theorem encode_b_spec (imm rs2 rs1 f3 op : Std.U32) :
    encode_b imm rs2 rs1 f3 op ⦃ w =>
      u32ToUInt32 w = encodeB (u32ToUInt32 imm) (u32ToUInt32 rs2) (u32ToUInt32 rs1)
                              (u32ToUInt32 f3) (u32ToUInt32 op) ⦄ := by
  unfold encode_b
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shr_spec _ 12#i32 (by decide) (by decide)); intro s1 hs1
  apply WP.spec_bind (u32_shl_spec _ 31#i32 (by decide) (by decide)); intro a1 ha1
  apply WP.spec_bind (u32_shr_spec _ 5#i32  (by decide) (by decide)); intro s2 hs2
  apply WP.spec_bind (u32_shl_spec _ 25#i32 (by decide) (by decide)); intro a2 ha2
  apply WP.spec_bind (u32_shl_spec _ 20#i32 (by decide) (by decide)); intro a3 ha3
  apply WP.spec_bind (u32_shl_spec _ 15#i32 (by decide) (by decide)); intro a4 ha4
  apply WP.spec_bind (u32_shl_spec _ 12#i32 (by decide) (by decide)); intro a5 ha5
  apply WP.spec_bind (u32_shr_spec _ 1#i32  (by decide) (by decide)); intro s3 hs3
  apply WP.spec_bind (u32_shl_spec _ 8#i32  (by decide) (by decide)); intro a6 ha6
  apply WP.spec_bind (u32_shr_spec _ 11#i32 (by decide) (by decide)); intro s4 hs4
  apply WP.spec_bind (u32_shl_spec _ 7#i32  (by decide) (by decide)); intro a7 ha7
  simp only [spec_ok, encodeB, u32_or_toUInt32, u32_and_toUInt32,
             hs1, ha1, hs2, ha2, ha3, ha4, ha5, hs3, ha6, hs4, ha7]
  rfl

@[step]
theorem encode_u_spec (imm rd op : Std.U32) :
    encode_u imm rd op ⦃ w =>
      u32ToUInt32 w = encodeU (u32ToUInt32 imm) (u32ToUInt32 rd) (u32ToUInt32 op) ⦄ := by
  unfold encode_u
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shl_spec _ 7#i32 (by decide) (by decide)); intro a1 ha1
  simp only [spec_ok, encodeU, u32_or_toUInt32, u32_and_toUInt32, ha1]
  rfl

@[step]
theorem encode_j_spec (imm rd op : Std.U32) :
    encode_j imm rd op ⦃ w =>
      u32ToUInt32 w = encodeJ (u32ToUInt32 imm) (u32ToUInt32 rd) (u32ToUInt32 op) ⦄ := by
  unfold encode_j
  simp only [lift, bind_ok]
  apply WP.spec_bind (u32_shr_spec _ 20#i32 (by decide) (by decide)); intro s1 hs1
  apply WP.spec_bind (u32_shl_spec _ 31#i32 (by decide) (by decide)); intro a1 ha1
  apply WP.spec_bind (u32_shr_spec _ 1#i32  (by decide) (by decide)); intro s2 hs2
  apply WP.spec_bind (u32_shl_spec _ 21#i32 (by decide) (by decide)); intro a2 ha2
  apply WP.spec_bind (u32_shr_spec _ 11#i32 (by decide) (by decide)); intro s3 hs3
  apply WP.spec_bind (u32_shl_spec _ 20#i32 (by decide) (by decide)); intro a3 ha3
  apply WP.spec_bind (u32_shr_spec _ 12#i32 (by decide) (by decide)); intro s4 hs4
  apply WP.spec_bind (u32_shl_spec _ 12#i32 (by decide) (by decide)); intro a4 ha4
  apply WP.spec_bind (u32_shl_spec _ 7#i32  (by decide) (by decide)); intro a5 ha5
  simp only [spec_ok, encodeJ, u32_or_toUInt32, u32_and_toUInt32,
             hs1, ha1, hs2, ha2, hs3, ha3, hs4, ha4, ha5]
  rfl

theorem push_u32_le_spec (word : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hcap : out.val.length + 4 ≤ Usize.max) :
    push_u32_le word out ⦃ out' =>
      bytesToList out'.val = bytesToList out.val ++ wordToBytesLE (u32ToUInt32 word) ∧
      out'.val.length = out.val.length + 4 ⦄ := by
  unfold push_u32_le
  simp only [lift, bind_ok]
  step as ⟨o1, ho1⟩
  have ho1len : o1.val.length = out.val.length + 1 := by simp [ho1]
  apply WP.spec_bind (u32_shr_spec word 8#i32 (by decide) (by decide)); intro s1 hs1
  step as ⟨o2, ho2⟩
  have ho2len : o2.val.length = out.val.length + 2 := by simp [ho2, ho1len]
  apply WP.spec_bind (u32_shr_spec word 16#i32 (by decide) (by decide)); intro s2 hs2
  step as ⟨o3, ho3⟩
  have ho3len : o3.val.length = out.val.length + 3 := by simp [ho3, ho2len]
  apply WP.spec_bind (u32_shr_spec word 24#i32 (by decide) (by decide)); intro s3 hs3
  step as ⟨o4, ho4⟩
  refine ⟨?_, ?_⟩
  · rw [ho4, ho3, ho2, ho1]
    simp only [bytesToList, List.map_append, List.map_cons, List.map_nil,
               u32_cast_u8_toUInt8, u32_and_toUInt32, hs1, hs2, hs3, wordToBytesLE, List.append_assoc]
    rfl
  · simp [ho4, ho3, ho2, ho1]

/-! ### Part 3: Instruction Count, Constant, BinOp, and Expression Emission Specs -/

@[step]
theorem fits_signed_imm12_spec (v : Std.U32) :
    fits_signed_imm12 v ⦃ b => b = fitsSignedImm12 (u32ToUInt32 v) ⦄ := by
  unfold fits_signed_imm12 fitsSignedImm12
  have hv : (u32ToUInt32 v).toNat = v.val := rfl
  split
  · rename_i hlt
    have h1 : u32ToUInt32 v < 0x800 := by change v.val < 2048; scalar_tac
    simp [h1]
  · rename_i hge
    have h1 : ¬(u32ToUInt32 v < 0x800) := by change ¬(v.val < 2048); scalar_tac
    simp only [spec_ok, h1, decide_false, Bool.false_or]
    by_cases h2 : v >= 4294965248#u32
    · have h2' : u32ToUInt32 v ≥ 0xFFFFF800 := by change 4294965248 ≤ v.val; scalar_tac
      simp [h2, h2']
    · have h2' : ¬(u32ToUInt32 v ≥ 0xFFFFF800) := by change ¬(4294965248 ≤ v.val); scalar_tac
      simp [h2, h2']

@[step]
theorem const_instr_count_spec (v : Std.U32) :
    const_instr_count v ⦃ n => n.val = constInstrCount (u32ToUInt32 v) ⦄ := by
  unfold const_instr_count constInstrCount
  step as ⟨b, hb⟩
  simp only [hb]
  split
  · simp
  · simp only [lift, bind_ok]
    have hmask : (v &&& 4095#u32 = 0#u32) ↔ ((u32ToUInt32 v &&& 0xFFF) == 0) = true := by
      simp only [beq_iff_eq]
      constructor
      · intro h; rw [show (0xFFF : UInt32) = u32ToUInt32 4095#u32 from rfl, ← u32_and_toUInt32, h]; rfl
      · intro h
        apply UScalar.eq_of_val_eq
        have h1 : (u32ToUInt32 (v &&& 4095#u32)).toNat = 0 := by
          rw [u32_and_toUInt32]; exact congrArg UInt32.toNat h
        exact h1
    split
    · rename_i h0; simp [hmask.mp h0]
    · rename_i hnz
      have hne : ((u32ToUInt32 v &&& 0xFFF) == 0) = false := by
        cases h : ((u32ToUInt32 v &&& 0xFFF) == 0)
        · rfl
        · exfalso; exact hnz (hmask.mpr h)
      simp [hne]

@[step]
theorem binop_instr_count_spec (op : magnetite_ir.BinOp) :
    binop_instr_count op ⦃ n => n.val = binopInstrCount (toIRBinOp op) ⦄ := by
  cases op <;> simp [binop_instr_count, binopInstrCount, toIRBinOp]

@[step]
theorem expr_instr_count_spec (e : magnetite_ir.Expr) :
    expr_instr_count e ⦃ n => n.val = min (exprInstrCount (toIRExpr e)) U32.max ⦄ := by
  induction e with
  | Const v =>
      unfold expr_instr_count
      step as ⟨n, hn⟩
      have := constInstrCount_le_two (u32ToUInt32 v)
      simp only [toIRExpr, exprInstrCount, u32_max_eq] at hn ⊢; omega
  | LocalGet _ =>
      unfold expr_instr_count; simp [toIRExpr, exprInstrCount, u32_max_eq]
  | LocalLet _ v b ihv ihb =>
      unfold expr_instr_count
      apply WP.spec_bind ihv; intro rv hrv
      apply WP.spec_bind ihb; intro rb hrb
      step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩
      simp only [toIRExpr, exprInstrCount]; omega
  | Binary op l r ihl ihr =>
      unfold expr_instr_count
      apply WP.spec_bind ihl; intro rl hrl
      apply WP.spec_bind ihr; intro rr hrr
      step as ⟨opn, hopn⟩
      step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩
      have := binopInstrCount_le_two (toIRBinOp op)
      simp only [toIRExpr, exprInstrCount, u32_max_eq] at *; omega
  | IfElse c t e ihc iht ihe =>
      unfold expr_instr_count
      apply WP.spec_bind ihc; intro rc hrc
      apply WP.spec_bind iht; intro rt hrt
      apply WP.spec_bind ihe; intro re hre
      step as ⟨s1, hs1⟩; step as ⟨s2, hs2⟩; step as ⟨s3, hs3⟩
      simp only [toIRExpr, exprInstrCount]; omega
  | Unsupported _ =>
      unfold expr_instr_count; simp [toIRExpr, exprInstrCount, u32_max_eq]

theorem emit_const_a0_spec (v : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hcap : out.val.length + 8 ≤ Usize.max) :
    emit_const_a0 v out ⦃ out' =>
      bytesToList out'.val = bytesToList out.val ++ encodeProgram (compileConstA0 (u32ToUInt32 v)) ∧
      out'.val.length = out.val.length + constInstrCount (u32ToUInt32 v) * 4 ⦄ := by
  unfold emit_const_a0 compileConstA0 constInstrCount
  step as ⟨b, hb⟩
  simp only [hb]
  split
  · step as ⟨w, hw⟩
    apply WP.spec_mono (push_u32_le_spec w out (by omega))
    intro o1 ⟨ho1, hlen1⟩
    refine ⟨?_, by omega⟩
    rw [ho1, hw, const_reg_zero, const_f3_add_sub, const_reg_a0, const_op_imm]
    simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeInstr, encodeI_mask12]
  · simp only [lift, bind_ok]
    have hmask : (v &&& 4095#u32 = 0#u32) ↔ ((u32ToUInt32 v &&& 0xFFF) == 0) = true := by
      simp only [beq_iff_eq]
      constructor
      · intro h; rw [show (0xFFF : UInt32) = u32ToUInt32 4095#u32 from rfl, ← u32_and_toUInt32, h]; rfl
      · intro h
        apply UScalar.eq_of_val_eq
        have h1 : (u32ToUInt32 (v &&& 4095#u32)).toNat = 0 := by
          rw [u32_and_toUInt32]; exact congrArg UInt32.toNat h
        exact h1
    split
    · rename_i h0
      simp only [hmask.mp h0, ↓reduceIte]
      step as ⟨w, hw⟩
      apply WP.spec_mono (push_u32_le_spec w out (by omega))
      intro o1 ⟨ho1, hlen1⟩
      refine ⟨?_, by omega⟩
      rw [ho1, hw, const_reg_a0, const_op_lui]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeInstr]
    · rename_i hnz
      have hne : ((u32ToUInt32 v &&& 0xFFF) == 0) = false := by
        cases h : ((u32ToUInt32 v &&& 0xFFF) == 0)
        · rfl
        · exfalso; exact hnz (hmask.mpr h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      step as ⟨w1, hw1⟩
      apply WP.spec_bind (push_u32_le_spec w1 out (by omega))
      intro o1 ⟨ho1, hlen1⟩
      step as ⟨w2, hw2⟩
      apply WP.spec_mono (push_u32_le_spec w2 o1 (by omega))
      intro o2 ⟨ho2, hlen2⟩
      refine ⟨?_, by omega⟩
      rw [ho2, ho1, hw1, hw2, u32_and_toUInt32, u32_wrapping_add_toUInt32,
          u32_and_toUInt32, const_reg_a0, const_op_lui, const_f3_add_sub, const_op_imm]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                 encodeInstr, List.append_assoc]
      rfl

theorem emit_binop_t0_a0_spec (op : magnetite_ir.BinOp) (out : alloc.vec.Vec Std.U8)
    (hsupp : SupportedBinOp (toIRBinOp op))
    (hcap : out.val.length + 8 ≤ Usize.max) :
    emit_binop_t0_a0 op out ⦃ (r, out') =>
      ∃ oi, r = .Ok () ∧
            compileBinOpT0A0 (toIRBinOp op) = some oi ∧
            bytesToList out'.val = bytesToList out.val ++ encodeProgram oi ∧
            out'.val.length = out.val.length + binopInstrCount (toIRBinOp op) * 4 ⦄ := by
  cases op with
  | DivS => simp [SupportedBinOp, isSupportedBinOp, toIRBinOp] at hsupp
  | Add | Sub | And | Or | Xor | Shl | ShrU | LtU | GtU =>
      unfold emit_binop_t0_a0
      step as ⟨w, hw⟩
      apply WP.spec_bind (push_u32_le_spec w out (by omega))
      intro o1 ⟨ho1, hlen1⟩
      simp only [spec_ok]
      refine ⟨_, rfl, rfl, ?_, by simp [binopInstrCount, toIRBinOp]; omega⟩
      rw [ho1, hw]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeInstr,
                 const_f7_base, const_f7_sub, const_reg_a0, const_reg_t0, const_op_reg,
                 const_f3_add_sub, const_f3_and, const_f3_or, const_f3_xor,
                 const_f3_sll, const_f3_srl, const_f3_sltu]
  | Ne =>
      unfold emit_binop_t0_a0
      step as ⟨w1, hw1⟩
      apply WP.spec_bind (push_u32_le_spec w1 out (by omega))
      intro o1 ⟨ho1, hlen1⟩
      step as ⟨w2, hw2⟩
      apply WP.spec_bind (push_u32_le_spec w2 o1 (by omega))
      intro o2 ⟨ho2, hlen2⟩
      simp only [spec_ok]
      refine ⟨_, rfl, rfl, ?_, by simp [binopInstrCount, toIRBinOp]; omega⟩
      rw [ho2, ho1, hw1, hw2]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeInstr,
                 List.append_assoc, const_f7_base, const_reg_a0, const_reg_t0, const_reg_zero,
                 const_op_reg, const_f3_xor, const_f3_sltu]
  | Eq | LeU | GeU =>
      unfold emit_binop_t0_a0
      step as ⟨w1, hw1⟩
      apply WP.spec_bind (push_u32_le_spec w1 out (by omega))
      intro o1 ⟨ho1, hlen1⟩
      step as ⟨w2, hw2⟩
      apply WP.spec_bind (push_u32_le_spec w2 o1 (by omega))
      intro o2 ⟨ho2, hlen2⟩
      simp only [spec_ok]
      refine ⟨_, rfl, rfl, ?_, by simp [binopInstrCount, toIRBinOp]; omega⟩
      rw [ho2, ho1, hw1, hw2]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeInstr,
                 List.append_assoc, const_f7_base, const_reg_a0, const_reg_t0,
                 const_op_reg, const_op_imm, const_f3_xor, const_f3_sltu]
      rfl

theorem emit_expr_spec
    (e : magnetite_ir.Expr) (totalLocals tempDepth : Std.U32)
    (out : alloc.vec.Vec Std.U8)
    (branches : alloc.vec.Vec magnetite_ir.magnetite_rv32i_core.BranchTraceEntry)
    (htl : totalLocals.val ≤ 20)
    (hst : tempDepth.val + stackDepth (toIRExpr e) ≤ 64)
    (hnod : nodeCount (toIRExpr e) ≤ rv32iMaxExprNodes)
    (hwf : ExprWellFormed totalLocals.val (toIRExpr e))
    (houtBound : out.val.length + exprInstrCount (toIRExpr e) * 4 ≤ 4096)
    (hbrBound : branches.val.length + ifCount (toIRExpr e) ≤ 256) :
    emit_expr e totalLocals tempDepth out branches ⦃ (r, out', branches') =>
      ∃ ins, r = .Ok () ∧
        compileExpr totalLocals.val tempDepth.val (toIRExpr e) = some ins ∧
        bytesToList out'.val = bytesToList out.val ++ encodeProgram ins ∧
        out'.val.length = out.val.length + exprInstrCount (toIRExpr e) * 4 ∧
        toBranchTraceList branches'.val =
          toBranchTraceList branches.val ++ collectBranchTrace (toIRExpr e) out.val.length branches.val.length ∧
        branches'.val.length = branches.val.length + ifCount (toIRExpr e) ⦄ := by
  have husize : 4294967295 ≤ Usize.max := usize_max_ge_u32_max
  induction e generalizing tempDepth out branches with
  | Const v =>
      unfold emit_expr
      have hcap : out.val.length + 8 ≤ Usize.max := by omega
      apply WP.spec_bind (emit_const_a0_spec v out hcap)
      intro o1 ⟨ho1, hlen1⟩
      simp only [spec_ok]
      exact ⟨compileConstA0 (u32ToUInt32 v), rfl, rfl, ho1,
             by simp [toIRExpr, exprInstrCount, hlen1], by simp [toIRExpr, collectBranchTrace],
             by simp [toIRExpr, ifCount]⟩
  | LocalGet idx =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, decide_eq_true_eq] at hwf
      unfold emit_expr
      have hmulBound : idx.val * 4 ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨off, hoff⟩
      step as ⟨w, hw⟩
      apply WP.spec_bind (push_u32_le_spec w out (by omega))
      intro o1 ⟨ho1, hlen1⟩
      simp only [spec_ok]
      refine ⟨[.lw regA0 regSp (UInt32.ofNat (idx.val * 4))], rfl, rfl, ?_,
              by simp [toIRExpr, exprInstrCount, hlen1], by simp [toIRExpr, collectBranchTrace],
              by simp [toIRExpr, ifCount]⟩
      have hoffEq : u32ToUInt32 off = UInt32.ofNat (idx.val * 4) := by
        apply u32ToUInt32_eq_of_val; rw [hoff]; change idx.val * 4 = (idx.val * 4) % 4294967296
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [ho1, hw, hoffEq, const_reg_sp, const_f3_word, const_reg_a0, const_op_load]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeInstr]
  | LocalLet idx val body ihv ihb =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases hwf with ⟨⟨hidx, hwfV⟩, hwfB⟩
      simp only [toIRExpr, stackDepth, nodeCount, exprInstrCount, ifCount] at hst hnod houtBound hbrBound
      unfold emit_expr
      apply WP.spec_bind (ihv tempDepth out branches (by omega) (by omega) hwfV (by omega) (by omega))
      rintro ⟨rv, o1, br1⟩ ⟨vi, hrv, hcompV, ho1, hlen1, hbr1, hbrLen1⟩
      subst hrv
      have hmulBound : idx.val * 4 ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨off, hoff⟩
      step as ⟨w, hw⟩
      apply WP.spec_bind (push_u32_le_spec w o1 (by omega))
      intro o2 ⟨ho2, hlen2⟩
      apply WP.spec_mono (ihb tempDepth o2 br1 (by omega) (by omega) hwfB (by omega) (by omega))
      rintro ⟨rb, o3, br2⟩ ⟨bi, hrb, hcompB, ho3, hlen3, hbr2, hbrLen2⟩
      refine ⟨vi ++ [.sw regSp regA0 (UInt32.ofNat (idx.val * 4))] ++ bi, hrb,
              by simp only [toIRExpr, compileExpr, hcompV, hcompB]; rfl, ?_,
              by simp only [toIRExpr, exprInstrCount]; omega, ?_,
              by simp only [toIRExpr, ifCount]; omega⟩
      · have hoffEq : u32ToUInt32 off = UInt32.ofNat (idx.val * 4) := by
          apply u32ToUInt32_eq_of_val; rw [hoff]; change idx.val * 4 = (idx.val * 4) % 4294967296
          exact (Nat.mod_eq_of_lt (by omega)).symm
        rw [ho3, ho2, ho1, hw, hoffEq, const_reg_a0, const_reg_sp, const_f3_word, const_op_store]
        simp only [encodeProgram_append, encodeProgram_cons, encodeProgram_nil,
                   List.append_nil, encodeInstr, List.append_assoc]
      · rw [hbr2, hbr1, hlen2, hlen1, hbrLen1]
        have hpc : out.val.length + exprInstrCount (toIRExpr val) * 4 + 4 =
                   out.val.length + (exprInstrCount (toIRExpr val) + 1) * 4 := by omega
        simp only [toIRExpr, collectBranchTrace, hpc, List.append_assoc]
  | Binary op l r ihl ihr =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hop, hwfL⟩, hwfR⟩
      simp only [toIRExpr, stackDepth, nodeCount, exprInstrCount, ifCount] at hst hnod houtBound hbrBound
      unfold emit_expr
      apply WP.spec_bind (ihl tempDepth out branches (by omega) (by omega) hwfL (by omega) (by omega))
      rintro ⟨rl, o1, br1⟩ ⟨li, hrl, hcompL, ho1, hlen1, hbr1, hbrLen1⟩
      subst hrl
      have hslotBound : totalLocals.val + tempDepth.val ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨slot, hslot⟩
      have hoffBound : slot.val * 4 ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨tempOff, htempOff⟩
      step as ⟨wSw, hwSw⟩
      apply WP.spec_bind (push_u32_le_spec wSw o1 (by omega))
      intro o2 ⟨ho2, hlen2⟩
      have hd1Bound : tempDepth.val + 1 ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨d1, hd1⟩
      apply WP.spec_bind (ihr d1 o2 br1 (by omega) (by omega) hwfR (by omega) (by omega))
      rintro ⟨rr, o3, br2⟩ ⟨ri, hrr, hcompR, ho3, hlen3, hbr2, hbrLen2⟩
      subst hrr
      step as ⟨wLw, hwLw⟩
      apply WP.spec_bind (push_u32_le_spec wLw o3 (by omega))
      intro o4 ⟨ho4, hlen4⟩
      apply WP.spec_bind (emit_binop_t0_a0_spec op o4 hop (by omega))
      rintro ⟨rop, o5⟩ ⟨oi, hrop, hcompO, ho5, hlen5⟩
      change spec (ok (rop, o5, br2)) _
      rw [spec_ok]
      have htempEq : u32ToUInt32 tempOff = UInt32.ofNat ((totalLocals.val + tempDepth.val) * 4) := by
        apply u32ToUInt32_eq_of_val; rw [htempOff, hslot]
        change (totalLocals.val + tempDepth.val) * 4 = ((totalLocals.val + tempDepth.val) * 4) % 4294967296
        exact (Nat.mod_eq_of_lt (by omega)).symm
      refine ⟨li ++ [.sw regSp regA0 (UInt32.ofNat ((totalLocals.val + tempDepth.val) * 4))] ++ ri ++
              [.lw regT0 regSp (UInt32.ofNat ((totalLocals.val + tempDepth.val) * 4))] ++ oi,
              hrop, by simp only [toIRExpr, compileExpr, hcompL, hcompO]; rw [← hd1]; simp only [hcompR]; rfl,
              ?_, by simp only [toIRExpr, exprInstrCount]; omega, ?_,
              by simp only [toIRExpr, ifCount]; omega⟩
      · rw [ho5, ho4, ho3, ho2, ho1, hwLw, hwSw, htempEq,
            const_reg_a0, const_reg_sp, const_reg_t0, const_f3_word, const_op_store, const_op_load]
        simp only [encodeProgram_append, encodeProgram_cons, encodeProgram_nil,
                   List.append_nil, encodeInstr, List.append_assoc]
      · rw [hbr2, hbr1, hlen2, hlen1, hbrLen1]
        have hpc : out.val.length + exprInstrCount (toIRExpr l) * 4 + 4 =
                   out.val.length + (exprInstrCount (toIRExpr l) + 1) * 4 := by omega
        simp only [toIRExpr, collectBranchTrace, hpc, List.append_assoc]
  | IfElse c t e ihc iht ihe =>
      simp only [toIRExpr, ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hwfC, hwfT⟩, hwfE⟩
      simp only [toIRExpr, stackDepth, nodeCount, exprInstrCount, ifCount] at hst hnod houtBound hbrBound
      unfold emit_expr
      apply WP.spec_bind (ihc tempDepth out branches (by omega) (by omega) hwfC (by omega) (by omega))
      rintro ⟨rc, o1, br1⟩ ⟨ci, hrc, hcompC, ho1, hlen1, hbr1, hbrLen1⟩
      subst hrc
      simp only [lift, bind_ok]
      step as ⟨tIns, htIns⟩
      step as ⟨eIns, heIns⟩
      have hbt := exprInstrCount_bound (toIRExpr t)
      have hbe := exprInstrCount_bound (toIRExpr e)
      have htInsVal : tIns.val = exprInstrCount (toIRExpr t) := by
        rw [u32_max_eq] at htIns; unfold rv32iMaxExprNodes at hnod; omega
      have heInsVal : eIns.val = exprInstrCount (toIRExpr e) := by
        rw [u32_max_eq] at heIns; unfold rv32iMaxExprNodes at hnod; omega
      have htAddBound : tIns.val + 2 ≤ U32.max := by rw [u32_max_eq]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨tPlus2, htPlus2⟩
      have helseRelBound : tPlus2.val * 4 ≤ U32.max := by rw [u32_max_eq]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨elseRel, helseRel⟩
      have heAddBound : eIns.val + 1 ≤ U32.max := by rw [u32_max_eq]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨ePlus1, hePlus1⟩
      have hjoinRelBound : ePlus1.val * 4 ≤ U32.max := by rw [u32_max_eq]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨joinRel, hjoinRel⟩
      have hbeqPcVal : (UScalar.cast .U32 (alloc.vec.Vec.len o1)).val = o1.val.length := by
        have h1 : (alloc.vec.Vec.len o1).val = o1.val.length := by simp
        have hbits : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
        simp only [UScalar.cast_val_eq, h1, hbits]; exact Nat.mod_eq_of_lt (by omega)
      have helsePcBound : (UScalar.cast .U32 (alloc.vec.Vec.len o1)).val + elseRel.val ≤ U32.max := by
        rw [u32_max_eq, hbeqPcVal]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨elsePc, helsePc⟩
      have heBytesBound : eIns.val * 4 ≤ U32.max := by rw [u32_max_eq]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨eBytes, heBytes⟩
      have hjoinPcBound : elsePc.val + eBytes.val ≤ U32.max := by
        rw [u32_max_eq, helsePc, hbeqPcVal, helseRel, htPlus2, heBytes]; unfold rv32iMaxExprNodes at hnod; omega
      step as ⟨joinPc, hjoinPc⟩
      have hifIdxVal : (UScalar.cast .U32 (alloc.vec.Vec.len br1)).val = br1.val.length := by
        have h1 : (alloc.vec.Vec.len br1).val = br1.val.length := by simp
        have hbits : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
        simp only [UScalar.cast_val_eq, h1, hbits]; exact Nat.mod_eq_of_lt (by omega)
      have hbrPushCap : br1.val.length < Usize.max := by omega
      step as ⟨br2, hbr2⟩
      step as ⟨wBeq, hwBeq⟩
      apply WP.spec_bind (push_u32_le_spec wBeq o1 (by omega))
      intro o2 ⟨ho2, hlen2⟩
      have hbr2Len : br2.val.length = br1.val.length + 1 := by simp [hbr2]
      apply WP.spec_bind (iht tempDepth o2 br2 (by omega) (by omega) hwfT (by omega) (by omega))
      rintro ⟨rt, o3, br3⟩ ⟨ti, hrt, hcompT, ho3, hlen3, hbr3, hbrLen3⟩
      subst hrt
      step as ⟨wJal, hwJal⟩
      apply WP.spec_bind (push_u32_le_spec wJal o3 (by omega))
      intro o4 ⟨ho4, hlen4⟩
      apply WP.spec_mono (ihe tempDepth o4 br3 (by omega) (by omega) hwfE (by omega) (by omega))
      rintro ⟨re, o5, br4⟩ ⟨ei, hre, hcompE, ho5, hlen5, hbr4, hbrLen4⟩
      have helseRelEq : u32ToUInt32 elseRel = UInt32.ofNat ((exprInstrCount (toIRExpr t) + 2) * 4) := by
        apply u32ToUInt32_eq_of_val; rw [helseRel, htPlus2, htInsVal]
        change (exprInstrCount (toIRExpr t) + 2) * 4 = ((exprInstrCount (toIRExpr t) + 2) * 4) % 4294967296
        unfold rv32iMaxExprNodes at hnod; exact (Nat.mod_eq_of_lt (by omega)).symm
      have hjoinRelEq : u32ToUInt32 joinRel = UInt32.ofNat ((exprInstrCount (toIRExpr e) + 1) * 4) := by
        apply u32ToUInt32_eq_of_val; rw [hjoinRel, hePlus1, heInsVal]
        change (exprInstrCount (toIRExpr e) + 1) * 4 = ((exprInstrCount (toIRExpr e) + 1) * 4) % 4294967296
        unfold rv32iMaxExprNodes at hnod; exact (Nat.mod_eq_of_lt (by omega)).symm
      refine ⟨ci ++ [.beq regA0 regZero (UInt32.ofNat ((exprInstrCount (toIRExpr t) + 2) * 4))] ++ ti ++
              [.jal regZero (UInt32.ofNat ((exprInstrCount (toIRExpr e) + 1) * 4))] ++ ei,
              hre, by simp only [toIRExpr, compileExpr, hcompC, hcompT, hcompE]; rfl, ?_,
              by simp only [toIRExpr, exprInstrCount]; omega, ?_,
              by simp only [toIRExpr, ifCount]; omega⟩
      · rw [ho5, ho4, ho3, ho2, ho1, hwJal, hwBeq, helseRelEq, hjoinRelEq,
            const_reg_zero, const_reg_a0, const_f3_beq, const_op_branch, const_op_jal]
        simp only [encodeProgram_append, encodeProgram_cons, encodeProgram_nil,
                   List.append_nil, encodeInstr, List.append_assoc]
      · have ho2Eq : o2.val.length = out.val.length + exprInstrCount (toIRExpr c) * 4 + 4 := by omega
        have hbr2Eq : br2.val.length = branches.val.length + ifCount (toIRExpr c) + 1 := by omega
        have ho4Eq : o4.val.length = out.val.length + exprInstrCount (toIRExpr c) * 4 + (exprInstrCount (toIRExpr t) + 2) * 4 := by omega
        have hbr3Eq : br3.val.length = branches.val.length + ifCount (toIRExpr c) + 1 + ifCount (toIRExpr t) := by omega
        have hentry : toBranchTraceEntry
            { if_index := UScalar.cast .U32 (alloc.vec.Vec.len br1),
              beq_pc_offset := UScalar.cast .U32 (alloc.vec.Vec.len o1),
              else_pc_offset := elsePc,
              join_pc_offset := joinPc } =
            { ifIndex := branches.val.length + ifCount (toIRExpr c),
              beqPcOffset := out.val.length + exprInstrCount (toIRExpr c) * 4,
              elsePcOffset := out.val.length + exprInstrCount (toIRExpr c) * 4 + (exprInstrCount (toIRExpr t) + 2) * 4,
              joinPcOffset := out.val.length + exprInstrCount (toIRExpr c) * 4 +
                              (exprInstrCount (toIRExpr t) + 2) * 4 + exprInstrCount (toIRExpr e) * 4 } := by
          unfold toBranchTraceEntry; dsimp only
          rw [hjoinPc, helsePc, hifIdxVal, hbeqPcVal, helseRel, htPlus2, htInsVal, heBytes, heInsVal, hlen1, hbrLen1]
        rw [hbr4, hbr3, hbr2Eq, hbr2, toBranchTraceList_append, hbr1]
        simp only [toBranchTraceList, List.map_cons, List.map_nil, hentry, ho2Eq, ho4Eq, hbr3Eq,
                   toIRExpr, collectBranchTrace, List.append_assoc]
  | Unsupported _ =>
      simp [toIRExpr, ExprWellFormed, exprWellFormedB] at hwf

/-! ### Part 4: Frame Computation, Prologue, Epilogue, and Full Compiler Refinement -/

theorem compute_frame_bytes_spec (totalLocals maxStack : Std.U32)
    (ht : totalLocals.val ≤ 20) (hs : maxStack.val ≤ 64) :
    compute_frame_bytes totalLocals maxStack ⦃ fb =>
      fb.val = computeFrameBytes totalLocals.val maxStack.val ⦄ := by
  unfold compute_frame_bytes computeFrameBytes
  have h1 : totalLocals.val + maxStack.val ≤ U32.max := by rw [u32_max_eq]; omega
  step as ⟨slots, hslots⟩
  have h2 : slots.val * 4 ≤ U32.max := by rw [u32_max_eq]; omega
  step as ⟨raw, hraw⟩
  have h3 : raw.val + 15 ≤ U32.max := by rw [u32_max_eq]; omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have h4 : i1.val * 16 ≤ U32.max := by rw [u32_max_eq]; omega
  step as ⟨res, hres⟩
  omega

theorem emit_param_stores_spec (paramCount : Std.U32) (out : alloc.vec.Vec Std.U8)
    (hp : paramCount.val ≤ 4)
    (hcap : out.val.length + 16 ≤ Usize.max) :
    emit_param_stores paramCount out ⦃ out' =>
      bytesToList out'.val = bytesToList out.val ++ encodeProgram (compileParamStores paramCount.val) ∧
      out'.val.length = out.val.length + paramCount.val * 4 ⦄ := by
  unfold emit_param_stores compileParamStores
  have hstep1 :
      (if paramCount ≥ 1#u32 then do
        let i ← encode_s 0#u32 REG_A0 REG_SP F3_WORD OP_STORE
        push_u32_le i out
       else ok out) ⦃ o1 =>
        bytesToList o1.val = bytesToList out.val ++ encodeProgram (if paramCount.val ≥ 1 then [.sw regSp regA0 0] else []) ∧
        o1.val.length = out.val.length + (if paramCount.val ≥ 1 then 4 else 0) ⦄ := by
    split
    · rename_i hge
      have hge' : paramCount.val ≥ 1 := by scalar_tac
      step as ⟨w, hw⟩
      apply WP.spec_mono (push_u32_le_spec w out (by omega))
      intro o1 ⟨ho1, hl1⟩
      refine ⟨?_, by simp [hge', hl1]⟩
      rw [ho1, hw, const_reg_a0, const_reg_sp, const_f3_word, const_op_store]
      simp [hge', encodeProgram, encodeInstr]; rfl
    · rename_i hlt
      have hlt' : ¬(paramCount.val ≥ 1) := by scalar_tac
      simp [hlt', encodeProgram]
  apply WP.spec_bind hstep1; intro o1 ⟨ho1, hl1⟩
  have hstep2 :
      (if paramCount ≥ 2#u32 then do
        let i ← encode_s 4#u32 REG_A1 REG_SP F3_WORD OP_STORE
        push_u32_le i o1
       else ok o1) ⦃ o2 =>
        bytesToList o2.val = bytesToList o1.val ++ encodeProgram (if paramCount.val ≥ 2 then [.sw regSp regA1 4] else []) ∧
        o2.val.length = o1.val.length + (if paramCount.val ≥ 2 then 4 else 0) ⦄ := by
    split
    · rename_i hge
      have hge' : paramCount.val ≥ 2 := by scalar_tac
      step as ⟨w, hw⟩
      apply WP.spec_mono (push_u32_le_spec w o1 (by split at hl1 <;> omega))
      intro o2 ⟨ho2, hl2⟩
      refine ⟨?_, by simp [hge', hl2]⟩
      rw [ho2, hw, const_reg_a1, const_reg_sp, const_f3_word, const_op_store]
      simp [hge', encodeProgram, encodeInstr]; rfl
    · rename_i hlt
      have hlt' : ¬(paramCount.val ≥ 2) := by scalar_tac
      simp [hlt', encodeProgram]
  apply WP.spec_bind hstep2; intro o2 ⟨ho2, hl2⟩
  have hstep3 :
      (if paramCount ≥ 3#u32 then do
        let i ← encode_s 8#u32 REG_A2 REG_SP F3_WORD OP_STORE
        push_u32_le i o2
       else ok o2) ⦃ o3 =>
        bytesToList o3.val = bytesToList o2.val ++ encodeProgram (if paramCount.val ≥ 3 then [.sw regSp regA2 8] else []) ∧
        o3.val.length = o2.val.length + (if paramCount.val ≥ 3 then 4 else 0) ⦄ := by
    split
    · rename_i hge
      have hge' : paramCount.val ≥ 3 := by scalar_tac
      step as ⟨w, hw⟩
      apply WP.spec_mono (push_u32_le_spec w o2 (by split at hl1 <;> split at hl2 <;> omega))
      intro o3 ⟨ho3, hl3⟩
      refine ⟨?_, by simp [hge', hl3]⟩
      rw [ho3, hw, const_reg_a2, const_reg_sp, const_f3_word, const_op_store]
      simp [hge', encodeProgram, encodeInstr]; rfl
    · rename_i hlt
      have hlt' : ¬(paramCount.val ≥ 3) := by scalar_tac
      simp [hlt', encodeProgram]
  apply WP.spec_bind hstep3; intro o3 ⟨ho3, hl3⟩
  have hstep4 :
      (if paramCount ≥ 4#u32 then do
        let i ← encode_s 12#u32 REG_A3 REG_SP F3_WORD OP_STORE
        push_u32_le i o3
       else ok o3) ⦃ o4 =>
        bytesToList o4.val = bytesToList o3.val ++ encodeProgram (if paramCount.val ≥ 4 then [.sw regSp regA3 12] else []) ∧
        o4.val.length = o3.val.length + (if paramCount.val ≥ 4 then 4 else 0) ⦄ := by
    split
    · rename_i hge
      have hge' : paramCount.val ≥ 4 := by scalar_tac
      step as ⟨w, hw⟩
      apply WP.spec_mono (push_u32_le_spec w o3 (by split at hl1 <;> split at hl2 <;> split at hl3 <;> omega))
      intro o4 ⟨ho4, hl4⟩
      refine ⟨?_, by simp [hge', hl4]⟩
      rw [ho4, hw, const_reg_a3, const_reg_sp, const_f3_word, const_op_store]
      simp [hge', encodeProgram, encodeInstr]; rfl
    · rename_i hlt
      have hlt' : ¬(paramCount.val ≥ 4) := by scalar_tac
      simp [hlt', encodeProgram]
  apply WP.spec_mono hstep4; intro o4 ⟨ho4, hl4⟩
  refine ⟨?_, ?_⟩
  · rw [ho4, ho3, ho2, ho1]
    simp only [encodeProgram_append, List.append_assoc]
  · split at hl1 <;> split at hl2 <;> split at hl3 <;> split at hl4 <;> omega

private theorem emit_extra_local_zeros_loop_spec
    (paramCount localCount : Std.U32) (out : alloc.vec.Vec Std.U8) (j : Std.U32)
    (hp : paramCount.val ≤ 4) (hl : localCount.val ≤ 16) (hj : j.val ≤ localCount.val)
    (hcap : out.val.length + (localCount.val - j.val) * 4 ≤ 256) :
    emit_extra_local_zeros_loop paramCount localCount out j ⦃ out' =>
      bytesToList out'.val =
        bytesToList out.val ++ encodeProgram (compileExtraLocalZerosAux paramCount.val j.val (localCount.val - j.val)) ∧
      out'.val.length = out.val.length + (localCount.val - j.val) * 4 ⦄ := by
  have husize : 4294967295 ≤ Usize.max := usize_max_ge_u32_max
  unfold emit_extra_local_zeros_loop
  apply loop.spec_decr_nat
    (measure := fun (_, j') => localCount.val - j'.val)
    (inv := fun (o', j') =>
      j'.val ≤ localCount.val ∧
      o'.val.length + (localCount.val - j'.val) * 4 = out.val.length + (localCount.val - j.val) * 4 ∧
      bytesToList o'.val ++ encodeProgram (compileExtraLocalZerosAux paramCount.val j'.val (localCount.val - j'.val)) =
      bytesToList out.val ++ encodeProgram (compileExtraLocalZerosAux paramCount.val j.val (localCount.val - j.val)))
  · rintro ⟨o', j'⟩ ⟨hj', hlen', hinv⟩
    dsimp only
    unfold emit_extra_local_zeros_loop.body
    split
    · rename_i hlt
      have hltV : j'.val < localCount.val := hlt
      have hsumB : paramCount.val + j'.val ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨idx, hidx⟩
      have hoffB : idx.val * 4 ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨off, hoff⟩
      step as ⟨w, hw⟩
      apply WP.spec_bind (push_u32_le_spec w o' (by omega))
      intro o1 ⟨ho1, hl1⟩
      have hj1B : j'.val + 1 ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hdiff : localCount.val - j'.val = (localCount.val - j1.val) + 1 := by omega
      have hstepAux :
          compileExtraLocalZerosAux paramCount.val j'.val (localCount.val - j'.val) =
          [.sw regSp regZero (UInt32.ofNat ((paramCount.val + j'.val) * 4))] ++
          compileExtraLocalZerosAux paramCount.val j1.val (localCount.val - j1.val) := by
        rw [hdiff]; simp [compileExtraLocalZerosAux, hj1]
      have hoffEq : u32ToUInt32 off = UInt32.ofNat ((paramCount.val + j'.val) * 4) := by
        apply u32ToUInt32_eq_of_val; rw [hoff, hidx]
        change (paramCount.val + j'.val) * 4 = ((paramCount.val + j'.val) * 4) % 4294967296
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [ho1, hw, hoffEq, const_reg_zero, const_reg_sp, const_f3_word, const_op_store]
      rw [← hinv, hstepAux, encodeProgram_append]
      simp only [encodeProgram, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                 encodeInstr, List.append_assoc]
    · rename_i hge
      have hgeV : ¬(j'.val < localCount.val) := hge
      have heq : localCount.val - j'.val = 0 := by omega
      simp only [spec_ok]
      rw [heq, compileExtraLocalZerosAux] at hinv
      simp only [encodeProgram, List.flatMap_nil, List.append_nil] at hinv
      exact ⟨hinv, by omega⟩
  · exact ⟨hj, rfl, rfl⟩

theorem compile_module_spec (m : magnetite_ir.Module) :
    compile_module m ⦃ r =>
      match r with
      | .Ok compiled =>
          SupportedRv32iModule (toIRModule m) ∧
          ∃ spec, compileToRv32i (toIRModule m) = some spec ∧
            bytesToList compiled.code_bytes.val = spec.codeBytes ∧
            compiled.frame_bytes.val = spec.frameBytes ∧
            toBranchTraceList compiled.branch_table.val = spec.branchTable
      | .Err _ => ¬ SupportedRv32iModule (toIRModule m) ⦄ := by
  have husize : 4294967295 ≤ Usize.max := usize_max_ge_u32_max
  unfold compile_module
  step as ⟨rv, hrv⟩
  cases rv with
  | Err err =>
      simp only [spec_ok]
      intro hsupp; exact hrv.mpr hsupp
  | Ok _ =>
      have hsupp : SupportedRv32iModule (toIRModule m) := hrv.mp trivial
      rcases hsupp with ⟨hver, hfeat, fSpec, hfSpec, hsfSpec⟩
      have hlen1 : m.functions.val.length = 1 := by
        have := congrArg List.length hfSpec; simp [toIRModule] at this; exact this
      step as ⟨func, hfuncGet⟩
      have hflist : m.functions.val = [func] := by
        cases h : m.functions.val with
        | nil => simp [h] at hlen1
        | cons f0 rest =>
            cases rest with
            | cons _ _ => simp [h] at hlen1
            | nil =>
                have : func = f0 := by simpa [h] using hfuncGet
                subst this; rfl
      have hfEq : toIRFunction func = fSpec := by
        simp only [toIRModule, hflist, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfSpec
        exact hfSpec
      rw [← hfEq] at hsfSpec
      rcases hsfSpec with ⟨hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
      simp only [toIRFunction, maxParams, maxExtraLocals, maxStackDepth, maxControlDepth] at hname hpar hloc hres hwf hnod hstk hctl
      have htlB : func.param_count.val + func.local_count.val ≤ U32.max := by rw [u32_max_eq]; omega
      step as ⟨totalLocals, htl⟩
      apply WP.spec_bind (expr_stack_depth_spec func.body _ hwf)
      intro maxStack hms
      have hmsVal : maxStack.val = stackDepth (toIRExpr func.body) := by
        rw [u32_max_eq] at hms; omega
      apply WP.spec_bind (compute_frame_bytes_spec totalLocals maxStack (by omega) (by omega))
      intro fb hfb
      have hfbProps := computeFrameBytes_props totalLocals.val maxStack.val (by omega) (by omega)
      simp only [lift, bind_ok]
      step as ⟨wPro0, hwPro0⟩
      apply WP.spec_bind (push_u32_le_spec wPro0 (alloc.vec.Vec.new Std.U8) (by simp; omega))
      intro o0 ⟨ho0, hl0⟩
      apply WP.spec_bind (emit_param_stores_spec func.param_count o0 hpar (by simp at hl0; omega))
      intro o1 ⟨ho1, hl1⟩
      unfold emit_extra_local_zeros
      apply WP.spec_bind (emit_extra_local_zeros_loop_spec func.param_count func.local_count o1 0#u32
          hpar hloc (by simp) (by simp at hl0 hl1 ⊢; omega))
      intro o2 ⟨ho2, hl2⟩
      have hbodyBound := exprInstrCount_bound (toIRExpr func.body)
      have ho2Len : o2.val.length = (1 + func.param_count.val + func.local_count.val) * 4 := by
        simp at hl0 hl1 hl2; omega
      have hbodyOutCap : o2.val.length + exprInstrCount (toIRExpr func.body) * 4 ≤ 4096 := by
        unfold rv32iMaxExprNodes at hnod; omega
      have hbodyBrCap : (alloc.vec.Vec.new magnetite_ir.magnetite_rv32i_core.BranchTraceEntry).val.length +
          ifCount (toIRExpr func.body) ≤ 256 := by
        have := ifCount_le_nodeCount (toIRExpr func.body)
        unfold rv32iMaxExprNodes at hnod; simp; omega
      apply WP.spec_bind (emit_expr_spec func.body totalLocals 0#u32 o2
          (alloc.vec.Vec.new magnetite_ir.magnetite_rv32i_core.BranchTraceEntry)
          (by omega) (by simp; omega) hnod (by simpa [htl] using hwf) hbodyOutCap hbodyBrCap)
      rintro ⟨rBody, o3, branches⟩ ⟨bi, hrBody, hcompBody, ho3, hl3, hbr, hbrLen⟩
      subst hrBody
      step as ⟨wEpi0, hwEpi0⟩
      apply WP.spec_bind (push_u32_le_spec wEpi0 o3 (by omega))
      intro o4 ⟨ho4, hl4⟩
      step as ⟨wEpi1, hwEpi1⟩
      apply WP.spec_bind (push_u32_le_spec wEpi1 o4 (by omega))
      intro o5 ⟨ho5, hl5⟩
      simp only [spec_ok]
      have hsuppFull : SupportedRv32iModule (toIRModule m) :=
        ⟨hver, hfeat, toIRFunction func, by simp [toIRModule, hflist],
         hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
      have hcompBody' : compileExpr (func.param_count.val + func.local_count.val) 0 (toIRExpr func.body) = some bi := by
        simpa [htl] using hcompBody
      let fbNat := computeFrameBytes (func.param_count.val + func.local_count.val) (stackDepth (toIRExpr func.body))
      have hfbEq : fb.val = fbNat := by simp only [fbNat, hfb, htl, hmsVal]
      let pro := compilePrologue func.param_count.val func.local_count.val fbNat
      let epi := compileEpilogue fbNat
      have hcompSpec : compileToRv32i (toIRModule m) =
          some { instrs := pro ++ bi ++ epi
                 codeBytes := encodeProgram (pro ++ bi ++ epi)
                 frameBytes := fbNat
                 branchTable := collectBranchTrace (toIRExpr func.body) (pro.length * 4) 0 } := by
        unfold compileToRv32i
        have hver' : m.version.val = miniIRVersion := hver
        have hfeat' : m.feature_flags.val = 0 := hfeat
        have hnameB : isValidExportName (bytesToList func.name.val) = true := hname
        have hwfB : exprWellFormedB (func.param_count.val + func.local_count.val) (toIRExpr func.body) = true := hwf
        simp only [toIRModule, toIRFunction, hver', hfeat', hflist, List.map_cons, List.map_nil,
                   bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnameB, Bool.not_true,
                   show ¬(func.param_count.val > maxParams) by unfold maxParams; omega,
                   show ¬(func.local_count.val > maxExtraLocals) by unfold maxExtraLocals; omega,
                   hres, hwfB,
                   show ¬(nodeCount (toIRExpr func.body) > rv32iMaxExprNodes) by omega,
                   show ¬(stackDepth (toIRExpr func.body) > maxStackDepth) by unfold maxStackDepth; omega,
                   show ¬(controlDepth (toIRExpr func.body) > maxControlDepth) by unfold maxControlDepth; omega,
                   hcompBody']
        rfl
      refine ⟨hsuppFull, _, hcompSpec, ?_, hfbEq, ?_⟩
      · -- Byte-for-byte code_bytes equality
        have hfbU32 : u32ToUInt32 fb = UInt32.ofNat fbNat := by
          apply u32ToUInt32_eq_of_val; rw [hfbEq]
          change fbNat = fbNat % 4294967296
          have : fbNat ≤ 336 := by simpa [fbNat, htl, hmsVal] using hfbProps.2.2
          exact (Nat.mod_eq_of_lt (by omega)).symm
        have hnegEq : u32ToUInt32 (core.num.U32.wrapping_sub 0#u32 fb) = 0 - UInt32.ofNat fbNat := by
          rw [u32_wrapping_sub_toUInt32, hfbU32]; rfl
        have hpro0Eq : u32ToUInt32 wPro0 = encodeInstr (.addi regSp regSp ((0 - UInt32.ofNat fbNat) &&& 0xFFF)) := by
          rw [hwPro0, hnegEq, const_reg_sp, const_f3_add_sub, const_op_imm]
          simp only [encodeInstr, encodeI_mask12]
        have hepi0Eq : u32ToUInt32 wEpi0 = encodeInstr (.addi regSp regSp (UInt32.ofNat fbNat)) := by
          rw [hwEpi0, hfbU32, const_reg_sp, const_f3_add_sub, const_op_imm]; rfl
        have hepi1Eq : u32ToUInt32 wEpi1 = encodeInstr (.jalr regZero regRa 0) := by
          rw [hwEpi1, const_reg_ra, const_f3_jalr, const_reg_zero, const_op_jalr]; rfl
        have hnewU8 : (alloc.vec.Vec.new Std.U8).val = [] := by simp
        have hzl : func.local_count.val - (0#u32).val = func.local_count.val := by simp
        have hzero : (0#u32).val = 0 := rfl
        rw [ho5, ho4, ho3, ho2, ho1, ho0, hpro0Eq, hepi0Eq, hepi1Eq, hnewU8, hzl, hzero]
        simp only [pro, epi, compilePrologue, compileEpilogue, compileExtraLocalZeros,
                   encodeProgram_append, encodeProgram_cons, encodeProgram_nil,
                   bytesToList, List.map_nil, List.nil_append, List.append_nil, List.append_assoc]
      · -- Exact DAL-A branch_table equality
        have hproLen : pro.length = 1 + func.param_count.val + func.local_count.val :=
          compilePrologue_length func.param_count.val func.local_count.val fbNat hpar
        have hnewBr : (alloc.vec.Vec.new magnetite_ir.magnetite_rv32i_core.BranchTraceEntry).val = [] := by simp
        rw [hbr, hnewBr]
        simp only [ho2Len, ← hproLen, toBranchTraceList, List.map_nil, List.nil_append]
        rfl

/--
  Implementation Refinement Theorem for `magnetite_rv32i_core::compile_module_with_config`:
  Binds explicit configuration validation, supported-domain completeness, unsupported-input
  rejection, panic-freedom, exact byte-for-byte `.text` agreement, exact `frame_bytes`,
  and exact DAL-A `branch_table` agreement with `compileToRv32i`.
-/
theorem compile_module_with_config_spec
    (m : magnetite_ir.Module) (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) :
    compile_module_with_config m cfg ⦃ r =>
      match r with
      | .Ok compiled =>
          ValidRv32iConfig (toRv32iConfig cfg) ∧
          SupportedRv32iModule (toIRModule m) ∧
          ∃ spec, compileToRv32i (toIRModule m) = some spec ∧
            bytesToList compiled.code_bytes.val = spec.codeBytes ∧
            compiled.frame_bytes.val = spec.frameBytes ∧
            toBranchTraceList compiled.branch_table.val = spec.branchTable
      | .Err _ =>
          ¬ (ValidRv32iConfig (toRv32iConfig cfg) ∧ SupportedRv32iModule (toIRModule m)) ⦄ := by
  unfold compile_module_with_config
  step as ⟨bcfg, hbcfg⟩
  split
  · rename_i hok
    have hcfg : ValidRv32iConfig (toRv32iConfig cfg) := hbcfg.mp hok
    apply WP.spec_mono (compile_module_spec m)
    intro r hr
    cases r with
    | Ok compiled => exact ⟨hcfg, hr.1, hr.2⟩
    | Err _ => intro ⟨_, hsupp⟩; exact hr hsupp
  · rename_i hbad
    simp only [spec_ok]
    intro ⟨hcfg, _⟩
    exact hbad (hbcfg.mpr hcfg)

end Magnetite.Proofs.Rv32iRefinement
