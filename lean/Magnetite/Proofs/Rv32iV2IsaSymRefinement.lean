import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.Rv32i.Syntax
import Magnetite.Rv32i.Encode
import Magnetite.Rv32i.Semantics
import Magnetite.Rv32i.V2ValidatorSpec
import Magnetite.Proofs.Rv32iV2SymAlg
import Magnetite.Proofs.V2EvalRefinement

/-!
# Gate 2 Aeneas Refinement — Part 1: RV32I ISA, Symbolic 32-bit Arena, and IR Block Lowering

Connects the Charon+Aeneas-extracted Rust implementations in `Magnetite.Extracted.MagnetiteV2Core` for:
1. `magnetite_v2_validator::rv32i_isa` (sign extension, register predicates, encoder, strict decoder,
   raw byte-slice decoder);
2. `magnetite_v2_validator::rv32i_val` symbolic 32-bit arena (`intern32`, `c32`, `eval_rv_alu`,
   `plan_op32`, `mk_op32` via `fixpoint_induct` + `ok_imp_admissible`);
3. `magnetite_v2_validator::rv32i_val` IR block lowering (`mask_sym32`, `sext_sym32`,
   `shift_mask_sym32`, `lower_binop_sym64`, `lower_binop_sym`, `lower_cast_sym`,
   `ir_lower_load`, `ir_lower_one_instr`, `ir_lower_instrs_at`, `lower_ir_block_sym`)

directly to the pure Lean 4 specifications in `Magnetite.Rv32i.{Syntax,Encode,Semantics,V2ValidatorSpec}`.
Standard Lean axioms only (no `sorry`, no `admit`, no `bv_decide`).
-/

namespace Magnetite.Proofs.Rv32iV2IsaSymRefinement

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Proofs.Rv32iV2SymAlg
open Magnetite.Proofs.V2EvalRefinement

/-! ## 1. Type Aliases & AST Bridges -/

abbrev RInstr      := magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr
abbrev RValLoc     := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ValLoc
abbrev RBlockPlan  := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Rv32iBlockPlan
abbrev RFuncPlan   := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Rv32iFuncPlan
abbrev RPlan       := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Rv32iPlan
abbrev RAluOp      := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.RvAluOp
abbrev RSym32      := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32
abbrev RSymArena   := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32Arena
abbrev ROp32Plan   := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan
abbrev RMachEff    := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.MachEffect
abbrev RSymMach    := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.SymMachState
abbrev RIrLower    := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.IrLowerState
abbrev RIrBlockSym := magnetite_ir_v2.magnetite_v2_validator.rv32i_val.IrBlockSym

def u8sToNatList (xs : List Std.U8) : List Nat := xs.map (fun x => x.val)
def u32PairsToNat (xs : List (Std.U32 × Std.U32)) : List (Nat × Nat) :=
  xs.map (fun (a, b) => (a.val, b.val))

def liftRv32iInstr : RInstr → Instr
  | .Add rd rs1 rs2      => .add rd.val rs1.val rs2.val
  | .Sub rd rs1 rs2      => .sub rd.val rs1.val rs2.val
  | .Sll rd rs1 rs2      => .sll rd.val rs1.val rs2.val
  | .Slt rd rs1 rs2      => .slt rd.val rs1.val rs2.val
  | .Sltu rd rs1 rs2     => .sltu rd.val rs1.val rs2.val
  | .Xor rd rs1 rs2      => .xor rd.val rs1.val rs2.val
  | .Srl rd rs1 rs2      => .srl rd.val rs1.val rs2.val
  | .Sra rd rs1 rs2      => .sra rd.val rs1.val rs2.val
  | .Or rd rs1 rs2       => .or rd.val rs1.val rs2.val
  | .And rd rs1 rs2      => .and rd.val rs1.val rs2.val
  | .Addi rd rs1 imm     => .addi rd.val rs1.val (u32ToUInt32 imm)
  | .Slti rd rs1 imm     => .slti rd.val rs1.val (u32ToUInt32 imm)
  | .Sltiu rd rs1 imm    => .sltiu rd.val rs1.val (u32ToUInt32 imm)
  | .Xori rd rs1 imm     => .xori rd.val rs1.val (u32ToUInt32 imm)
  | .Ori rd rs1 imm      => .ori rd.val rs1.val (u32ToUInt32 imm)
  | .Andi rd rs1 imm     => .andi rd.val rs1.val (u32ToUInt32 imm)
  | .Slli rd rs1 shamt   => .slli rd.val rs1.val shamt.val
  | .Srli rd rs1 shamt   => .srli rd.val rs1.val shamt.val
  | .Srai rd rs1 shamt   => .srai rd.val rs1.val shamt.val
  | .Lb rd rs1 imm       => .lb rd.val rs1.val (u32ToUInt32 imm)
  | .Lh rd rs1 imm       => .lh rd.val rs1.val (u32ToUInt32 imm)
  | .Lw rd rs1 imm       => .lw rd.val rs1.val (u32ToUInt32 imm)
  | .Lbu rd rs1 imm      => .lbu rd.val rs1.val (u32ToUInt32 imm)
  | .Lhu rd rs1 imm      => .lhu rd.val rs1.val (u32ToUInt32 imm)
  | .Jalr rd rs1 imm     => .jalr rd.val rs1.val (u32ToUInt32 imm)
  | .Sb rs1 rs2 imm      => .sb rs1.val rs2.val (u32ToUInt32 imm)
  | .Sh rs1 rs2 imm      => .sh rs1.val rs2.val (u32ToUInt32 imm)
  | .Sw rs1 rs2 imm      => .sw rs1.val rs2.val (u32ToUInt32 imm)
  | .Beq rs1 rs2 imm     => .beq rs1.val rs2.val (u32ToUInt32 imm)
  | .Bne rs1 rs2 imm     => .bne rs1.val rs2.val (u32ToUInt32 imm)
  | .Blt rs1 rs2 imm     => .blt rs1.val rs2.val (u32ToUInt32 imm)
  | .Bge rs1 rs2 imm     => .bge rs1.val rs2.val (u32ToUInt32 imm)
  | .Bltu rs1 rs2 imm    => .bltu rs1.val rs2.val (u32ToUInt32 imm)
  | .Bgeu rs1 rs2 imm    => .bgeu rs1.val rs2.val (u32ToUInt32 imm)
  | .Lui rd imm          => .lui rd.val (u32ToUInt32 imm)
  | .Auipc rd imm        => .auipc rd.val (u32ToUInt32 imm)
  | .Jal rd imm          => .jal rd.val (u32ToUInt32 imm)

def liftValLoc : RValLoc → ValLoc
  | .Reg32 r      => .reg32 r.val
  | .Spill32 s    => .spill32 s.val
  | .Reg64 rlo rh => .reg64 rlo.val rh.val
  | .Spill64 s    => .spill64 s.val

def liftRv32iBlockPlan (bp : RBlockPlan) : Rv32iBlockPlan :=
  { startIdx    := bp.start_idx.val
    endIdx      := bp.end_idx.val
    brIdx       := bp.br_idx.val
    elseStubIdx := bp.else_stub_idx.val
    paramLocs   := bp.param_locs.val.map liftValLoc }

def liftRv32iFuncPlan (fp : RFuncPlan) : Rv32iFuncPlan :=
  { entryIdx   := fp.entry_idx.val
    frameBytes := fp.frame_bytes.val
    spillSlots := fp.spill_slots.val
    savedRegs  := u8sToNatList fp.saved_regs.val
    blocks     := fp.blocks.val.map liftRv32iBlockPlan }

def liftRv32iPlan (p : RPlan) : Rv32iPlan :=
  { funcs := p.funcs.val.map liftRv32iFuncPlan }

def liftRvAluOp : RAluOp → RvAluOp
  | .Add  => .add
  | .Sub  => .sub
  | .And  => .and
  | .Or   => .or
  | .Xor  => .xor
  | .Sll  => .sll
  | .Srl  => .srl
  | .Sra  => .sra
  | .Slt  => .slt
  | .Sltu => .sltu

def liftSym32 : RSym32 → Sym32
  | .Const v      => .const (u32ToUInt32 v)
  | .ParamLo i    => .paramLo i.val
  | .ParamHi i    => .paramHi i.val
  | .EffLo i      => .effLo i.val
  | .EffHi i      => .effHi i.val
  | .MemBase      => .memBase
  | .Op op l r    => .op (liftRvAluOp op) l.val r.val

def liftMachEffect : RMachEff → MachEffect
  | .Load32 w s a   => .load32 (liftMemWidth w) s a.val
  | .Store32 w a v  => .store32 (liftMemWidth w) a.val v.val
  | .Call c args    => .call c.val (u32sToNatList args.val)

def liftOp32Plan : ROp32Plan → Op32Plan
  | .Existing id        => .existing id.val
  | .Const c            => .const (u32ToUInt32 c)
  | .ReassocMem mb o a  => .reassocMem mb.val o.val a.val
  | .ReassocConst x s   => .reassocConst x.val (u32ToUInt32 s)
  | .Node op l r        => .node (liftRvAluOp op) l.val r.val

def liftSym32Arena (a : RSymArena) : List Sym32 :=
  a.nodes.val.map liftSym32

def liftOptSymId (x : Std.U32) : Option Nat :=
  if x = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM then none else some x.val

def liftSymMachState (st : RSymMach) : SymMachState :=
  { regs    := st.regs.val.map liftOptSymId
    spills  := st.spills.val.map liftOptSymId
    effects := st.effects.val.map liftMachEffect }

def liftIrBlockSym (s : RIrBlockSym) : IrBlockSym :=
  { effects    := s.effects.val.map liftMachEffect
    retPair    := (s.ret_pair.1.val, s.ret_pair.2.val)
    edge1Pairs := u32PairsToNat s.edge1_pairs.val
    edge2Pairs := u32PairsToNat s.edge2_pairs.val
    condSym    := s.cond_sym.val }

/-! ## 2. Fixpoint Admissibility & Scalar Helpers -/

section FixpointAdmissible
unseal Result

theorem ok_imp_admissible {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun m : Result α => ∀ x, m = ok x → P x) := by
  intro c hc hAll x hEq
  exact hAll _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hEq) x rfl

theorem admissible_iff {α : Type} [Lean.Order.CCPO α] {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) (hP : Lean.Order.admissible P) : Lean.Order.admissible Q := by
  intro c hc hAll
  exact (h _).mp (hP c hc (fun x hx => (h x).mpr (hAll x hx)))

theorem admissible_eval {α β : Type} [Lean.Order.CCPO β] (a : α) {P : β → Prop}
    (hP : Lean.Order.admissible P) : Lean.Order.admissible (fun (f : α → β) => P (f a)) := by
  classical
  intro c hc hAll
  let ca : β → Prop := fun y => ∃ f, c f ∧ y = f a
  have hca : Lean.Order.chain ca := fun x y ⟨f, hf, hfx⟩ ⟨g, hg, hgy⟩ => by
    rcases hc f g hf hg with hfg | hgf
    · left; subst hfx hgy; exact hfg a
    · right; subst hfx hgy; exact hgf a
  have hUbC : ∀ f, c f → Lean.Order.PartialOrder.rel f (Lean.Order.CCPO.csup hc) :=
    (Lean.Order.CCPO.csup_spec hc (Lean.Order.CCPO.csup hc)).mp Lean.Order.PartialOrder.rel_refl
  have hUbCa : ∀ y, ca y → Lean.Order.PartialOrder.rel y (Lean.Order.CCPO.csup hca) :=
    (Lean.Order.CCPO.csup_spec hca (Lean.Order.CCPO.csup hca)).mp Lean.Order.PartialOrder.rel_refl
  have hEq : Lean.Order.CCPO.csup hc a = Lean.Order.CCPO.csup hca := by
    apply Lean.Order.PartialOrder.rel_antisymm
    · have h1 := (Lean.Order.CCPO.csup_spec hc (fun x => if x = a then Lean.Order.CCPO.csup hca else Lean.Order.CCPO.csup hc x)).mpr ?_
      · simpa using h1 a
      · intro f hf x
        by_cases hx : x = a
        · subst hx; simp only [↓reduceIte]; exact hUbCa (f x) ⟨f, hf, rfl⟩
        · simp only [hx, ↓reduceIte]; exact hUbC f hf x
    · exact (Lean.Order.CCPO.csup_spec hca (Lean.Order.CCPO.csup hc a)).mpr
        (fun y ⟨f, hf, hfy⟩ => by subst hfy; exact hUbC f hf a)
  rw [hEq]
  exact hP ca hca (fun y ⟨f, hf, hfy⟩ => by subst hfy; exact hAll f hf)

end FixpointAdmissible

theorem isize_val_eq_iff_v2 (a b : Std.Isize) : (a = b) ↔ (a.val = b.val) :=
  ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩

theorem u32ToUInt32_complement (x : Std.U32) :
    u32ToUInt32 (~~~ x) = ~~~ (u32ToUInt32 x) :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32, UScalar.bv_not])

theorem u32ToUInt32_wrapping_add (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32])

theorem u32ToUInt32_wrapping_sub (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_sub x y) = u32ToUInt32 x - u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32])

theorem u32ToUInt32_wrapping_mul (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_mul x y) = u32ToUInt32 x * u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32])

theorem u32ToUInt32_lt (x y : Std.U32) : u32ToUInt32 x < u32ToUInt32 y ↔ x.val < y.val := by
  rw [UInt32.lt_iff_toNat_lt, u32ToUInt32_toNat, u32ToUInt32_toNat]

private theorem uint32_ofNat_toNat (n : Nat) (hn : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem u32_ofNat_eq (x : Std.U32) : UInt32.ofNat x.val = u32ToUInt32 x :=
  u32_eq_of_toNat_eq (by
    rw [uint32_ofNat_toNat x.val x.hBounds, u32ToUInt32_toNat])

theorem u8_cast_u32_eq (x : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 x) = (u8ToUInt8 x).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  show (UScalar.cast .U32 x).bv = x.bv.setWidth 32
  exact UScalar.cast_bv_eq .U32 x

theorem u8_cast_u32_ofNat (x : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 x) = UInt32.ofNat x.val := by
  rw [u8_cast_u32_eq]
  apply u32_eq_of_toNat_eq
  have hx : x.val < 256 := x.hBounds
  rw [uint32_ofNat_toNat x.val (by omega)]
  change (x.bv.setWidth 32).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

theorem u8_cast_usize_val (x : Std.U8) : (UScalar.cast .Usize x).val = x.val := by
  have hx : x.val < 256 := x.hBounds
  have h1 : (UScalar.cast .Usize x).val = x.val % 2 ^ UScalarTy.Usize.numBits := by
    change (UScalar.cast .Usize x).bv.toNat = _
    rw [UScalar.cast_bv_eq .Usize x, BitVec.toNat_setWidth]; rfl
  have h32 : 32 ≤ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hpow : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by omega)
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

theorem u32_cast_u8_val {x : Std.U32} (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  have h1 : (UScalar.cast .U8 x).val = x.val % 256 := by
    change (UScalar.cast .U8 x).bv.toNat = _
    rw [UScalar.cast_bv_eq .U8 x, BitVec.toNat_setWidth]; rfl
  rw [h1]; exact Nat.mod_eq_of_lt h

theorem usize_cast_u8_val {x : Std.Usize} (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  have h1 : (UScalar.cast .U8 x).val = x.val % 256 := by
    change (UScalar.cast .U8 x).bv.toNat = _
    rw [UScalar.cast_bv_eq .U8 x, BitVec.toNat_setWidth]; rfl
  rw [h1]; exact Nat.mod_eq_of_lt h

theorem u32_shl_u32_eq {a res : Std.U32} {sh : Std.U32} (h : a <<< sh = ok res) :
    sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a <<< u32ToUInt32 sh := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i h32
    simp only [ok.injEq] at h; subst h
    refine ⟨h32, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    simp only [u32ToUInt32, UInt32.toBitVec_shiftLeft]
    have hm : sh.bv.toNat % 32 = sh.val := Nat.mod_eq_of_lt h32
    change a.bv.shiftLeft sh.val = a.bv <<< (sh.bv.toNat % 32)
    rw [hm]; rfl
  · simp at h

theorem u32_shr_u32_eq {a res : Std.U32} {sh : Std.U32} (h : a >>> sh = ok res) :
    sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a >>> u32ToUInt32 sh := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · rename_i h32
    simp only [ok.injEq] at h; subst h
    refine ⟨h32, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    simp only [u32ToUInt32, UInt32.toBitVec_shiftRight]
    have hm : sh.bv.toNat % 32 = sh.val := Nat.mod_eq_of_lt h32
    change a.bv.ushiftRight sh.val = a.bv >>> (sh.bv.toNat % 32)
    rw [hm]; rfl
  · simp at h

theorem u64_shr_32_eq {a res : Std.U64} (h : a >>> 32#i32 = ok res) :
    u64ToUInt64 res = u64ToUInt64 a >>> 32 := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight] at h
  split at h
  · split at h
    · simp only [ok.injEq] at h; subst h
      apply UInt64.eq_of_toBitVec_eq
      simp only [u64ToUInt64, UInt64.toBitVec_shiftRight]
      rfl
    · simp at h
  · simp at h

theorem u32_shl_i32_elim {a res : Std.U32} {sh : Std.I32} (h : a <<< sh = ok res) :
    0 ≤ sh.val ∧ sh.val.toNat < 32 ∧
    u32ToUInt32 res = u32ToUInt32 a <<< UInt32.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i hge
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have hlt' : sh.val.toNat < 32 := by simpa [IScalar.toNat] using hlt
      refine ⟨hge, hlt', ?_⟩
      apply UInt32.eq_of_toBitVec_eq
      simp only [u32ToUInt32, UInt32.toBitVec_shiftLeft]
      have hm : (UInt32.ofNat sh.val.toNat).toBitVec.toNat % 32 = sh.val.toNat := by
        change (UInt32.ofNat sh.val.toNat).toNat % 32 = sh.val.toNat
        rw [uint32_ofNat_toNat _ (by omega), Nat.mod_eq_of_lt hlt']
      change a.bv.shiftLeft sh.val.toNat = a.bv <<< ((UInt32.ofNat sh.val.toNat).toBitVec.toNat % 32)
      rw [hm]; rfl
    · simp at h
  · simp at h

theorem u32_shr_i32_elim {a res : Std.U32} {sh : Std.I32} (h : a >>> sh = ok res) :
    0 ≤ sh.val ∧ sh.val.toNat < 32 ∧
    u32ToUInt32 res = u32ToUInt32 a >>> UInt32.ofNat sh.val.toNat := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight] at h
  split at h
  · rename_i hge
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have hlt' : sh.val.toNat < 32 := by simpa [IScalar.toNat] using hlt
      refine ⟨hge, hlt', ?_⟩
      apply UInt32.eq_of_toBitVec_eq
      simp only [u32ToUInt32, UInt32.toBitVec_shiftRight]
      have hm : (UInt32.ofNat sh.val.toNat).toBitVec.toNat % 32 = sh.val.toNat := by
        change (UInt32.ofNat sh.val.toNat).toNat % 32 = sh.val.toNat
        rw [uint32_ofNat_toNat _ (by omega), Nat.mod_eq_of_lt hlt']
      change a.bv.ushiftRight sh.val.toNat = a.bv >>> ((UInt32.ofNat sh.val.toNat).toBitVec.toNat % 32)
      rw [hm]; rfl
    · simp at h
  · simp at h

theorem u32_bne_zero_iff (x : Std.U32) : ((x != 0#u32) = true) ↔ ((u32ToUInt32 x != 0) = true) := by
  constructor
  · intro h
    have hne : x.val ≠ 0 := uscalar_bne_true h
    have hne' : u32ToUInt32 x ≠ 0 := fun he => hne (by simpa [u32ToUInt32_toNat] using congrArg UInt32.toNat he)
    simp [bne, beq_false_of_ne hne']
  · intro h
    have hne' : u32ToUInt32 x ≠ 0 := fun he => by simp [he] at h
    have hne : x ≠ 0#u32 := fun he => hne' (by rw [he]; rfl)
    simp [bne, beq_false_of_ne hne]

/-! ## 3. `rv32i_isa` Refinement -/

theorem sext12_spec (imm12 : Std.U32) :
    ∃ r, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.sext12 imm12 = ok r ∧
      u32ToUInt32 r = sext12 (u32ToUInt32 imm12) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.sext12 sext12
  simp only [lift, bind_ok]
  by_cases h : ((imm12 &&& 2048#u32) != 0#u32) = true
  · have h' : ((u32ToUInt32 imm12 &&& 0x800) != 0) = true := by
      have := (u32_bne_zero_iff (imm12 &&& 2048#u32)).mp h
      rw [u32ToUInt32_and] at this; exact this
    refine ⟨(imm12 &&& 4095#u32) ||| 4294963200#u32, by simp [h], ?_⟩
    simp only [h', ↓reduceIte, u32ToUInt32_or, u32ToUInt32_and]; rfl
  · have h' : ¬(((u32ToUInt32 imm12 &&& 0x800) != 0) = true) := by
      intro ht; apply h; apply (u32_bne_zero_iff _).mpr
      rw [u32ToUInt32_and]; exact ht
    refine ⟨imm12 &&& 4095#u32, by simp [h], ?_⟩
    simp only [h', u32ToUInt32_and]; rfl

theorem sext13_spec (imm13 : Std.U32) :
    ∃ r, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.sext13 imm13 = ok r ∧
      u32ToUInt32 r = sext13 (u32ToUInt32 imm13) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.sext13 sext13
  simp only [lift, bind_ok]
  by_cases h : ((imm13 &&& 4096#u32) != 0#u32) = true
  · have h' : ((u32ToUInt32 imm13 &&& 0x1000) != 0) = true := by
      have := (u32_bne_zero_iff (imm13 &&& 4096#u32)).mp h
      rw [u32ToUInt32_and] at this; exact this
    refine ⟨(imm13 &&& 8191#u32) ||| 4294959104#u32, by simp [h], ?_⟩
    simp only [h', ↓reduceIte, u32ToUInt32_or, u32ToUInt32_and]; rfl
  · have h' : ¬(((u32ToUInt32 imm13 &&& 0x1000) != 0) = true) := by
      intro ht; apply h; apply (u32_bne_zero_iff _).mpr
      rw [u32ToUInt32_and]; exact ht
    refine ⟨imm13 &&& 8191#u32, by simp [h], ?_⟩
    simp only [h', u32ToUInt32_and]; rfl

theorem sext21_spec (imm21 : Std.U32) :
    ∃ r, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.sext21 imm21 = ok r ∧
      u32ToUInt32 r = sext21 (u32ToUInt32 imm21) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.sext21 sext21
  simp only [lift, bind_ok]
  by_cases h : ((imm21 &&& 1048576#u32) != 0#u32) = true
  · have h' : ((u32ToUInt32 imm21 &&& 0x100000) != 0) = true := by
      have := (u32_bne_zero_iff (imm21 &&& 1048576#u32)).mp h
      rw [u32ToUInt32_and] at this; exact this
    refine ⟨(imm21 &&& 2097151#u32) ||| 4292870144#u32, by simp [h], ?_⟩
    simp only [h', ↓reduceIte, u32ToUInt32_or, u32ToUInt32_and]; rfl
  · have h' : ¬(((u32ToUInt32 imm21 &&& 0x100000) != 0) = true) := by
      intro ht; apply h; apply (u32_bne_zero_iff _).mpr
      rw [u32ToUInt32_and]; exact ht
    refine ⟨imm21 &&& 2097151#u32, by simp [h], ?_⟩
    simp only [h', u32ToUInt32_and]; rfl

theorem is_callee_saved_reg_spec (r : Std.U8) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.is_callee_saved_reg r =
      ok (isCalleeSavedReg r.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.is_callee_saved_reg isCalleeSavedReg
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S0
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S1
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S2
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11
    V2ValidatorSpec.regS0 V2ValidatorSpec.regS1 V2ValidatorSpec.regS2 V2ValidatorSpec.regS11
  have h8 : (8#u8).val = 8 := rfl
  have h9 : (9#u8).val = 9 := rfl
  have h18 : (18#u8).val = 18 := rfl
  have h27 : (27#u8).val = 27 := rfl
  simp only [uscalar_eq_iff, uscalar_le_iff, h8, h9, h18, h27]
  split_ifs <;> congr 1 <;> (apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; constructor <;> intro _ <;> (try trivial) <;> omega)

theorem is_caller_saved_reg_spec (r : Std.U8) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.is_caller_saved_reg r =
      ok (isCallerSavedReg r.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.is_caller_saved_reg isCallerSavedReg
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T0
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T2
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A7
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T3
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T6
    V2ValidatorSpec.regRa V2ValidatorSpec.regT0 V2ValidatorSpec.regT2
    V2ValidatorSpec.regA0 V2ValidatorSpec.regA7 V2ValidatorSpec.regT3 V2ValidatorSpec.regT6
  have h1 : (1#u8).val = 1 := rfl
  have h5 : (5#u8).val = 5 := rfl
  have h7 : (7#u8).val = 7 := rfl
  have h10 : (10#u8).val = 10 := rfl
  have h17 : (17#u8).val = 17 := rfl
  have h28 : (28#u8).val = 28 := rfl
  have h31 : (31#u8).val = 31 := rfl
  simp only [uscalar_eq_iff, uscalar_le_iff, h1, h5, h7, h10, h17, h28, h31]
  split_ifs <;> congr 1 <;> (apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; constructor <;> intro _ <;> (try trivial) <;> omega)

theorem as_jal_zero_imm_spec (ins : RInstr) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.as_jal_zero_imm ins = ok o ∧
      o.map u32ToUInt32 = asJalZeroImm (liftRv32iInstr ins) := by
  cases ins with
  | Jal rd imm =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.as_jal_zero_imm asJalZeroImm liftRv32iInstr
      simp only [magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO, V2ValidatorSpec.regZero]
      by_cases h : rd = 0#u8
      · have h0 : rd.val = 0 := by rw [h]; rfl
        exact ⟨some imm, by simp [h], by simp [h0]⟩
      · have hne : rd.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
        exact ⟨none, by simp [h], by simp [beq_false_of_ne hne]⟩
  | _ =>
      exact ⟨none, rfl, rfl⟩

theorem as_branch_zero_spec (ins : RInstr) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.as_branch_zero ins = ok o ∧
      o.map (fun (b, r, imm) => (b, r.val, u32ToUInt32 imm)) = asBranchZero (liftRv32iInstr ins) := by
  cases ins with
  | Beq rs1 rs2 imm =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.as_branch_zero asBranchZero liftRv32iInstr
      simp only [magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO, V2ValidatorSpec.regZero]
      by_cases h2 : rs2 = 0#u8
      · have hv2 : rs2.val = 0 := by rw [h2]; rfl
        exact ⟨some (false, rs1, imm), by simp [h2], by simp [hv2]⟩
      · have hne2 : rs2.val ≠ 0 := fun hz => h2 (UScalar.eq_of_val_eq hz)
        by_cases h1 : rs1 = 0#u8
        · have hv1 : rs1.val = 0 := by rw [h1]; rfl
          exact ⟨some (false, rs2, imm), by simp [h2, h1], by simp [beq_false_of_ne hne2, hv1]⟩
        · have hne1 : rs1.val ≠ 0 := fun hz => h1 (UScalar.eq_of_val_eq hz)
          exact ⟨none, by simp [h2, h1], by simp [beq_false_of_ne hne2, beq_false_of_ne hne1]⟩
  | Bne rs1 rs2 imm =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.as_branch_zero asBranchZero liftRv32iInstr
      simp only [magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO, V2ValidatorSpec.regZero]
      by_cases h2 : rs2 = 0#u8
      · have hv2 : rs2.val = 0 := by rw [h2]; rfl
        exact ⟨some (true, rs1, imm), by simp [h2], by simp [hv2]⟩
      · have hne2 : rs2.val ≠ 0 := fun hz => h2 (UScalar.eq_of_val_eq hz)
        by_cases h1 : rs1 = 0#u8
        · have hv1 : rs1.val = 0 := by rw [h1]; rfl
          exact ⟨some (true, rs2, imm), by simp [h2, h1], by simp [beq_false_of_ne hne2, hv1]⟩
        · have hne1 : rs1.val ≠ 0 := fun hz => h1 (UScalar.eq_of_val_eq hz)
          exact ⟨none, by simp [h2, h1], by simp [beq_false_of_ne hne2, beq_false_of_ne hne1]⟩
  | _ =>
      exact ⟨none, rfl, rfl⟩

/-! ### Instruction Encoder Refinement -/

theorem encode_r_spec (f7 : Std.U32) (rs2 rs1 : Std.U8) (f3 : Std.U32) (rd : Std.U8) (op : Std.U32)
    {w : Std.U32} (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_r f7 rs2 rs1 f3 rd op = ok w) :
    u32ToUInt32 w = encodeR (u32ToUInt32 f7) (UInt32.ofNat rs2.val) (UInt32.ofNat rs1.val)
      (u32ToUInt32 f3) (UInt32.ofNat rd.val) (u32ToUInt32 op) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_r at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i1, hi1, h⟩
  rcases ok_bind_elim h with ⟨i4, hi4, h⟩
  rcases ok_bind_elim h with ⟨i8, hi8, h⟩
  rcases ok_bind_elim h with ⟨i11, hi11, h⟩
  rcases ok_bind_elim h with ⟨i15, hi15, h⟩
  simp only [ok.injEq] at h; subst h
  have h1 := (u32_shl_i32_elim hi1).2.2
  have h4 := (u32_shl_i32_elim hi4).2.2
  have h8 := (u32_shl_i32_elim hi8).2.2
  have h11 := (u32_shl_i32_elim hi11).2.2
  have h15 := (u32_shl_i32_elim hi15).2.2
  unfold encodeR
  simp only [u32ToUInt32_or, u32ToUInt32_and, h1, h4, h8, h11, h15,
    u8_cast_u32_ofNat]
  rfl

theorem encode_i_spec (imm12 : Std.U32) (rs1 : Std.U8) (f3 : Std.U32) (rd : Std.U8) (op : Std.U32)
    {w : Std.U32} (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_i imm12 rs1 f3 rd op = ok w) :
    u32ToUInt32 w = encodeI (u32ToUInt32 imm12) (UInt32.ofNat rs1.val)
      (u32ToUInt32 f3) (UInt32.ofNat rd.val) (u32ToUInt32 op) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_i at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i1, hi1, h⟩
  rcases ok_bind_elim h with ⟨i4, hi4, h⟩
  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
  rcases ok_bind_elim h with ⟨i11, hi11, h⟩
  simp only [ok.injEq] at h; subst h
  have h1 := (u32_shl_i32_elim hi1).2.2
  have h4 := (u32_shl_i32_elim hi4).2.2
  have h7 := (u32_shl_i32_elim hi7).2.2
  have h11 := (u32_shl_i32_elim hi11).2.2
  unfold encodeI
  simp only [u32ToUInt32_or, u32ToUInt32_and, h1, h4, h7, h11, u8_cast_u32_ofNat]
  rfl

theorem encode_s_spec (imm12 : Std.U32) (rs2 rs1 : Std.U8) (f3 op : Std.U32)
    {w : Std.U32} (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_s imm12 rs2 rs1 f3 op = ok w) :
    u32ToUInt32 w = encodeS (u32ToUInt32 imm12) (UInt32.ofNat rs2.val) (UInt32.ofNat rs1.val)
      (u32ToUInt32 f3) (u32ToUInt32 op) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_s at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  rcases ok_bind_elim h with ⟨i1, hi1, h⟩
  rcases ok_bind_elim h with ⟨i4, hi4, h⟩
  rcases ok_bind_elim h with ⟨i8, hi8, h⟩
  rcases ok_bind_elim h with ⟨i11, hi11, h⟩
  rcases ok_bind_elim h with ⟨i13, hi13, h⟩
  simp only [ok.injEq] at h; subst h
  have h0 := (u32_shr_i32_elim hi).2.2
  have h1 := (u32_shl_i32_elim hi1).2.2
  have h4 := (u32_shl_i32_elim hi4).2.2
  have h8 := (u32_shl_i32_elim hi8).2.2
  have h11 := (u32_shl_i32_elim hi11).2.2
  have h13 := (u32_shl_i32_elim hi13).2.2
  unfold encodeS
  simp only [u32ToUInt32_or, u32ToUInt32_and, h1, h4, h8, h11, h13, h0, u8_cast_u32_ofNat]
  rfl

theorem encode_b_spec (imm13 : Std.U32) (rs2 rs1 : Std.U8) (f3 op : Std.U32)
    {w : Std.U32} (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_b imm13 rs2 rs1 f3 op = ok w) :
    u32ToUInt32 w = encodeB (u32ToUInt32 imm13) (UInt32.ofNat rs2.val) (UInt32.ofNat rs1.val)
      (u32ToUInt32 f3) (u32ToUInt32 op) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_b at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  rcases ok_bind_elim h with ⟨i1, hi1, h⟩
  rcases ok_bind_elim h with ⟨i2, hi2, h⟩
  rcases ok_bind_elim h with ⟨i3, hi3, h⟩
  rcases ok_bind_elim h with ⟨i4, hi4, h⟩
  rcases ok_bind_elim h with ⟨i5, hi5, h⟩
  rcases ok_bind_elim h with ⟨i9, hi9, h⟩
  rcases ok_bind_elim h with ⟨i13, hi13, h⟩
  rcases ok_bind_elim h with ⟨i16, hi16, h⟩
  rcases ok_bind_elim h with ⟨i18, hi18, h⟩
  rcases ok_bind_elim h with ⟨i20, hi20, h⟩
  simp only [ok.injEq] at h; subst h
  have h0 := (u32_shr_i32_elim hi).2.2
  have h1 := (u32_shr_i32_elim hi1).2.2
  have h2 := (u32_shr_i32_elim hi2).2.2
  have h3 := (u32_shr_i32_elim hi3).2.2
  have h4 := (u32_shl_i32_elim hi4).2.2
  have h5 := (u32_shl_i32_elim hi5).2.2
  have h9 := (u32_shl_i32_elim hi9).2.2
  have h13 := (u32_shl_i32_elim hi13).2.2
  have h16 := (u32_shl_i32_elim hi16).2.2
  have h18 := (u32_shl_i32_elim hi18).2.2
  have h20 := (u32_shl_i32_elim hi20).2.2
  unfold encodeB
  simp only [u32ToUInt32_or, u32ToUInt32_and, h4, h5, h9, h13, h16, h18, h20,
    h0, h1, h2, h3, u8_cast_u32_ofNat]
  rfl

theorem encode_u_spec (imm : Std.U32) (rd : Std.U8) (op : Std.U32)
    {w : Std.U32} (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_u imm rd op = ok w) :
    u32ToUInt32 w = encodeU (u32ToUInt32 imm) (UInt32.ofNat rd.val) (u32ToUInt32 op) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_u at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i3, hi3, h⟩
  simp only [ok.injEq] at h; subst h
  have h3 := (u32_shl_i32_elim hi3).2.2
  unfold encodeU
  simp only [u32ToUInt32_or, u32ToUInt32_and, h3, u8_cast_u32_ofNat]
  rfl

theorem encode_j_spec (imm21 : Std.U32) (rd : Std.U8) (op : Std.U32)
    {w : Std.U32} (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_j imm21 rd op = ok w) :
    u32ToUInt32 w = encodeJ (u32ToUInt32 imm21) (UInt32.ofNat rd.val) (u32ToUInt32 op) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_j at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  rcases ok_bind_elim h with ⟨i1, hi1, h⟩
  rcases ok_bind_elim h with ⟨i2, hi2, h⟩
  rcases ok_bind_elim h with ⟨i3, hi3, h⟩
  rcases ok_bind_elim h with ⟨i4, hi4, h⟩
  rcases ok_bind_elim h with ⟨i5, hi5, h⟩
  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
  rcases ok_bind_elim h with ⟨i9, hi9, h⟩
  rcases ok_bind_elim h with ⟨i13, hi13, h⟩
  simp only [ok.injEq] at h; subst h
  have h0 := (u32_shr_i32_elim hi).2.2
  have h1 := (u32_shr_i32_elim hi1).2.2
  have h2 := (u32_shr_i32_elim hi2).2.2
  have h3 := (u32_shr_i32_elim hi3).2.2
  have h4 := (u32_shl_i32_elim hi4).2.2
  have h5 := (u32_shl_i32_elim hi5).2.2
  have h7 := (u32_shl_i32_elim hi7).2.2
  have h9 := (u32_shl_i32_elim hi9).2.2
  have h13 := (u32_shl_i32_elim hi13).2.2
  unfold encodeJ
  simp only [u32ToUInt32_or, u32ToUInt32_and, h4, h5, h7, h9, h13, h0, h1, h2, h3, u8_cast_u32_ofNat]
  rfl

private theorem encodeI_shamt_eq_encodeR (sh : UInt32) (rs1 f3 rd op : UInt32) :
    encodeI (sh &&& 31) rs1 f3 rd op = encodeR f7Base sh rs1 f3 rd op := by
  unfold encodeI encodeR f7Base
  have h0 : ((0 : UInt32) &&& 0x7F) <<< 25 = 0 := rfl
  have h1 : ((sh &&& 31) &&& 0xFFF) = sh &&& 0x1F := by
    apply u32_ext_lsb; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
    have hmask : ∀ k : Fin 32,
        ((31 : UInt32).toBitVec.getLsbD k.val && (0xFFF : UInt32).toBitVec.getLsbD k.val) =
        (0x1F : UInt32).toBitVec.getLsbD k.val := by decide
    rw [hmask ⟨i, hi⟩]
  rw [h0, h1]
  have hz : ∀ x : UInt32, (0 : UInt32) ||| x = x := fun x => by
    apply u32_ext_lsb; intro i hi; simp
  rw [hz]

private theorem encodeI_srai_eq_encodeR (sh : UInt32) (rs1 f3 rd op : UInt32) :
    encodeI (1024 ||| (sh &&& 31)) rs1 f3 rd op = encodeR f7Alt sh rs1 f3 rd op := by
  unfold encodeI encodeR f7Alt
  have hbits : ((1024 ||| (sh &&& 31)) &&& 0xFFF) <<< 20 =
      (((0x20 : UInt32) &&& 0x7F) <<< 25) ||| ((sh &&& 0x1F) <<< 20) := by
    apply u32_ext_lsb; intro i hi
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or,
      u32_shiftLeft_bit _ _ i hi, u32_shiftLeft_bit _ _ i hi, u32_shiftLeft_bit _ _ i hi]
    have h20 : (20 : UInt32).toNat % 32 = 20 := rfl
    have h25 : (25 : UInt32).toNat % 32 = 25 := rfl
    rw [h20, h25]
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
    have hall : ∀ (k : Fin 32) (b : Bool),
        (if 20 ≤ k.val then ((1024 : UInt32).toBitVec.getLsbD (k.val - 20) || (b && (31 : UInt32).toBitVec.getLsbD (k.val - 20))) &&
            (0xFFF : UInt32).toBitVec.getLsbD (k.val - 20) else false) =
        ((if 25 ≤ k.val then (0x20 : UInt32).toBitVec.getLsbD (k.val - 25) && (0x7F : UInt32).toBitVec.getLsbD (k.val - 25) else false) ||
         (if 20 ≤ k.val then b && (0x1F : UInt32).toBitVec.getLsbD (k.val - 20) else false)) := by decide
    exact hall ⟨i, hi⟩ (sh.toBitVec.getLsbD (i - 20))
  rw [hbits]

theorem encode_instr_spec (ins : RInstr) {w : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr ins = ok w) :
    u32ToUInt32 w = encodeInstr (liftRv32iInstr ins) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr at h
  cases ins with
  | Slli rd rs1 shamt =>
      dsimp only at h; simp only [lift, bind_ok] at h
      have he := encode_i_spec _ _ _ _ _ h
      rw [he, u32ToUInt32_and, u8_cast_u32_ofNat]
      exact encodeI_shamt_eq_encodeR (UInt32.ofNat shamt.val) (UInt32.ofNat rs1.val) f3Sll (UInt32.ofNat rd.val) opImm
  | Srli rd rs1 shamt =>
      dsimp only at h; simp only [lift, bind_ok] at h
      have he := encode_i_spec _ _ _ _ _ h
      rw [he, u32ToUInt32_and, u8_cast_u32_ofNat]
      exact encodeI_shamt_eq_encodeR (UInt32.ofNat shamt.val) (UInt32.ofNat rs1.val) f3SrlSra (UInt32.ofNat rd.val) opImm
  | Srai rd rs1 shamt =>
      dsimp only at h; simp only [lift, bind_ok] at h
      have he := encode_i_spec _ _ _ _ _ h
      rw [he, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat]
      exact encodeI_srai_eq_encodeR (UInt32.ofNat shamt.val) (UInt32.ofNat rs1.val) f3SrlSra (UInt32.ofNat rd.val) opImm
  | Add _ _ _ | Sub _ _ _ | Sll _ _ _ | Slt _ _ _ | Sltu _ _ _ | Xor _ _ _ | Srl _ _ _ | Sra _ _ _ | Or _ _ _ | And _ _ _ =>
      exact encode_r_spec _ _ _ _ _ _ h
  | Addi _ _ _ | Slti _ _ _ | Sltiu _ _ _ | Xori _ _ _ | Ori _ _ _ | Andi _ _ _
  | Lb _ _ _ | Lh _ _ _ | Lw _ _ _ | Lbu _ _ _ | Lhu _ _ _ | Jalr _ _ _ =>
      exact encode_i_spec _ _ _ _ _ h
  | Sb _ _ _ | Sh _ _ _ | Sw _ _ _ =>
      exact encode_s_spec _ _ _ _ _ h
  | Beq _ _ _ | Bne _ _ _ | Blt _ _ _ | Bge _ _ _ | Bltu _ _ _ | Bgeu _ _ _ =>
      exact encode_b_spec _ _ _ _ _ h
  | Lui _ _ | Auipc _ _ =>
      exact encode_u_spec _ _ _ h
  | Jal _ _ =>
      exact encode_j_spec _ _ _ h

/-! ### Instruction & Byte-Stream Decoder Refinement -/

private theorem u32_eq_const_iff (x : Std.U32) (n : Nat) (hn : n < 2 ^ 32) :
    (u32ToUInt32 x == UInt32.ofNat n) = true ↔ x.val = n := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg UInt32.toNat h
    rw [u32ToUInt32_toNat, uint32_ofNat_toNat n hn] at ht
    exact ht
  · intro h
    apply u32_eq_of_toNat_eq
    rw [u32ToUInt32_toNat, uint32_ofNat_toNat n hn, h]

private theorem u32_toNat_mask31 (x : Std.U32) :
    ((u32ToUInt32 x &&& 0x1F : UInt32)).toNat = (UScalar.cast .U8 (x &&& 31#u32)).val := by
  have hlt : (x &&& 31#u32).val < 32 := by
    have h1 : (u32ToUInt32 (x &&& 31#u32)).toNat = (u32ToUInt32 x).toNat &&& 31 := by
      rw [u32ToUInt32_and, UInt32.toNat_and]; rfl
    have h2 : (u32ToUInt32 x).toNat &&& 31 < 32 := by
      have : (u32ToUInt32 x).toNat &&& 31 ≤ 31 := Nat.and_le_right
      omega
    rw [u32ToUInt32_toNat] at h1; omega
  rw [u32_cast_u8_val (by omega)]
  rw [← u32ToUInt32_toNat, u32ToUInt32_and]; rfl

theorem decode_instr_word_spec (w : Std.U32) {o : Option RInstr}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_instr_word w = ok o) :
    o.map liftRv32iInstr = decodeInstr (u32ToUInt32 w) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_instr_word at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  rcases ok_bind_elim h with ⟨i2, hi2, h⟩
  rcases ok_bind_elim h with ⟨i3, hi3, h⟩
  rcases ok_bind_elim h with ⟨i5, hi5, h⟩
  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
  rcases ok_bind_elim h with ⟨i9, hi9, h⟩
  rcases ok_bind_elim h with ⟨i11, hi11, h⟩
  rcases ok_bind_elim h with ⟨i13, hi13, h⟩
  rcases ok_bind_elim h with ⟨i15, hi15, h⟩
  rcases ok_bind_elim h with ⟨i18, hi18, h⟩
  rcases ok_bind_elim h with ⟨i20, hi20, h⟩
  rcases ok_bind_elim h with ⟨i22, hi22, h⟩
  rcases ok_bind_elim h with ⟨i24, hi24, h⟩
  rcases ok_bind_elim h with ⟨i26, hi26, h⟩
  rcases ok_bind_elim h with ⟨i29, hi29, h⟩
  rcases ok_bind_elim h with ⟨i31, hi31, h⟩
  rcases ok_bind_elim h with ⟨i33, hi33, h⟩
  have h0  := (u32_shr_i32_elim hi).2.2
  have h2  := (u32_shr_i32_elim hi2).2.2
  have h3  := (u32_shr_i32_elim hi3).2.2
  have h5  := (u32_shr_i32_elim hi5).2.2
  have h7  := (u32_shr_i32_elim hi7).2.2
  have h9  := (u32_shl_i32_elim hi9).2.2
  have h11 := (u32_shr_i32_elim hi11).2.2
  have h13 := (u32_shl_i32_elim hi13).2.2
  have h15 := (u32_shl_i32_elim hi15).2.2
  have h18 := (u32_shl_i32_elim hi18).2.2
  have h20 := (u32_shr_i32_elim hi20).2.2
  have h22 := (u32_shl_i32_elim hi22).2.2
  have h24 := (u32_shl_i32_elim hi24).2.2
  have h26 := (u32_shl_i32_elim hi26).2.2
  have h29 := (u32_shl_i32_elim hi29).2.2
  have h31 := (u32_shr_i32_elim hi31).2.2
  have h33 := (u32_shl_i32_elim hi33).2.2
  -- Relate extracted bit-fields to `decodeInstr (u32ToUInt32 w)` fields
  have hrd  : (((u32ToUInt32 w >>> 7) &&& 0x1F : UInt32)).toNat = (UScalar.cast .U8 (i &&& 31#u32)).val := by
    rw [← u32_toNat_mask31 i, h0]; rfl
  have hrs1 : (((u32ToUInt32 w >>> 15) &&& 0x1F : UInt32)).toNat = (UScalar.cast .U8 (i3 &&& 31#u32)).val := by
    rw [← u32_toNat_mask31 i3, h3]; rfl
  have hrs2 : (((u32ToUInt32 w >>> 20) &&& 0x1F : UInt32)).toNat = (UScalar.cast .U8 (i5 &&& 31#u32)).val := by
    rw [← u32_toNat_mask31 i5, h5]; rfl
  have hop  : u32ToUInt32 (w &&& 127#u32) = u32ToUInt32 w &&& 0x7F := by rw [u32ToUInt32_and]; rfl
  have hf3  : u32ToUInt32 (i2 &&& 7#u32) = (u32ToUInt32 w >>> 12) &&& 0x7 := by rw [u32ToUInt32_and, h2]; rfl
  have hf7  : u32ToUInt32 (i7 &&& 127#u32) = (u32ToUInt32 w >>> 25) &&& 0x7F := by rw [u32ToUInt32_and, h7]; rfl
  have himI : u32ToUInt32 (i5 &&& 4095#u32) = (u32ToUInt32 w >>> 20) &&& 0xFFF := by rw [u32ToUInt32_and, h5]; rfl
  have himS : u32ToUInt32 (i9 ||| (i &&& 31#u32)) =
      (((u32ToUInt32 w >>> 25) &&& 0x7F) <<< 5) ||| ((u32ToUInt32 w >>> 7) &&& 0x1F) := by
    rw [u32ToUInt32_or, h9, u32ToUInt32_and, h7, u32ToUInt32_and, h0]; rfl
  have himB : u32ToUInt32 (((i13 ||| i15) ||| i18) ||| i22) =
      (((u32ToUInt32 w >>> 31) &&& 0x1) <<< 12) |||
      (((u32ToUInt32 w >>> 7)  &&& 0x1) <<< 11) |||
      (((u32ToUInt32 w >>> 25) &&& 0x3F) <<< 5) |||
      (((u32ToUInt32 w >>> 8)  &&& 0xF) <<< 1) := by
    simp only [u32ToUInt32_or, h13, h15, h18, h22, u32ToUInt32_and, h11, h0, h7, h20]; rfl
  have himU : u32ToUInt32 (w &&& 4294963200#u32) = u32ToUInt32 w &&& (0xFFFFF000 : UInt32) := by
    rw [u32ToUInt32_and]; rfl
  have himJ : u32ToUInt32 (((i24 ||| i26) ||| i29) ||| i33) =
      (((u32ToUInt32 w >>> 31) &&& 0x1) <<< 20) |||
      (((u32ToUInt32 w >>> 12) &&& 0xFF) <<< 12) |||
      (((u32ToUInt32 w >>> 20) &&& 0x1) <<< 11) |||
      (((u32ToUInt32 w >>> 21) &&& 0x3FF) <<< 1) := by
    simp only [u32ToUInt32_or, h24, h26, h29, h33, u32ToUInt32_and, h11, h2, h5, h31]; rfl
  unfold decodeInstr
  dsimp only
  rw [← himS, ← himB, ← himU, ← himJ, ← himI, ← hop, ← hf3, ← hf7, hrd, hrs1, hrs2]
  -- Dispatch on opcode, then funct3/funct7
  have hNeU : ∀ (x k : Std.U32) (c : UInt32), u32ToUInt32 k = c → x ≠ k → u32ToUInt32 x ≠ c := by
    intro x k c hk hne he; exact hne (u32ToUInt32_inj.mp (he.trans hk.symm))
  split at h
  · -- 51 = opReg
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opReg := by rw [hOp]; rfl
    simp only [hOpE, beq_self_eq_true, ↓reduceIte]
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_op_r at h
    split at h
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3AddSub := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, liftRv32iInstr]
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Alt := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, f7Base, f7Alt, liftRv32iInstr]
      · rename_i hne0 hne32
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        have h2' : (u32ToUInt32 (i7 &&& 127#u32) == f7Alt) = false :=
          beq_false_of_ne (fun he => hne32 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, h2', f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Sll := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, f3AddSub, f3Sll, liftRv32iInstr]
      · rename_i hne0
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Slt := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, liftRv32iInstr]
      · rename_i hne0
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Sltu := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, f3Sltu, liftRv32iInstr]
      · rename_i hne0
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Xor := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, liftRv32iInstr]
      · rename_i hne0
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3SrlSra := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h
        simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, liftRv32iInstr]
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Alt := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h
        simp [hf3E, hf7E, f7Base, f7Alt, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, liftRv32iInstr]
      · rename_i hne0 hne32
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        have h2' : (u32ToUInt32 (i7 &&& 127#u32) == f7Alt) = false :=
          beq_false_of_ne (fun he => hne32 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, h2', f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Or := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h
        simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, liftRv32iInstr]
      · rename_i hne0
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e
      have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3And := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e
        have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h
        simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And, liftRv32iInstr]
      · rename_i hne0
        simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i h0' h1' h2' h3' h4' h5' h6' h7'
      simp only [ok.injEq] at h; subst h
      simp [f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And,
        hNeU _ 0#u32 0 rfl h0', hNeU _ 1#u32 1 rfl h1', hNeU _ 2#u32 2 rfl h2', hNeU _ 3#u32 3 rfl h3',
        hNeU _ 4#u32 4 rfl h4', hNeU _ 5#u32 5 rfl h5', hNeU _ 6#u32 6 rfl h6', hNeU _ 7#u32 7 rfl h7']
  · -- 19 = opImm
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opImm := by rw [hOp]; rfl
    simp only [hOpE, opReg, opImm, beq_self_eq_true, ↓reduceIte, show (0x13 : UInt32) ≠ 0x33 by decide, beq_iff_eq]
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_op_imm at h
    split at h
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3AddSub := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Sll := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e; have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h; simp [hf3E, hf7E, f3AddSub, f3Sll, liftRv32iInstr]
      · rename_i hne0; simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Slt := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3AddSub, f3Sll, f3Slt, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Sltu := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3AddSub, f3Sll, f3Slt, f3Sltu, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Xor := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3SrlSra := by rw [hf3e]; rfl
      split at h
      · rename_i hf7e; have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Base := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h
        simp [hf3E, hf7E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, liftRv32iInstr]
      · rename_i hf7e; have hf7E : u32ToUInt32 (i7 &&& 127#u32) = f7Alt := by rw [hf7e]; rfl
        simp only [ok.injEq] at h; subst h
        simp [hf3E, hf7E, f7Base, f7Alt, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, liftRv32iInstr]
      · rename_i hne0 hne32; simp only [ok.injEq] at h; subst h
        have h1 : (u32ToUInt32 (i7 &&& 127#u32) == f7Base) = false :=
          beq_false_of_ne (fun he => hne0 (u32ToUInt32_inj.mp (he.trans rfl)))
        have h2' : (u32ToUInt32 (i7 &&& 127#u32) == f7Alt) = false :=
          beq_false_of_ne (fun he => hne32 (u32ToUInt32_inj.mp (he.trans rfl)))
        simp [hf3E, h1, h2', f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Or := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h
      simp [hf3E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3And := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h
      simp [hf3E, f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And, liftRv32iInstr]
    · rename_i h0' h1' h2' h3' h4' h5' h6' h7'
      simp only [ok.injEq] at h; subst h
      simp [f3AddSub, f3Sll, f3Slt, f3Sltu, f3Xor, f3SrlSra, f3Or, f3And,
        hNeU _ 0#u32 0 rfl h0', hNeU _ 1#u32 1 rfl h1', hNeU _ 2#u32 2 rfl h2', hNeU _ 3#u32 3 rfl h3',
        hNeU _ 4#u32 4 rfl h4', hNeU _ 5#u32 5 rfl h5', hNeU _ 6#u32 6 rfl h6', hNeU _ 7#u32 7 rfl h7']
  · -- 3 = opLoad
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opLoad := by rw [hOp]; rfl
    simp only [hOpE, opReg, opImm, opLoad, beq_iff_eq, ↓reduceIte,
      show (0x03 : UInt32) ≠ 0x33 by decide, show (0x03 : UInt32) ≠ 0x13 by decide]
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_op_load at h
    split at h
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Byte := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Half := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Byte, f3Half, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Word := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Byte, f3Half, f3Word, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3ByteU := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Byte, f3Half, f3Word, f3ByteU, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3HalfU := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Byte, f3Half, f3Word, f3ByteU, f3HalfU, liftRv32iInstr]
    · rename_i h0' h1' h2' h4' h5'
      simp only [ok.injEq] at h; subst h
      simp [f3Byte, f3Half, f3Word, f3ByteU, f3HalfU,
        hNeU _ 0#u32 0 rfl h0', hNeU _ 1#u32 1 rfl h1', hNeU _ 2#u32 2 rfl h2',
        hNeU _ 4#u32 4 rfl h4', hNeU _ 5#u32 5 rfl h5']
  · -- 103 = opJalr
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opJalr := by rw [hOp]; rfl
    simp only [hOpE, opReg, opImm, opLoad, opJalr, beq_iff_eq, ↓reduceIte,
      show (0x67 : UInt32) ≠ 0x33 by decide, show (0x67 : UInt32) ≠ 0x13 by decide,
      show (0x67 : UInt32) ≠ 0x03 by decide]
    split at h
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Jalr := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, liftRv32iInstr]
    · rename_i hne0; simp only [ok.injEq] at h; subst h
      simp [f3Jalr, hNeU _ 0#u32 0 rfl hne0]
  · -- 35 = opStore
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opStore := by rw [hOp]; rfl
    simp only [hOpE, opReg, opImm, opLoad, opJalr, opStore, beq_iff_eq, ↓reduceIte,
      show (0x23 : UInt32) ≠ 0x33 by decide, show (0x23 : UInt32) ≠ 0x13 by decide,
      show (0x23 : UInt32) ≠ 0x03 by decide, show (0x23 : UInt32) ≠ 0x67 by decide]
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_op_store at h
    split at h
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Byte := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Half := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Byte, f3Half, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Word := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Byte, f3Half, f3Word, liftRv32iInstr]
    · rename_i h0' h1' h2'
      simp only [ok.injEq] at h; subst h
      simp [f3Byte, f3Half, f3Word, hNeU _ 0#u32 0 rfl h0', hNeU _ 1#u32 1 rfl h1', hNeU _ 2#u32 2 rfl h2']
  · -- 99 = opBranch
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opBranch := by rw [hOp]; rfl
    simp only [hOpE, opReg, opImm, opLoad, opJalr, opStore, opBranch, beq_iff_eq, ↓reduceIte,
      show (0x63 : UInt32) ≠ 0x33 by decide, show (0x63 : UInt32) ≠ 0x13 by decide,
      show (0x63 : UInt32) ≠ 0x03 by decide, show (0x63 : UInt32) ≠ 0x67 by decide,
      show (0x63 : UInt32) ≠ 0x23 by decide]
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_op_branch at h
    split at h
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Beq := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Bne := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Beq, f3Bne, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Blt := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Beq, f3Bne, f3Blt, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Bge := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Beq, f3Bne, f3Blt, f3Bge, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Bltu := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Beq, f3Bne, f3Blt, f3Bge, f3Bltu, liftRv32iInstr]
    · rename_i hf3e; have hf3E : u32ToUInt32 (i2 &&& 7#u32) = f3Bgeu := by rw [hf3e]; rfl
      simp only [ok.injEq] at h; subst h; simp [hf3E, f3Beq, f3Bne, f3Blt, f3Bge, f3Bltu, f3Bgeu, liftRv32iInstr]
    · rename_i h0' h1' h4' h5' h6' h7'
      simp only [ok.injEq] at h; subst h
      simp [f3Beq, f3Bne, f3Blt, f3Bge, f3Bltu, f3Bgeu,
        hNeU _ 0#u32 0 rfl h0', hNeU _ 1#u32 1 rfl h1', hNeU _ 4#u32 4 rfl h4',
        hNeU _ 5#u32 5 rfl h5', hNeU _ 6#u32 6 rfl h6', hNeU _ 7#u32 7 rfl h7']
  · -- 55 = opLui
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opLui := by rw [hOp]; rfl
    simp only [ok.injEq] at h; subst h
    simp [hOpE, opReg, opImm, opLoad, opJalr, opStore, opBranch, opLui, liftRv32iInstr]
  · -- 23 = opAuipc
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opAuipc := by rw [hOp]; rfl
    simp only [ok.injEq] at h; subst h
    simp [hOpE, opReg, opImm, opLoad, opJalr, opStore, opBranch, opLui, opAuipc, liftRv32iInstr]
  · -- 111 = opJal
    rename_i hOp
    have hOpE : u32ToUInt32 (w &&& 127#u32) = opJal := by rw [hOp]; rfl
    simp only [ok.injEq] at h; subst h
    simp [hOpE, opReg, opImm, opLoad, opJalr, opStore, opBranch, opLui, opAuipc, opJal, liftRv32iInstr]
  · -- default
    rename_i h51 h19 h3' h103 h35 h99 h55 h23 h111
    simp only [ok.injEq] at h; subst h
    simp [opReg, opImm, opLoad, opJalr, opStore, opBranch, opLui, opAuipc, opJal,
      hNeU _ 51#u32 0x33 rfl h51, hNeU _ 19#u32 0x13 rfl h19, hNeU _ 3#u32 0x03 rfl h3',
      hNeU _ 103#u32 0x67 rfl h103, hNeU _ 35#u32 0x23 rfl h35, hNeU _ 99#u32 0x63 rfl h99,
      hNeU _ 55#u32 0x37 rfl h55, hNeU _ 23#u32 0x17 rfl h23, hNeU _ 111#u32 0x6F rfl h111]

theorem decode_code_bytes_at_spec (bytes : Slice Std.U8) :
    ∀ (n : Nat) (off : Std.Usize) (out res : alloc.vec.Vec RInstr),
      bytes.val.length - off.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_code_bytes_at bytes off out = ok (some res) →
      ∃ tail, decodeProgram (bytesToList (bytes.val.drop off.val)) = some tail ∧
        res.val.map liftRv32iInstr = out.val.map liftRv32iInstr ++ tail := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro off out res hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_code_bytes_at] at h
      split at h
      · rename_i hge
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        have hdrop : bytes.val.drop off.val = [] := List.drop_eq_nil_of_le (by simpa [slice_len_val] using hge)
        exact ⟨[], by simp [hdrop, bytesToList, decodeProgram], by simp⟩
      · rename_i hlt
        rcases ok_bind_elim h with ⟨rem, hrem, h⟩
        have ⟨_, hremV⟩ := uscalar_sub_ok hrem
        split at h
        · simp only [ok.injEq] at h; cases h
        · rename_i hge4
          simp only [lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨b0, hb0, h⟩
          rcases ok_bind_elim h with ⟨o1, ho1, h⟩
          rcases ok_bind_elim h with ⟨b1, hb1, h⟩
          rcases ok_bind_elim h with ⟨i8, hi8, h⟩
          rcases ok_bind_elim h with ⟨o2, ho2, h⟩
          rcases ok_bind_elim h with ⟨b2, hb2, h⟩
          rcases ok_bind_elim h with ⟨i13, hi13, h⟩
          rcases ok_bind_elim h with ⟨o3, ho3, h⟩
          rcases ok_bind_elim h with ⟨b3, hb3, h⟩
          rcases ok_bind_elim h with ⟨i18, hi18, h⟩
          rcases ok_bind_elim h with ⟨optIns, hdec, h⟩
          cases optIns with
          | none => simp only [ok.injEq] at h; cases h
          | some ins =>
              rcases ok_bind_elim h with ⟨out1, hout1, h⟩
              rcases ok_bind_elim h with ⟨o4, ho4, hrec⟩
              have ho1v : o1.val = off.val + 1 := uscalar_add_ok ho1
              have ho2v : o2.val = off.val + 2 := uscalar_add_ok ho2
              have ho3v : o3.val = off.val + 3 := uscalar_add_ok ho3
              have ho4v : o4.val = off.val + 4 := uscalar_add_ok ho4
              have ⟨_, hgb0⟩ := slice_index_ok hb0
              have ⟨_, hgb1⟩ := slice_index_ok hb1; rw [ho1v] at hgb1
              have ⟨_, hgb2⟩ := slice_index_ok hb2; rw [ho2v] at hgb2
              have ⟨_, hgb3⟩ := slice_index_ok hb3; rw [ho3v] at hgb3
              have hout1v := vec_push_ok hout1
              have hdec' := decode_instr_word_spec _ hdec
              have hw : u32ToUInt32 (((UScalar.cast .U32 b0 ||| i8) ||| i13) ||| i18) =
                  bytes4ToWordLE (u8ToUInt8 b0) (u8ToUInt8 b1) (u8ToUInt8 b2) (u8ToUInt8 b3) := by
                have h8 := (u32_shl_i32_elim hi8).2.2
                have h13 := (u32_shl_i32_elim hi13).2.2
                have h18 := (u32_shl_i32_elim hi18).2.2
                unfold bytes4ToWordLE
                simp only [u32ToUInt32_or, h8, h13, h18, u8_cast_u32_eq]; rfl
              rw [hw] at hdec'
              have hDrop : bytes.val.drop off.val = b0 :: b1 :: b2 :: b3 :: bytes.val.drop (off.val + 4) := by
                have hgb2' : bytes.val[off.val + 1 + 1]? = some b2 := hgb2
                have hgb3' : bytes.val[off.val + 1 + 1 + 1]? = some b3 := hgb3
                rw [list_drop_cons hgb0, list_drop_cons hgb1, list_drop_cons hgb2', list_drop_cons hgb3']
              have hn' : bytes.val.length - o4.val < n := by
                rw [ho4v]
                have : ¬(rem.val < 4) := hge4
                have : off.val < bytes.val.length := by
                  have : ¬(off.val ≥ bytes.val.length) := hlt; omega
                omega
              rcases ih (bytes.val.length - o4.val) hn' o4 out1 res rfl hrec with ⟨tail, hdt, hmap⟩
              rw [ho4v] at hdt
              refine ⟨liftRv32iInstr ins :: tail, ?_, ?_⟩
              · rw [hDrop]; simp only [bytesToList, List.map_cons, decodeProgram]
                rw [← hdec']
                have hdt' : decodeProgram (List.map u8ToUInt8 (bytes.val.drop (off.val + 4))) = some tail := hdt
                rw [hdt']; rfl
              · rw [hmap, hout1v]; simp [List.append_assoc]

theorem decode_code_bytes_spec (bytes : Slice Std.U8) {res : alloc.vec.Vec RInstr}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_code_bytes bytes = ok (some res)) :
    decodeCodeBytes (bytesToList bytes.val) = some (res.val.map liftRv32iInstr) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.decode_code_bytes at h
  rcases ok_bind_elim h with ⟨b, hb, h1⟩
  have hbe : b = bytes.val.isEmpty := by
    simp only [core.slice.Slice.is_empty, ok.injEq] at hb
    rw [← hb]; cases hv : bytes.val <;> simp [hv]
  subst hbe
  cases hEmp : bytes.val.isEmpty with
  | true => simp [hEmp] at h1
  | false =>
      simp +zetaHave only [hEmp, Bool.false_eq_true, ↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨rem, _, h2⟩
      split at h2
      · simp only [ok.injEq] at h2; cases h2
      · rcases decode_code_bytes_at_spec bytes bytes.val.length 0#usize _ res (by simp) h2 with ⟨tail, hdt, hmap⟩
        have hdrop0 : bytes.val.drop (0#usize).val = bytes.val := by simp
        rw [hdrop0] at hdt
        have hmap' : res.val.map liftRv32iInstr = tail := by
          have hnil : (alloc.vec.Vec.new RInstr).val = [] := rfl
          rw [hnil] at hmap; simpa using hmap
        unfold decodeCodeBytes
        have hEmpB : (bytesToList bytes.val).isEmpty = false := by
          cases hv : bytes.val <;> simp [bytesToList, hv] at hEmp ⊢
        rw [hEmpB]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hdt, hmap']

/-! ## 4. Symbolic 32-bit Arena, `plan_op32`, and `mk_op32` Refinement -/

private def rvAluOpTag : RvAluOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4
  | .sll => 5 | .srl => 6 | .sra => 7 | .slt => 8 | .sltu => 9

private def rvAluOpOfTag : Nat → RvAluOp
  | 0 => .add | 1 => .sub | 2 => .and | 3 => .or | 4 => .xor
  | 5 => .sll | 6 => .srl | 7 => .sra | 8 => .slt | _ => .sltu

private theorem rvAluOpTag_inj {a b : RvAluOp} (h : rvAluOpTag a = rvAluOpTag b) : a = b := by
  have h1 := congrArg rvAluOpOfTag h
  cases a <;> cases b <;> first | rfl | (simp [rvAluOpTag, rvAluOpOfTag] at h1)

private theorem rvAluOp_disc_val (a : RAluOp) :
    (a.read_discriminant).val = Int.ofNat (rvAluOpTag (liftRvAluOp a)) := by
  cases a <;> simp [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.RvAluOp.read_discriminant,
    rvAluOpTag, liftRvAluOp]

theorem rvAluOp_eq_spec (a b : RAluOp) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.RvAluOp.Insts.CoreCmpPartialEqRvAluOp.eq a b =
      ok (liftRvAluOp a == liftRvAluOp b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.RvAluOp.Insts.CoreCmpPartialEqRvAluOp.eq
  dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, isize_val_eq_iff_v2, rvAluOp_disc_val, rvAluOp_disc_val]
  exact ⟨fun h => rvAluOpTag_inj (Int.ofNat.inj h), fun h => by rw [h]⟩

private def sym32Tag : Sym32 → Nat
  | .const _ => 0 | .paramLo _ => 1 | .paramHi _ => 2 | .effLo _ => 3
  | .effHi _ => 4 | .memBase => 5 | .op _ _ _ => 6

private theorem sym32_disc_val (a : RSym32) :
    (a.read_discriminant).val = Int.ofNat (sym32Tag (liftSym32 a)) := by
  cases a <;> simp [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32.read_discriminant,
    sym32Tag, liftSym32]

theorem sym32_eq_spec (a b : RSym32) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32.Insts.CoreCmpPartialEqSym32.eq a b =
      ok (liftSym32 a == liftSym32 b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32.Insts.CoreCmpPartialEqSym32.eq
  dsimp only
  by_cases hdisc : a.read_discriminant = b.read_discriminant
  · have htag : sym32Tag (liftSym32 a) = sym32Tag (liftSym32 b) := by
      have hv := (isize_val_eq_iff_v2 _ _).mp hdisc
      rw [sym32_disc_val, sym32_disc_val] at hv
      exact Int.ofNat.inj hv
    simp only [hdisc, ↓reduceIte]
    cases a <;> cases b <;> simp only [liftSym32, sym32Tag] at htag ⊢
    all_goals first
      | omega
      | (simp only [lift, core.cmp.impls.PartialEqU32.eq, ok.injEq];
         apply Bool.eq_iff_iff.mpr; simp [decide_eq_true_eq, u32ToUInt32_inj, uscalar_eq_iff])
      | (rename_i op1 l1 r1 op2 l2 r2
         simp only [lift, bind_ok, core.cmp.impls.PartialEqU32.eq]
         by_cases hl : l1 = l2
         · subst hl
           simp only [decide_true, ↓reduceIte]
           by_cases hr : r1 = r2
           · subst hr
             simp only [decide_true, ↓reduceIte, rvAluOp_eq_spec, ok.injEq]
             cases hop : (liftRvAluOp op1 == liftRvAluOp op2)
             · have hne : liftRvAluOp op1 ≠ liftRvAluOp op2 := fun he => by simp [he] at hop
               have hneS : Sym32.op (liftRvAluOp op1) l1.val r1.val ≠ Sym32.op (liftRvAluOp op2) l1.val r1.val :=
                 fun he => by injection he with h1; exact hne h1
               simp [beq_false_of_ne hneS]
             · have heq := beq_iff_eq.mp hop; simp [heq]
           · have hne : r1.val ≠ r2.val := fun hv => hr (UScalar.eq_of_val_eq hv)
             simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq]
             symm; exact beq_false_of_ne (fun he => by injection he with _ _ h3; exact hne h3)
         · have hne : l1.val ≠ l2.val := fun hv => hl (UScalar.eq_of_val_eq hv)
           simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq]
           symm; exact beq_false_of_ne (fun he => by injection he with _ h2 _; exact hne h2))
  · have htag : sym32Tag (liftSym32 a) ≠ sym32Tag (liftSym32 b) := by
      intro he; apply hdisc; apply (isize_val_eq_iff_v2 _ _).mpr
      rw [sym32_disc_val, sym32_disc_val, he]
    simp only [hdisc, ↓reduceIte, ok.injEq]
    symm; exact beq_false_of_ne (fun he => htag (congrArg sym32Tag he))

theorem get_sym32_spec (a : RSymArena) (id : Std.U32) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.get_sym32 a id = ok o ∧
      o.map liftSym32 = (liftSym32Arena a)[id.val]? := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.get_sym32
  simp only [lift, bind_ok]
  have hid : (UScalar.cast .Usize id).val = id.val := u32_cast_usize_val id
  by_cases hge : (UScalar.cast .Usize id) ≥ alloc.vec.Vec.len a.nodes
  · have hge' : a.nodes.val.length ≤ id.val := by
      have : (alloc.vec.Vec.len a.nodes).val ≤ (UScalar.cast .Usize id).val := hge
      rw [vec_len_val, hid] at this; exact this
    refine ⟨none, by simp [hge], ?_⟩
    simp [liftSym32Arena, List.getElem?_eq_none hge']
  · have hlt : id.val < a.nodes.val.length := by
      have : ¬((alloc.vec.Vec.len a.nodes).val ≤ (UScalar.cast .Usize id).val) := hge
      rw [vec_len_val, hid] at this; omega
    have hg : a.nodes.val[(UScalar.cast .Usize id).val]? = some (a.nodes.val[id.val]'hlt) := by
      rw [hid, List.getElem?_eq_getElem hlt]
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RSym32) a.nodes
        (UScalar.cast .Usize id) = ok (a.nodes.val[id.val]'hlt) := by
      simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, vec_slice_val, hid,
        List.getElem?_eq_getElem hlt]
    refine ⟨some (a.nodes.val[id.val]'hlt), by simp [hge, hidx], ?_⟩
    simp [liftSym32Arena, List.getElem?_map, List.getElem?_eq_getElem hlt]

theorem get_node_slice_spec (nodes : Slice RSym32) (id : Std.U32) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.get_node_slice nodes id = ok o ∧
      o.map liftSym32 = (nodes.val.map liftSym32)[id.val]? := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.get_node_slice
  simp only [lift, bind_ok]
  have hid : (UScalar.cast .Usize id).val = id.val := u32_cast_usize_val id
  by_cases hlt : (UScalar.cast .Usize id) < Slice.len nodes
  · have hlt' : id.val < nodes.val.length := by
      have : (UScalar.cast .Usize id).val < (Slice.len nodes).val := hlt
      rw [slice_len_val, hid] at this; exact this
    have hg : nodes.val[(UScalar.cast .Usize id).val]? = some (nodes.val[id.val]'hlt') := by
      rw [hid, List.getElem?_eq_getElem hlt']
    have hidx : Slice.index_usize nodes (UScalar.cast .Usize id) = ok (nodes.val[id.val]'hlt') := by
      simp [Slice.index_usize, hid, List.getElem?_eq_getElem hlt']
    refine ⟨some (nodes.val[id.val]'hlt'), by simp [hlt, hidx], ?_⟩
    simp [List.getElem?_map, List.getElem?_eq_getElem hlt']
  · have hge' : nodes.val.length ≤ id.val := by
      have : ¬((UScalar.cast .Usize id).val < (Slice.len nodes).val) := hlt
      rw [slice_len_val, hid] at this; omega
    refine ⟨none, by simp [hlt], ?_⟩
    simp [List.getElem?_eq_none hge']

theorem is_mem_base_opt_spec (o : Option RSym32) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_mem_base_opt o =
      ok (isMemBaseOpt (o.map liftSym32)) := by
  cases o with
  | none => rfl
  | some s => cases s <;> rfl

theorem is_const_sym32_spec (o : Option RSym32) :
    ∃ r, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_const_sym32 o = ok r ∧
      r.map u32ToUInt32 = isConstSym32 (o.map liftSym32) := by
  cases o with
  | none => exact ⟨none, rfl, rfl⟩
  | some s => cases s with
    | Const v => exact ⟨some v, rfl, rfl⟩
    | _ => exact ⟨none, rfl, rfl⟩

theorem opt_u32_eq_spec (o : Option Std.U32) (e : Std.U32) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.opt_u32_eq o e =
      ok (o.map u32ToUInt32 == some (u32ToUInt32 e)) := by
  cases o with
  | none => rfl
  | some v =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.opt_u32_eq
      dsimp only; congr 1
      apply Bool.eq_iff_iff.mpr
      simp [decide_eq_true_eq, u32ToUInt32_inj]

theorem is_comm_rv_alu_spec (op : RAluOp) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_comm_rv_alu op =
      ok (isCommRvAlu (liftRvAluOp op)) := by
  cases op <;> rfl

theorem choose_u32_spec (c : Bool) (a b : Std.U32) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.choose_u32 c a b =
      ok (if c then a else b) := by
  cases c <;> rfl

theorem is_opt_mem_base_spec (a : RSymArena) (o : Option Std.U32) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_opt_mem_base a o =
      ok (match o with | some id => (liftSym32Arena a)[id.val]? == some .memBase | none => false) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_opt_mem_base
  cases o with
  | none => rfl
  | some id =>
      dsimp only
      rcases get_sym32_spec a id with ⟨nd, hnd, hndEq⟩
      rw [hnd, bind_ok]
      cases nd with
      | none => rw [← hndEq]; rfl
      | some s =>
          rw [← hndEq]
          cases s <;> rfl

theorem find_sym32_at_spec (nodes : Slice RSym32) (target : RSym32)
    (hLen : nodes.val.length < 2 ^ 32) :
    ∀ (n : Nat) (i : Std.Usize) (o : Option Std.U32),
      nodes.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.find_sym32_at nodes target i = ok o →
      o.map (fun x => x.val) = findSym32At (nodes.val.map liftSym32) (liftSym32 target) i.val := by
  intro n
  induction n with
  | zero =>
      intro i o hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.find_sym32_at] at h
      have hge : i ≥ Slice.len nodes := by
        change (Slice.len nodes).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [findSym32At_eq]
      have hnot : ¬(i.val < (nodes.val.map liftSym32).length) := by simp; omega
      simp only [hnot, ↓reduceDIte]; rfl
  | succ k ih =>
      intro i o hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.find_sym32_at] at h
      have hlt : i.val < nodes.val.length := by omega
      have hnotge : ¬(i ≥ Slice.len nodes) := by
        change ¬((Slice.len nodes).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨s, hs, h⟩
      have ⟨_, hgs⟩ := slice_index_ok hs
      rw [sym32_eq_spec, bind_ok] at h
      rw [findSym32At_eq]
      have hltM : i.val < (nodes.val.map liftSym32).length := by simp [hlt]
      simp only [hltM, ↓reduceDIte]
      have hgetM : (nodes.val.map liftSym32)[i.val]'hltM = liftSym32 s := by
        have h1 : (nodes.val.map liftSym32)[i.val]? = some (liftSym32 s) := by
          simp [List.getElem?_map, hgs]
        rw [List.getElem?_eq_getElem hltM] at h1
        exact Option.some.inj h1
      rw [hgetM]
      cases heq : (liftSym32 s == liftSym32 target) with
      | true =>
          simp only [heq, ↓reduceIte, lift, bind_ok, ok.injEq] at h ⊢
          subst h
          simp [usize_cast_u32_val (x := i) (by omega)]
      | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
          have hi2v := uscalar_add_ok hi2
          have hih := ih i2 o (by rw [hi2v]; change nodes.val.length - (i.val + 1) = k; omega) hrec
          rw [hi2v] at hih; exact hih

theorem intern32_mono {a a' : RSymArena} {nd : RSym32} {id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 a nd = ok (id, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 at h
  rcases ok_bind_elim h with ⟨o, _, h1⟩
  cases o with
  | some idx =>
      simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
  | none =>
      simp only [lift, bind_ok] at h1
      rcases ok_bind_elim h1 with ⟨v, hv, h2⟩
      simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩
      rw [vec_push_ok hv]; simp

theorem intern32_spec {a a' : RSymArena} {nd : RSym32} {id : Std.U32}
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 a nd = ok (id, a')) :
    (liftSym32Arena a', id.val) = arenaIntern32 (liftSym32Arena a) (liftSym32 nd) ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    id.val < a'.nodes.val.length := by
  have hmono := intern32_mono h
  have hLenA : a.nodes.val.length < 2 ^ 32 := by omega
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hf := find_sym32_at_spec a.nodes.slice nd (by simpa using hLenA) a.nodes.val.length 0#usize o (by simp) ho
  have h0u : (0#usize).val = 0 := rfl
  simp only [vec_slice_val, h0u] at hf
  unfold arenaIntern32 liftSym32Arena
  rw [← hf]
  cases o with
  | some idx =>
      simp only [Option.map_some, ok.injEq, Prod.mk.injEq] at h1 ⊢
      rcases h1 with ⟨rfl, rfl⟩
      have hSome : findSym32At (liftSym32Arena a) (liftSym32 nd) 0 = some idx.val := by
        simpa [liftSym32Arena] using hf.symm
      have hlt : idx.val < (liftSym32Arena a).length := by
        have := (arenaIntern32_spec (nodes := liftSym32Arena a) (nd := .const 0))
        -- Direct bound from findSym32At
        clear this
        have hgo : ∀ (nodes : List Sym32) (t : Sym32) (i k : Nat),
            findSym32At nodes t i = some k → k < nodes.length := by
          intro nodes t i
          induction hrem : nodes.length - i generalizing i with
          | zero =>
              intro k hk; rw [findSym32At_eq] at hk
              have hni : ¬(i < nodes.length) := by omega
              simp [hni] at hk
          | succ m ihm =>
              intro k hk; rw [findSym32At_eq] at hk
              have hlt' : i < nodes.length := by omega
              simp only [hlt', ↓reduceDIte] at hk
              split at hk
              · cases hk; exact hlt'
              · exact ihm (i + 1) (by omega) k hk
        exact hgo _ _ 0 idx.val hSome
      exact ⟨⟨rfl, rfl⟩, Nat.le_refl _, by simpa [liftSym32Arena] using hlt⟩
  | none =>
      simp only [Option.map_none, lift, bind_ok] at h1 ⊢
      rcases ok_bind_elim h1 with ⟨v, hv, h2⟩
      simp only [ok.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      have hvv := vec_push_ok hv
      have hcast : (UScalar.cast .U32 (alloc.vec.Vec.len a.nodes)).val = a.nodes.val.length :=
        usize_cast_u32_val (by rw [vec_len_val]; omega)
      refine ⟨?_, by rw [hvv]; simp, by rw [hcast, hvv]; simp⟩
      simp [hvv, hcast]

theorem c32_mono {a a' : RSymArena} {v id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.c32 a v = ok (id, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length :=
  intern32_mono h

theorem c32_refines {a a' : RSymArena} {v id : Std.U32}
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.c32 a v = ok (id, a')) :
    (liftSym32Arena a', id.val) = c32 (liftSym32Arena a) (u32ToUInt32 v) ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    id.val < a'.nodes.val.length :=
  intern32_spec hBound h

theorem eval_rv_alu_spec (op : RAluOp) (a b res : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.eval_rv_alu op a b = ok res) :
    u32ToUInt32 res = evalRvAlu (liftRvAluOp op) (u32ToUInt32 a) (u32ToUInt32 b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.eval_rv_alu at h
  simp only [lift, bind_ok] at h
  unfold evalRvAlu
  cases op with
  | Add => simp only [ok.injEq] at h; subst h; exact u32ToUInt32_wrapping_add a b
  | Sub => simp only [ok.injEq] at h; subst h; exact u32ToUInt32_wrapping_sub a b
  | And => simp only [ok.injEq] at h; subst h; exact u32ToUInt32_and a b
  | Or  => simp only [ok.injEq] at h; subst h; exact u32ToUInt32_or a b
  | Xor => simp only [ok.injEq] at h; subst h; exact u32ToUInt32_xor a b
  | Sll =>
      have ⟨_, he⟩ := u32_shl_u32_eq h
      rw [he, u32ToUInt32_and]; rfl
  | Srl =>
      have ⟨_, he⟩ := u32_shr_u32_eq h
      rw [he, u32ToUInt32_and]; rfl
  | Sra =>
      dsimp only [liftRvAluOp, sra32]
      have hshEq : u32ToUInt32 (b &&& 31#u32) = u32ToUInt32 b &&& 31 := by rw [u32ToUInt32_and]; rfl
      by_cases h0 : (b &&& 31#u32) = 0#u32
      · have h0' : (u32ToUInt32 b &&& 31 == 0) = true := by
          rw [← hshEq, h0]; rfl
        simp only [h0, ↓reduceIte, ok.injEq] at h; subst h
        simp [h0']
      · have h0' : (u32ToUInt32 b &&& 31 == 0) = false :=
          beq_false_of_ne (fun he => h0 (u32ToUInt32_inj.mp (hshEq.trans he)))
        simp only [h0, ↓reduceIte] at h
        simp only [h0', Bool.false_eq_true, ↓reduceIte]
        by_cases hmsb : ((a &&& 2147483648#u32) != 0#u32) = true
        · have hmsb' : ((u32ToUInt32 a &&& 0x80000000) != 0) = true := by
            have := (u32_bne_zero_iff _).mp hmsb; rw [u32ToUInt32_and] at this; exact this
          simp only [hmsb, ↓reduceIte] at h
          simp only [hmsb', ↓reduceIte]
          rcases ok_bind_elim h with ⟨i1, hi1, h⟩
          rcases ok_bind_elim h with ⟨i3, hi3, h⟩
          rcases ok_bind_elim h with ⟨i4, hi4, h⟩
          simp only [ok.injEq] at h; subst h
          have h1 := (u32_shr_u32_eq hi1).2
          have ⟨hle, h3v⟩ := uscalar_sub_ok hi3
          have h4 := (u32_shl_u32_eq hi4).2
          have h3eq : u32ToUInt32 i3 = 32 - (u32ToUInt32 b &&& 31) := by
            rw [← hshEq]
            apply u32_eq_of_toNat_eq
            rw [u32ToUInt32_toNat, h3v, UInt32.toNat_sub_of_le]
            · rfl
            · rw [UInt32.le_iff_toNat_le, u32ToUInt32_toNat]; exact hle
          rw [u32ToUInt32_or, h1, h4, hshEq, h3eq, u32ToUInt32_complement]; rfl
        · have hmsb' : ((u32ToUInt32 a &&& 0x80000000) != 0) = false := by
            cases hc : ((u32ToUInt32 a &&& 0x80000000) != 0)
            · rfl
            · exfalso; apply hmsb; apply (u32_bne_zero_iff _).mpr; rw [u32ToUInt32_and]; exact hc
          simp only [hmsb] at h
          simp only [hmsb', Bool.false_eq_true, ↓reduceIte]
          have h1 := (u32_shr_u32_eq h).2
          rw [h1, hshEq]
  | Slt =>
      dsimp only [liftRvAluOp, slt32] at h ⊢
      have hltIff : ((a ^^^ 2147483648#u32) < (b ^^^ 2147483648#u32)) ↔
          ((u32ToUInt32 a ^^^ 0x80000000) < (u32ToUInt32 b ^^^ 0x80000000)) := by
        have ha : u32ToUInt32 (a ^^^ 2147483648#u32) = u32ToUInt32 a ^^^ 0x80000000 := u32ToUInt32_xor _ _
        have hb : u32ToUInt32 (b ^^^ 2147483648#u32) = u32ToUInt32 b ^^^ 0x80000000 := u32ToUInt32_xor _ _
        rw [← ha, ← hb, u32ToUInt32_lt]; rfl
      split at h
      · rename_i hlt; simp only [ok.injEq] at h; subst h
        have hlt' : (u32ToUInt32 a ^^^ 0x80000000) < (u32ToUInt32 b ^^^ 0x80000000) := hltIff.mp hlt
        simp only [hlt']; rfl
      · rename_i hge; simp only [ok.injEq] at h; subst h
        have hge' : ¬((u32ToUInt32 a ^^^ 0x80000000) < (u32ToUInt32 b ^^^ 0x80000000)) :=
          fun hc => hge (hltIff.mpr hc)
        simp only [hge']; rfl
  | Sltu =>
      dsimp only [liftRvAluOp] at h ⊢
      split at h
      · rename_i hlt; simp only [ok.injEq] at h; subst h
        have hlt' : u32ToUInt32 a < u32ToUInt32 b := (u32ToUInt32_lt a b).mpr hlt
        simp only [hlt', ↓reduceIte]; rfl
      · rename_i hge; simp only [ok.injEq] at h; subst h
        have hge' : ¬(u32ToUInt32 a < u32ToUInt32 b) := fun hc => hge ((u32ToUInt32_lt a b).mp hc)
        simp only [hge', ↓reduceIte]; rfl

theorem try_self_op32_spec (op : RAluOp) (lhs : Std.U32) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_self_op32 op lhs = ok o ∧
      o.map liftOp32Plan = trySelfOp32 (liftRvAluOp op) lhs.val := by
  cases op <;> exact ⟨_, rfl, rfl⟩

theorem try_left_zero_op32_spec (op : RAluOp) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_left_zero_op32 op = ok o ∧
      o.map liftOp32Plan = tryLeftZeroOp32 (liftRvAluOp op) := by
  cases op <;> exact ⟨_, rfl, rfl⟩

theorem try_right_const_op32_spec (op : RAluOp) (nl c : Std.U32) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_right_const_op32 op nl c = ok o ∧
      o.map liftOp32Plan = tryRightConstOp32 (liftRvAluOp op) nl.val (u32ToUInt32 c) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_right_const_op32 tryRightConstOp32
  have hc0 : (c = 0#u32) ↔ (u32ToUInt32 c == 0) = true := by
    rw [beq_iff_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => u32ToUInt32_inj.mp h⟩
  have hcf : (c = 4294967295#u32) ↔ (u32ToUInt32 c == 0xFFFFFFFF) = true := by
    rw [beq_iff_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => u32ToUInt32_inj.mp h⟩
  have hcm : ((c &&& 31#u32) = 0#u32) ↔ ((u32ToUInt32 c &&& 31) == 0) = true := by
    rw [beq_iff_eq, ← u32ToUInt32_inj, u32ToUInt32_and]; rfl
  cases op with
  | Add =>
      by_cases h : c = 0#u32
      · exact ⟨some (.Existing nl), by simp [h], by simp [hc0.mp h, liftOp32Plan, liftRvAluOp]⟩
      · have h' : (u32ToUInt32 c == 0) = false := Bool.eq_false_iff.mpr (fun ht => h (hc0.mpr ht))
        exact ⟨none, by simp [h], by simp [h', liftRvAluOp]⟩
  | Sub =>
      by_cases h : c = 0#u32
      · exact ⟨some (.Existing nl), by simp [h], by simp [hc0.mp h, liftOp32Plan, liftRvAluOp]⟩
      · have h' : (u32ToUInt32 c == 0) = false := Bool.eq_false_iff.mpr (fun ht => h (hc0.mpr ht))
        refine ⟨some (.ReassocConst nl (core.num.U32.wrapping_sub 0#u32 c)), by simp [h, lift, bind_ok], ?_⟩
        simp only [h', Bool.false_eq_true, ↓reduceIte, Option.map_some, liftOp32Plan, liftRvAluOp,
          u32ToUInt32_wrapping_sub]; rfl
  | And =>
      by_cases h0 : c = 0#u32
      · exact ⟨some (.Const 0#u32), by simp [h0], by simp [hc0.mp h0, liftOp32Plan, liftRvAluOp]; rfl⟩
      · have h0' : (u32ToUInt32 c == 0) = false := Bool.eq_false_iff.mpr (fun ht => h0 (hc0.mpr ht))
        by_cases hf : c = 4294967295#u32
        · exact ⟨some (.Existing nl), by simp [hf], by simp [h0', hcf.mp hf, liftOp32Plan, liftRvAluOp]⟩
        · have hf' : (u32ToUInt32 c == 0xFFFFFFFF) = false := Bool.eq_false_iff.mpr (fun ht => hf (hcf.mpr ht))
          exact ⟨none, by simp [h0, hf], by simp [h0', hf', liftRvAluOp]⟩
  | Or =>
      by_cases h0 : c = 0#u32
      · exact ⟨some (.Existing nl), by simp [h0], by simp [hc0.mp h0, liftOp32Plan, liftRvAluOp]⟩
      · have h0' : (u32ToUInt32 c == 0) = false := Bool.eq_false_iff.mpr (fun ht => h0 (hc0.mpr ht))
        by_cases hf : c = 4294967295#u32
        · exact ⟨some (.Const 4294967295#u32), by simp [hf], by simp [h0', hcf.mp hf, liftOp32Plan, liftRvAluOp]; rfl⟩
        · have hf' : (u32ToUInt32 c == 0xFFFFFFFF) = false := Bool.eq_false_iff.mpr (fun ht => hf (hcf.mpr ht))
          exact ⟨none, by simp [h0, hf], by simp [h0', hf', liftRvAluOp]⟩
  | Xor =>
      by_cases h : c = 0#u32
      · exact ⟨some (.Existing nl), by simp [h], by simp [hc0.mp h, liftOp32Plan, liftRvAluOp]⟩
      · have h' : (u32ToUInt32 c == 0) = false := Bool.eq_false_iff.mpr (fun ht => h (hc0.mpr ht))
        exact ⟨none, by simp [h], by simp [h', liftRvAluOp]⟩
  | Sll =>
      by_cases h : (c &&& 31#u32) = 0#u32
      · exact ⟨some (.Existing nl), by simp [h, lift, bind_ok], by simp [hcm.mp h, liftOp32Plan, liftRvAluOp]⟩
      · have h' : ((u32ToUInt32 c &&& 31) == 0) = false := Bool.eq_false_iff.mpr (fun ht => h (hcm.mpr ht))
        exact ⟨none, by simp [h, lift, bind_ok], by simp [h', liftRvAluOp]⟩
  | Srl =>
      by_cases h : (c &&& 31#u32) = 0#u32
      · exact ⟨some (.Existing nl), by simp [h, lift, bind_ok], by simp [hcm.mp h, liftOp32Plan, liftRvAluOp]⟩
      · have h' : ((u32ToUInt32 c &&& 31) == 0) = false := Bool.eq_false_iff.mpr (fun ht => h (hcm.mpr ht))
        exact ⟨none, by simp [h, lift, bind_ok], by simp [h', liftRvAluOp]⟩
  | Sra =>
      by_cases h : (c &&& 31#u32) = 0#u32
      · exact ⟨some (.Existing nl), by simp [h, lift, bind_ok], by simp [hcm.mp h, liftOp32Plan, liftRvAluOp]⟩
      · have h' : ((u32ToUInt32 c &&& 31) == 0) = false := Bool.eq_false_iff.mpr (fun ht => h (hcm.mpr ht))
        exact ⟨none, by simp [h, lift, bind_ok], by simp [h', liftRvAluOp]⟩
  | Slt => exact ⟨none, rfl, rfl⟩
  | Sltu => exact ⟨none, rfl, rfl⟩

theorem try_reassoc_add_op32_spec (nodes : Slice RSym32)
    (nln : Option RSym32) (nr : Std.U32) (nrn : Option RSym32) :
    ∃ o, magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn = ok o ∧
      o.map liftOp32Plan =
        tryReassocAddOp32 (nodes.val.map liftSym32) (nln.map liftSym32) nr.val (nrn.map liftSym32) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 tryReassocAddOp32
  cases nln with
  | none => exact ⟨none, rfl, rfl⟩
  | some s =>
      cases s with
      | Op rao innerL innerR =>
          cases rao with
          | Add =>
              rcases get_node_slice_spec nodes innerL with ⟨ol, hol, holEq⟩
              rcases get_node_slice_spec nodes innerR with ⟨or_, hor, horEq⟩
              rcases is_const_sym32_spec or_ with ⟨c1o, hc1o, hc1Eq⟩
              rcases is_const_sym32_spec nrn with ⟨c2o, hc2o, hc2Eq⟩
              simp only [Option.map_some, liftSym32, liftRvAluOp, hol, bind_ok,
                is_mem_base_opt_spec, holEq]
              cases hmbL : isMemBaseOpt (nodes.val.map liftSym32)[innerL.val]? with
              | true =>
                  simp only [↓reduceIte, Bool.true_and]
                  cases hmbR : isMemBaseOpt (nrn.map liftSym32) with
                  | false =>
                      exact ⟨some (.ReassocMem innerL innerR nr), by simp, by simp [liftOp32Plan]⟩
                  | true =>
                      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hor, bind_ok, hc1o, hc2o]
                      rw [← horEq, ← hc1Eq, ← hc2Eq]
                      cases c1o with
                      | none => exact ⟨none, rfl, rfl⟩
                      | some c1 =>
                          cases c2o with
                          | none => exact ⟨none, rfl, rfl⟩
                          | some c2 =>
                              refine ⟨some (.ReassocConst innerL (core.num.U32.wrapping_add c1 c2)),
                                by simp [lift, bind_ok], ?_⟩
                              simp [liftOp32Plan, u32ToUInt32_wrapping_add]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, hor, bind_ok, hc1o, hc2o]
                  rw [← horEq, ← hc1Eq, ← hc2Eq]
                  cases c1o with
                  | none => exact ⟨none, rfl, rfl⟩
                  | some c1 =>
                      cases c2o with
                      | none => exact ⟨none, rfl, rfl⟩
                      | some c2 =>
                          refine ⟨some (.ReassocConst innerL (core.num.U32.wrapping_add c1 c2)),
                            by simp [lift, bind_ok], ?_⟩
                          simp [liftOp32Plan, u32ToUInt32_wrapping_add]
          | _ => exact ⟨none, rfl, rfl⟩
      | _ => exact ⟨none, rfl, rfl⟩

private theorem plan_op32_tail_spec (nodes : Slice RSym32) (op : RAluOp)
    (lhs rhs : Std.U32) (ln rn : Option RSym32) (o o1 : Option Std.U32) (res : ROp32Plan)
    (hln : ln.map liftSym32 = (nodes.val.map liftSym32)[lhs.val]?)
    (hrn : rn.map liftSym32 = (nodes.val.map liftSym32)[rhs.val]?)
    (ho  : o.map u32ToUInt32 = isConstSym32 (ln.map liftSym32))
    (ho1 : o1.map u32ToUInt32 = isConstSym32 (rn.map liftSym32))
    (h : (do
      let b ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.RvAluOp.Insts.CoreCmpPartialEqRvAluOp.eq
        op magnetite_ir_v2.magnetite_v2_validator.rv32i_val.RvAluOp.Add
      let swap_mem ←
        if b then do
          let b1 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_mem_base_opt rn
          if b1 then
            let b2 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_mem_base_opt ln
            ok (¬ b2)
          else ok false
        else ok false
      let b1 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_comm_rv_alu op
      let do_swap ←
        if b1 then
          let b2 := core.option.Option.is_some o
          if b2 then ok (core.option.Option.is_none o1) else ok false
        else ok false
      let do_swap1 ← if swap_mem then ok true else ok do_swap
      let nl ← if do_swap1 then ok rhs else ok lhs
      let nr ← if do_swap1 then ok lhs else ok rhs
      let nln ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.get_node_slice nodes nl
      let nrn ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.get_node_slice nodes nr
      let o3 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_const_sym32 nrn
      match o3 with
      | none =>
        let o4 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_const_sym32 nln
        let b2 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.opt_u32_eq o4 0#u32
        if b2 then
          let o5 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_left_zero_op32 op
          match o5 with
          | none =>
            if b then
              let o6 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn
              match o6 with
              | none => ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
              | some p => ok p
            else ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
          | some p => ok p
        else
          if b then
            let o5 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn
            match o5 with
            | none => ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
            | some p => ok p
          else ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
      | some c =>
        let o4 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_right_const_op32 op nl c
        match o4 with
        | none =>
          let o5 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_const_sym32 nln
          let b2 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.opt_u32_eq o5 0#u32
          if b2 then
            let o6 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_left_zero_op32 op
            match o6 with
            | none =>
              if b then
                let o7 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn
                match o7 with
                | none => ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
                | some p => ok p
              else ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
            | some p => ok p
          else
            if b then
              let o6 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn
              match o6 with
              | none => ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
              | some p => ok p
            else ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
        | some p => ok p) = ok res) :
    liftOp32Plan res =
      let swapMem := (liftRvAluOp op == .add) && isMemBaseOpt (nodes.val.map liftSym32)[rhs.val]? &&
        !isMemBaseOpt (nodes.val.map liftSym32)[lhs.val]?
      let swapComm := isCommRvAlu (liftRvAluOp op) &&
        (isConstSym32 (nodes.val.map liftSym32)[lhs.val]?).isSome &&
        (isConstSym32 (nodes.val.map liftSym32)[rhs.val]?).isNone
      let doSwap := swapMem || swapComm
      let nl := if doSwap then rhs.val else lhs.val
      let nr := if doSwap then lhs.val else rhs.val
      let nln := (nodes.val.map liftSym32)[nl]?
      let nrn := (nodes.val.map liftSym32)[nr]?
      match (match isConstSym32 nrn with | some c => tryRightConstOp32 (liftRvAluOp op) nl c | none => none) with
      | some p => p
      | none =>
          match (if isConstSym32 nln == some 0 then tryLeftZeroOp32 (liftRvAluOp op) else none) with
          | some p => p
          | none =>
              match (if liftRvAluOp op == .add then tryReassocAddOp32 (nodes.val.map liftSym32) nln nr nrn else none) with
              | some p => p
              | none => .node (liftRvAluOp op) nl nr := by
  have hAddL : liftRvAluOp .Add = .add := rfl
  simp only [rvAluOp_eq_spec, hAddL, is_mem_base_opt_spec, is_comm_rv_alu_spec, bind_ok] at h
  have hIsSome : core.option.Option.is_some o = (isConstSym32 (nodes.val.map liftSym32)[lhs.val]?).isSome := by
    rw [← hln, ← ho]; cases o <;> rfl
  have hIsNone : core.option.Option.is_none o1 = (isConstSym32 (nodes.val.map liftSym32)[rhs.val]?).isNone := by
    rw [← hrn, ← ho1]; cases o1 <;> rfl
  have hSwapMem :
      ((if (liftRvAluOp op == .add) = true then
        if isMemBaseOpt (rn.map liftSym32) = true then ok (decide (¬isMemBaseOpt (ln.map liftSym32) = true)) else ok false
      else ok false) : Result Bool) =
      ok (((liftRvAluOp op == .add) && isMemBaseOpt (nodes.val.map liftSym32)[rhs.val]? &&
        !isMemBaseOpt (nodes.val.map liftSym32)[lhs.val]?)) := by
    rw [hln, hrn]
    cases liftRvAluOp op == .add <;> cases isMemBaseOpt (nodes.val.map liftSym32)[rhs.val]? <;>
      cases isMemBaseOpt (nodes.val.map liftSym32)[lhs.val]? <;> rfl
  have hSwapComm :
      ((if isCommRvAlu (liftRvAluOp op) = true then
        if core.option.Option.is_some o = true then ok (core.option.Option.is_none o1) else ok false
      else ok false) : Result Bool) =
      ok (isCommRvAlu (liftRvAluOp op) &&
        (isConstSym32 (nodes.val.map liftSym32)[lhs.val]?).isSome &&
        (isConstSym32 (nodes.val.map liftSym32)[rhs.val]?).isNone) := by
    rw [hIsSome, hIsNone]
    cases isCommRvAlu (liftRvAluOp op) <;>
      cases (isConstSym32 (nodes.val.map liftSym32)[lhs.val]?).isSome <;>
      cases (isConstSym32 (nodes.val.map liftSym32)[rhs.val]?).isNone <;> rfl
  rw [hSwapMem, bind_ok, hSwapComm, bind_ok] at h
  set sm := ((liftRvAluOp op == .add) && isMemBaseOpt (nodes.val.map liftSym32)[rhs.val]? &&
    !isMemBaseOpt (nodes.val.map liftSym32)[lhs.val]?)
  set sc := (isCommRvAlu (liftRvAluOp op) &&
    (isConstSym32 (nodes.val.map liftSym32)[lhs.val]?).isSome &&
    (isConstSym32 (nodes.val.map liftSym32)[rhs.val]?).isNone)
  have hOr : (if sm = true then ok true else ok sc) = ok (sm || sc) := by cases sm <;> rfl
  rw [hOr, bind_ok] at h
  set ds := sm || sc
  have hNl : (if ds = true then ok rhs else ok lhs) = ok (if ds then rhs else lhs) := by cases ds <;> rfl
  have hNr : (if ds = true then ok lhs else ok rhs) = ok (if ds then lhs else rhs) := by cases ds <;> rfl
  rw [hNl, hNr, bind_ok, bind_ok] at h
  set nl := if ds then rhs else lhs
  set nr := if ds then lhs else rhs
  have hNlV : nl.val = if ds then rhs.val else lhs.val := by cases hds : ds <;> simp [nl, hds]
  have hNrV : nr.val = if ds then lhs.val else rhs.val := by cases hds : ds <;> simp [nr, hds]
  dsimp only
  rw [← hNlV, ← hNrV]
  rcases get_node_slice_spec nodes nl with ⟨nln, hnln, hnlnEq⟩
  rcases get_node_slice_spec nodes nr with ⟨nrn, hnrn, hnrnEq⟩
  rcases is_const_sym32_spec nrn with ⟨o3, ho3, ho3Eq⟩
  rcases is_const_sym32_spec nln with ⟨o4, ho4, ho4Eq⟩
  rcases try_left_zero_op32_spec op with ⟨o5, ho5, ho5Eq⟩
  rcases try_reassoc_add_op32_spec nodes nln nr nrn with ⟨o6, ho6, ho6Eq⟩
  rw [hnln, hnrn, bind_ok, bind_ok, ho3, bind_ok] at h
  rw [← hnlnEq, ← hnrnEq, ← ho3Eq, ← ho4Eq, ← ho5Eq, ← ho6Eq]
  have hTail : ∀ (hT : (do
      let o4' ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.is_const_sym32 nln
      let b2 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.opt_u32_eq o4' 0#u32
      if b2 then
        let o5' ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_left_zero_op32 op
        match o5' with
        | none =>
          if (liftRvAluOp op == .add) = true then
            let o6' ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn
            match o6' with
            | none => ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
            | some p => ok p
          else ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
        | some p => ok p
      else
        if (liftRvAluOp op == .add) = true then
          let o6' ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.try_reassoc_add_op32 nodes nln nr nrn
          match o6' with
          | none => ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)
          | some p => ok p
        else ok (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Op32Plan.Node op nl nr)) = ok res),
      liftOp32Plan res =
        match (if o4.map u32ToUInt32 == some 0 then o5.map liftOp32Plan else none) with
        | some p => p
        | none =>
            match (if liftRvAluOp op == .add then o6.map liftOp32Plan else none) with
            | some p => p
            | none => .node (liftRvAluOp op) nl.val nr.val := by
    intro hT
    rw [ho4, bind_ok, opt_u32_eq_spec, bind_ok] at hT
    have h0Eq : u32ToUInt32 0#u32 = 0 := rfl
    rw [h0Eq] at hT
    cases hZ : (o4.map u32ToUInt32 == some 0) with
    | true =>
        simp only [hZ, ↓reduceIte, ho5, bind_ok] at hT ⊢
        cases o5 with
        | some p => simp only [ok.injEq] at hT; subst hT; rfl
        | none =>
            simp only [Option.map_none]
            cases hAdd : (liftRvAluOp op == .add) with
            | true =>
                simp only [hAdd, ↓reduceIte, ho6, bind_ok] at hT ⊢
                cases o6 with
                | some p => simp only [ok.injEq] at hT; subst hT; rfl
                | none => simp only [ok.injEq] at hT; subst hT; rfl
            | false =>
                simp only [hAdd, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hT ⊢
                subst hT; rfl
    | false =>
        simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hT ⊢
        cases hAdd : (liftRvAluOp op == .add) with
        | true =>
            simp only [hAdd, ↓reduceIte, ho6, bind_ok] at hT ⊢
            cases o6 with
            | some p => simp only [ok.injEq] at hT; subst hT; rfl
            | none => simp only [ok.injEq] at hT; subst hT; rfl
        | false =>
            simp only [hAdd, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hT ⊢
            subst hT; rfl
  cases o3 with
  | none => exact hTail h
  | some c =>
      dsimp only at h
      rcases try_right_const_op32_spec op nl c with ⟨oRC, hoRC, hoRCEq⟩
      rw [hoRC, bind_ok] at h
      simp only [Option.map_some, ← hoRCEq]
      cases oRC with
      | some p => simp only [ok.injEq] at h; subst h; rfl
      | none => exact hTail h

private theorem planOp32_not_both_const (ns : List Sym32) (op : RvAluOp) (lhs rhs : Nat)
    (hnb : ∀ a b, isConstSym32 ns[lhs]? = some a → isConstSym32 ns[rhs]? = some b → False) :
    planOp32 ns op lhs rhs =
      match if lhs == rhs then trySelfOp32 op lhs else none with
      | some p => p
      | none =>
          let swapMem := (op == .add) && isMemBaseOpt ns[rhs]? && !isMemBaseOpt ns[lhs]?
          let swapComm := isCommRvAlu op && (isConstSym32 ns[lhs]?).isSome && (isConstSym32 ns[rhs]?).isNone
          let doSwap := swapMem || swapComm
          let nl := if doSwap then rhs else lhs
          let nr := if doSwap then lhs else rhs
          let nln := ns[nl]?
          let nrn := ns[nr]?
          match (match isConstSym32 nrn with | some c => tryRightConstOp32 op nl c | none => none) with
          | some p => p
          | none =>
              match (if isConstSym32 nln == some 0 then tryLeftZeroOp32 op else none) with
              | some p => p
              | none =>
                  match (if op == .add then tryReassocAddOp32 ns nln nr nrn else none) with
                  | some p => p
                  | none => .node op nl nr := by
  unfold planOp32; dsimp only
  cases h1 : isConstSym32 ns[lhs]? with
  | none => rfl
  | some a =>
      cases h2 : isConstSym32 ns[rhs]? with
      | none => rfl
      | some b => exact False.elim (hnb a b h1 h2)

theorem plan_op32_spec (nodes : Slice RSym32) (op : RAluOp) (lhs rhs : Std.U32) {res : ROp32Plan}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.plan_op32 nodes op lhs rhs = ok res) :
    liftOp32Plan res = planOp32 (nodes.val.map liftSym32) (liftRvAluOp op) lhs.val rhs.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.plan_op32 at h
  rcases get_node_slice_spec nodes lhs with ⟨ln, hln, hlnEq⟩
  rcases get_node_slice_spec nodes rhs with ⟨rn, hrn, hrnEq⟩
  rcases is_const_sym32_spec ln with ⟨o, ho, hoEq⟩
  rcases is_const_sym32_spec rn with ⟨o1, ho1, ho1Eq⟩
  rw [hln, bind_ok, hrn, bind_ok, ho, bind_ok, ho1, bind_ok] at h
  cases o with
  | none =>
      rw [planOp32_not_both_const _ _ _ _ (fun a _ ha _ => by rw [← hlnEq, ← hoEq] at ha; cases ha)]
      by_cases hlr : lhs = rhs
      · subst hlr
        simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
        rcases try_self_op32_spec op lhs with ⟨o2, ho2, ho2Eq⟩
        rw [ho2, bind_ok] at h
        rw [← ho2Eq]
        cases o2 with
        | some p => simp only [Option.map_some, ok.injEq] at h ⊢; subst h; rfl
        | none =>
            simp only [Option.map_none]
            exact plan_op32_tail_spec nodes op lhs lhs ln rn none o1 res hlnEq hrnEq hoEq ho1Eq h
      · have hlrN : (lhs.val == rhs.val) = false := beq_false_of_ne (fun hv => hlr (UScalar.eq_of_val_eq hv))
        simp only [hlr, ↓reduceIte, hlrN, Bool.false_eq_true] at h ⊢
        exact plan_op32_tail_spec nodes op lhs rhs ln rn none o1 res hlnEq hrnEq hoEq ho1Eq h
  | some a =>
      cases o1 with
      | none =>
          rw [planOp32_not_both_const _ _ _ _ (fun _ b _ hb => by rw [← hrnEq, ← ho1Eq] at hb; cases hb)]
          by_cases hlr : lhs = rhs
          · subst hlr
            simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
            rcases try_self_op32_spec op lhs with ⟨o2, ho2, ho2Eq⟩
            rw [ho2, bind_ok] at h
            rw [← ho2Eq]
            cases o2 with
            | some p => simp only [Option.map_some, ok.injEq] at h ⊢; subst h; rfl
            | none =>
                simp only [Option.map_none]
                exact plan_op32_tail_spec nodes op lhs lhs ln rn (some a) none res hlnEq hrnEq hoEq ho1Eq h
          · have hlrN : (lhs.val == rhs.val) = false := beq_false_of_ne (fun hv => hlr (UScalar.eq_of_val_eq hv))
            simp only [hlr, ↓reduceIte, hlrN, Bool.false_eq_true] at h ⊢
            exact plan_op32_tail_spec nodes op lhs rhs ln rn (some a) none res hlnEq hrnEq hoEq ho1Eq h
      | some b =>
          unfold planOp32; dsimp only
          rw [← hlnEq, ← hrnEq, ← hoEq, ← ho1Eq]
          simp only [Option.map_some]
          rcases ok_bind_elim h with ⟨ev, hev, hok⟩
          simp only [ok.injEq] at hok; subst hok
          have hev' := eval_rv_alu_spec op a b ev hev
          simp [liftOp32Plan, hev']

/-! ### `mk_op32` Refinement via `fixpoint_induct` + `ok_imp_admissible` -/

private theorem planOp32_memBase_left {nodes : List Sym32} {mb rhs : Nat}
    (hMb : nodes[mb]? = some .memBase) :
    (planOp32 nodes .add mb rhs = .existing mb) ∨
    (planOp32 nodes .add mb rhs = .node .add mb rhs) := by
  unfold planOp32
  simp only [hMb, isConstSym32, isMemBaseOpt, Bool.not_true, Bool.and_false,
    Option.isSome_none, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hSelf : (if mb == rhs then trySelfOp32 .add mb else none) = none := by
    split <;> rfl
  rw [hSelf]; dsimp only
  cases hr : nodes[rhs]? with
  | none => right; simp [tryReassocAddOp32]
  | some s =>
      cases s with
      | const c =>
          dsimp only; unfold tryRightConstOp32; dsimp only
          cases hc : (c == 0) with
          | true => left; simp
          | false => right; simp [tryReassocAddOp32]
      | _ => right; simp [tryReassocAddOp32]

private theorem ite_none_eq_some {α : Type} {c : Bool} {x : Option α} {v : α}
    (h : (if c = true then x else none) = some v) : c = true ∧ x = some v := by
  cases c with
  | false => simp at h
  | true => simp at h; exact ⟨rfl, h⟩

private theorem match_opt_none_eq_some {α β : Type} {o : Option α} {f : α → Option β} {v : β}
    (h : (match o with | some a => f a | none => none) = some v) : ∃ a, o = some a ∧ f a = some v := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem trySelfOp32_ne_reassocMem (op : RvAluOp) (lhs mb off add : Nat) :
    trySelfOp32 op lhs ≠ some (.reassocMem mb off add) := by
  cases op <;> simp [trySelfOp32]

private theorem trySelfOp32_ne_reassocConst (op : RvAluOp) (lhs x : Nat) (s : UInt32) :
    trySelfOp32 op lhs ≠ some (.reassocConst x s) := by
  cases op <;> simp [trySelfOp32]

private theorem tryRightConstOp32_ne_reassocMem (op : RvAluOp) (nl : Nat) (c : UInt32) (mb off add : Nat) :
    tryRightConstOp32 op nl c ≠ some (.reassocMem mb off add) := by
  cases op <;> simp [tryRightConstOp32] <;> split_ifs <;> simp

private theorem tryLeftZeroOp32_ne_reassocMem (op : RvAluOp) (mb off add : Nat) :
    tryLeftZeroOp32 op ≠ some (.reassocMem mb off add) := by
  cases op <;> simp [tryLeftZeroOp32]

private theorem tryLeftZeroOp32_ne_reassocConst (op : RvAluOp) (x : Nat) (s : UInt32) :
    tryLeftZeroOp32 op ≠ some (.reassocConst x s) := by
  cases op <;> simp [tryLeftZeroOp32]

private theorem tryRightConstOp32_eq_reassocConst {op : RvAluOp} {nl : Nat} {c : UInt32} {x : Nat} {s : UInt32}
    (h : tryRightConstOp32 op nl c = some (.reassocConst x s)) :
    op = .sub ∧ x = nl := by
  cases op with
  | sub =>
      simp only [tryRightConstOp32] at h
      split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
  | _ =>
      simp only [tryRightConstOp32] at h
      first | cases h | (split_ifs at h <;> cases h)

private theorem planOp32_reassocMem_props {nodes : List Sym32} {op : RvAluOp} {lhs rhs mb off add : Nat}
    (hWF : Sym32ArenaWF nodes)
    (hPlan : planOp32 nodes op lhs rhs = .reassocMem mb off add) :
    op = .add ∧
    nodes[mb]? = some .memBase ∧
    mb < nodes.length ∧ off < nodes.length ∧
    (add = lhs ∨ add = rhs) ∧
    off + add < lhs + rhs ∧
    ((op = .add ∧ (isConstSym32 nodes[rhs]?).isSome) →
      off < lhs ∧ (isConstSym32 nodes[add]?).isSome) := by
  unfold planOp32 at hPlan
  dsimp only at hPlan
  split at hPlan
  · cases hPlan
  · split at hPlan
    · rename_i p hp; cases hPlan
      exact absurd (ite_none_eq_some hp).2 (trySelfOp32_ne_reassocMem _ _ _ _ _)
    · split at hPlan
      · rename_i p hp; cases hPlan
        split at hp
        · exact absurd hp (tryRightConstOp32_ne_reassocMem _ _ _ _ _ _)
        · cases hp
      · split at hPlan
        · rename_i p hp; cases hPlan
          exact absurd (ite_none_eq_some hp).2 (tryLeftZeroOp32_ne_reassocMem _ _ _ _)
        · split at hPlan
          · rename_i p hp; cases hPlan
            have ⟨hOpAdd, hRe⟩ := ite_none_eq_some hp
            have hop : op = .add := beq_iff_eq.mp hOpAdd
            subst hop
            unfold tryReassocAddOp32 at hRe
            set doSwap := (((RvAluOp.add == RvAluOp.add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
                (isCommRvAlu .add && (isConstSym32 nodes[lhs]?).isSome && (isConstSym32 nodes[rhs]?).isNone))
            set nl := if doSwap = true then rhs else lhs
            set nr := if doSwap = true then lhs else rhs
            cases hNln : nodes[nl]? with
            | none => rw [hNln] at hRe; cases hRe
            | some s =>
                rw [hNln] at hRe
                cases s with
                | op innerOp innerL innerR =>
                    cases innerOp with
                    | add =>
                        dsimp only at hRe
                        by_cases hCond : (isMemBaseOpt nodes[innerL]? && !isMemBaseOpt nodes[nr]?) = true
                        · simp only [hCond, ↓reduceIte, Option.some.injEq, Op32Plan.reassocMem.injEq] at hRe
                          rcases hRe with ⟨rfl, rfl, rfl⟩
                          have hMbSome : nodes[innerL]? = some .memBase := by
                            have h1 := (Bool.and_eq_true _ _).mp hCond |>.1
                            cases hm : nodes[innerL]? with
                            | none => simp [hm, isMemBaseOpt] at h1
                            | some s' => cases s' <;> simp [hm, isMemBaseOpt] at h1 ⊢
                          have hlr : innerL < nl ∧ innerR < nl := hWF nl .add innerL innerR hNln
                          have hNlnLt : nl < nodes.length := (List.getElem?_eq_some_iff.mp hNln).1
                          refine ⟨rfl, hMbSome, by omega, by omega, ?_, ?_, ?_⟩
                          · change (if doSwap = true then lhs else rhs) = lhs ∨ (if doSwap = true then lhs else rhs) = rhs
                            cases doSwap <;> simp
                          · change innerR + (if doSwap = true then lhs else rhs) < lhs + rhs
                            have hnlDef : nl = if doSwap = true then rhs else lhs := rfl
                            rw [hnlDef] at hlr
                            cases hds : doSwap <;> simp [hds] at hlr ⊢ <;> omega
                          · intro ⟨_, hrc⟩
                            have hNoSwapMem : isMemBaseOpt nodes[rhs]? = false := by
                              cases hr : nodes[rhs]? with
                              | none => rfl
                              | some s' => cases s' <;> simp [hr, isConstSym32, isMemBaseOpt] at hrc ⊢
                            have hNoSwapComm : (isConstSym32 nodes[rhs]?).isNone = false := by
                              cases hc : isConstSym32 nodes[rhs]? <;> simp [hc] at hrc ⊢
                            have hdsF : doSwap = false := by
                              show (((RvAluOp.add == RvAluOp.add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
                                (isCommRvAlu .add && (isConstSym32 nodes[lhs]?).isSome && (isConstSym32 nodes[rhs]?).isNone)) = false
                              simp [hNoSwapMem, hNoSwapComm]
                            have hnlEq : nl = lhs := by show (if doSwap = true then rhs else lhs) = lhs; simp [hdsF]
                            have hnrEq : nr = rhs := by show (if doSwap = true then lhs else rhs) = rhs; simp [hdsF]
                            rw [hnlEq] at hlr; rw [hnrEq]; exact ⟨hlr.2, hrc⟩
                        · simp only [hCond] at hRe
                          cases h1 : isConstSym32 nodes[innerR]? <;> cases h2 : isConstSym32 nodes[nr]? <;>
                            simp [h1, h2] at hRe
                    | _ => cases hRe
                | _ => cases hRe
          · cases hPlan

private theorem planOp32_reassocConst_props {nodes : List Sym32} {op : RvAluOp} {lhs rhs x : Nat} {sum : UInt32}
    (hWF : Sym32ArenaWF nodes)
    (hLhs : lhs < nodes.length) (_hRhs : rhs < nodes.length)
    (hPlan : planOp32 nodes op lhs rhs = .reassocConst x sum) :
    x < nodes.length ∧
    x ≤ lhs + rhs ∧
    ((op = .add ∧ (isConstSym32 nodes[rhs]?).isSome) → x < lhs) := by
  unfold planOp32 at hPlan
  dsimp only at hPlan
  split at hPlan
  · cases hPlan
  · split at hPlan
    · rename_i p hp; cases hPlan
      exact absurd (ite_none_eq_some hp).2 (trySelfOp32_ne_reassocConst _ _ _ _)
    · split at hPlan
      · rename_i p hp; cases hPlan
        split at hp
        · have ⟨hop, hx⟩ := tryRightConstOp32_eq_reassocConst hp
          subst hop
          have hNoSwap : (((RvAluOp.sub == .add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
              (isCommRvAlu .sub && (isConstSym32 nodes[lhs]?).isSome && (isConstSym32 nodes[rhs]?).isNone)) = false := by
            simp [isCommRvAlu]
          simp only [hNoSwap, Bool.false_eq_true, ↓reduceIte] at hx
          subst hx
          exact ⟨hLhs, by omega, fun ⟨h, _⟩ => by cases h⟩
        · cases hp
      · split at hPlan
        · rename_i p hp; cases hPlan
          exact absurd (ite_none_eq_some hp).2 (tryLeftZeroOp32_ne_reassocConst _ _ _)
        · split at hPlan
          · rename_i p hp; cases hPlan
            have ⟨hOpAdd, hRe⟩ := ite_none_eq_some hp
            have hop : op = .add := beq_iff_eq.mp hOpAdd
            subst hop
            unfold tryReassocAddOp32 at hRe
            set doSwap := (((RvAluOp.add == RvAluOp.add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
                (isCommRvAlu .add && (isConstSym32 nodes[lhs]?).isSome && (isConstSym32 nodes[rhs]?).isNone))
            set nl := if doSwap = true then rhs else lhs
            set nr := if doSwap = true then lhs else rhs
            cases hNln : nodes[nl]? with
            | none => rw [hNln] at hRe; cases hRe
            | some s =>
                rw [hNln] at hRe
                cases s with
                | op innerOp innerL innerR =>
                    cases innerOp with
                    | add =>
                        dsimp only at hRe
                        by_cases hCond : (isMemBaseOpt nodes[innerL]? && !isMemBaseOpt nodes[nr]?) = true
                        · simp only [hCond, ↓reduceIte] at hRe; cases hRe
                        · simp only [hCond] at hRe
                          cases hc1 : isConstSym32 nodes[innerR]? with
                          | none => rw [hc1] at hRe; cases hRe
                          | some c1 =>
                              cases hc2 : isConstSym32 nodes[nr]? with
                              | none => rw [hc1, hc2] at hRe; cases hRe
                              | some c2 =>
                                  rw [hc1, hc2] at hRe
                                  simp only at hRe
                                  rcases hRe with ⟨rfl, _⟩
                                  have hlr := hWF nl .add x innerR hNln
                                  have hNlnLt := (List.getElem?_eq_some_iff.mp hNln).1
                                  refine ⟨by omega, ?_, ?_⟩
                                  · have hnlDef : nl = if doSwap = true then rhs else lhs := rfl
                                    rw [hnlDef] at hlr; cases hds : doSwap <;> simp [hds] at hlr <;> omega
                                  · intro ⟨_, hrc⟩
                                    have hNoSwapMem : isMemBaseOpt nodes[rhs]? = false := by
                                      cases hr : nodes[rhs]? with
                                      | none => rfl
                                      | some s' => cases s' <;> simp [hr, isConstSym32, isMemBaseOpt] at hrc ⊢
                                    have hNoSwapComm : (isConstSym32 nodes[rhs]?).isNone = false := by
                                      cases hc : isConstSym32 nodes[rhs]? <;> simp [hc] at hrc ⊢
                                    have hdsF : doSwap = false := by
                                      show (((RvAluOp.add == RvAluOp.add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
                                        (isCommRvAlu .add && (isConstSym32 nodes[lhs]?).isSome && (isConstSym32 nodes[rhs]?).isNone)) = false
                                      simp [hNoSwapMem, hNoSwapComm]
                                    have hnlEq : nl = lhs := by show (if doSwap = true then rhs else lhs) = lhs; simp [hdsF]
                                    rw [hnlEq] at hlr; exact hlr.1
                    | _ => cases hRe
                | _ => cases hRe
          · cases hPlan

private theorem mk_op32_induct_aux :
    ∀ (a : RSymArena) (op : RAluOp) (lhs rhs : Std.U32) (res : Std.U32 × RSymArena),
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mk_op32 a op lhs rhs = ok res →
      a.nodes.val.length ≤ res.2.nodes.val.length ∧
      (Sym32ArenaWF (liftSym32Arena a) →
       lhs.val < a.nodes.val.length → rhs.val < a.nodes.val.length →
       res.2.nodes.val.length < 4294967295 →
       ∃ k : Nat,
         k ≤ (if (liftSym32Arena a)[lhs.val]? = some .memBase ∧ liftRvAluOp op = .add then 1
              else if liftRvAluOp op = .add ∧ (isConstSym32 (liftSym32Arena a)[rhs.val]?).isSome then lhs.val + 2
              else lhs.val + rhs.val + 3) ∧
         (∀ fuel ≥ k,
           (liftSym32Arena res.2, res.1.val) =
             mkOp32Fuel fuel (liftSym32Arena a) (liftRvAluOp op) lhs.val rhs.val)) := by
  apply magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mk_op32.fixpoint_induct
    (motive := fun f => ∀ a op lhs rhs res, f a op lhs rhs = ok res →
      a.nodes.val.length ≤ res.2.nodes.val.length ∧
      (Sym32ArenaWF (liftSym32Arena a) →
       lhs.val < a.nodes.val.length → rhs.val < a.nodes.val.length →
       res.2.nodes.val.length < 4294967295 →
       ∃ k : Nat,
         k ≤ (if (liftSym32Arena a)[lhs.val]? = some .memBase ∧ liftRvAluOp op = .add then 1
              else if liftRvAluOp op = .add ∧ (isConstSym32 (liftSym32Arena a)[rhs.val]?).isSome then lhs.val + 2
              else lhs.val + rhs.val + 3) ∧
         (∀ fuel ≥ k,
           (liftSym32Arena res.2, res.1.val) =
             mkOp32Fuel fuel (liftSym32Arena a) (liftRvAluOp op) lhs.val rhs.val)))
  · exact Lean.Order.admissible_pi _ (fun a => Lean.Order.admissible_pi _ (fun op =>
      Lean.Order.admissible_pi _ (fun lhs => Lean.Order.admissible_pi _ (fun rhs =>
        admissible_eval a (admissible_eval op (admissible_eval lhs (admissible_eval rhs (ok_imp_admissible _))))))))
  · intro f ih a op lhs rhs res h
    simp only [vec_deref_eq] at h
    rcases ok_bind_elim h with ⟨pl, hpl, h1⟩
    have hplSpec := plan_op32_spec a.nodes.slice op lhs rhs hpl
    simp only [vec_slice_val] at hplSpec
    change liftOp32Plan pl = planOp32 (liftSym32Arena a) (liftRvAluOp op) lhs.val rhs.val at hplSpec
    cases pl with
    | Existing id =>
        simp only [ok.injEq] at h1; subst h1
        refine ⟨Nat.le_refl _, fun _ _ _ _ => ⟨1, ?_, fun fuel hf => ?_⟩⟩
        · split_ifs <;> omega
        · cases fuel with
          | zero => omega
          | succ fuel' => simp [mkOp32Fuel, ← hplSpec, liftOp32Plan]
    | Const c =>
        rcases res with ⟨id, a'⟩
        have hmono := intern32_mono h1
        refine ⟨hmono, fun _ _ _ hB => ⟨1, ?_, fun fuel hf => ?_⟩⟩
        · split_ifs <;> omega
        · cases fuel with
          | zero => omega
          | succ fuel' =>
              have hi := (intern32_spec hB h1).1
              simpa [mkOp32Fuel, ← hplSpec, liftOp32Plan, liftSym32] using hi
    | Node op2 l2 r2 =>
        rcases res with ⟨id, a'⟩
        have hmono := intern32_mono h1
        refine ⟨hmono, fun _ _ _ hB => ⟨1, ?_, fun fuel hf => ?_⟩⟩
        · split_ifs <;> omega
        · cases fuel with
          | zero => omega
          | succ fuel' =>
              have hi := (intern32_spec hB h1).1
              simpa [mkOp32Fuel, ← hplSpec, liftOp32Plan, liftSym32] using hi
    | ReassocMem mb off add =>
        rcases ok_bind_elim h1 with ⟨⟨comb, a1⟩, hf1, h2⟩
        simp only [uncurry_apply_pair] at h2
        have ⟨hmono1, hspec1⟩ := ih a .Add off add (comb, a1) hf1
        have ⟨hmono2, hspec2⟩ := ih a1 .Add mb comb res h2
        refine ⟨Nat.le_trans hmono1 hmono2, fun hWF hLhs hRhs hB => ?_⟩
        have hNotMbL : ¬((liftSym32Arena a)[lhs.val]? = some .memBase ∧ liftRvAluOp op = .add) := by
          intro ⟨hmb, hop⟩
          rw [hop] at hplSpec
          rcases planOp32_memBase_left (rhs := rhs.val) hmb with he | he <;>
            rw [he] at hplSpec <;> cases hplSpec
        have ⟨hopAdd, hMbNode, hMbLt, hOffLt, hAddOr, hSumLt, hConstCase⟩ :=
          planOp32_reassocMem_props hWF hplSpec.symm
        have hopEq : op = .Add := by cases op <;> simp [liftRvAluOp] at hopAdd ⊢
        subst hopEq
        have hB1 : a1.nodes.val.length < 4294967295 := by omega
        have hOffLtA : off.val < a.nodes.val.length := by simpa [liftSym32Arena] using hOffLt
        have hAddLt : add.val < a.nodes.val.length := by rcases hAddOr with h' | h' <;> omega
        rcases hspec1 hWF hOffLtA hAddLt hB1 with ⟨k1, hk1, hEq1⟩
        have hMk1 := mkOp32Fuel_spec k1 hWF (op := .add)
          (by simpa [liftSym32Arena] using hOffLtA) (by simpa [liftSym32Arena] using hAddLt)
        simp +zetaHave only [] at hMk1
        have hEq1' := hEq1 k1 (Nat.le_refl _)
        dsimp only [liftRvAluOp] at hEq1'
        rw [← hEq1'] at hMk1
        have hExt1 : Sym32ArenaExt (liftSym32Arena a) (liftSym32Arena a1) := hMk1.1
        have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := hMk1.2.1
        have hCombLt : comb.val < a1.nodes.val.length := by simpa [liftSym32Arena] using hMk1.2.2.1
        have hMbLt1 : mb.val < a1.nodes.val.length := by
          have := hExt1.1; simp [liftSym32Arena] at this hMbLt; omega
        have hMbNode1 : (liftSym32Arena a1)[mb.val]? = some .memBase := by
          rw [hExt1.2 mb.val hMbLt, hMbNode]
        rcases hspec2 hWF1 hMbLt1 hCombLt hB with ⟨k2, hk2, hEq2⟩
        simp only [hMbNode1, liftRvAluOp, and_self, ↓reduceIte] at hk2
        refine ⟨max k1 k2 + 1, ?_, fun fuel hf => ?_⟩
        · simp only [hNotMbL, ↓reduceIte]
          by_cases hrc : (isConstSym32 (liftSym32Arena a)[rhs.val]?).isSome = true
          · simp only [liftRvAluOp, hrc, and_self, ↓reduceIte]
            have ⟨hoffL, haddC⟩ := hConstCase ⟨rfl, hrc⟩
            simp only [liftRvAluOp, haddC, and_self, ↓reduceIte] at hk1
            split_ifs at hk1 <;> omega
          · simp only [liftRvAluOp, true_and, hrc, Bool.false_eq_true, ↓reduceIte]
            split_ifs at hk1 <;> omega
        · cases fuel with
          | zero => omega
          | succ fuel' =>
              rw [mkOp32Fuel, ← hplSpec]
              dsimp only [liftOp32Plan]
              have hEq1' := hEq1 fuel' (by omega)
              have hEq2' := hEq2 fuel' (by omega)
              dsimp only [liftRvAluOp] at hEq1' hEq2'
              rw [← hEq1']
              exact hEq2'
    | ReassocConst x sum =>
        rcases ok_bind_elim h1 with ⟨⟨sc, a1⟩, hi1, h2⟩
        simp only [uncurry_apply_pair] at h2
        have hmono1 := intern32_mono hi1
        have ⟨hmono2, hspec2⟩ := ih a1 .Add x sc res h2
        refine ⟨Nat.le_trans hmono1 hmono2, fun hWF hLhs hRhs hB => ?_⟩
        have hNotMbL : ¬((liftSym32Arena a)[lhs.val]? = some .memBase ∧ liftRvAluOp op = .add) := by
          intro ⟨hmb, hop⟩
          rw [hop] at hplSpec
          rcases planOp32_memBase_left (rhs := rhs.val) hmb with he | he <;>
            rw [he] at hplSpec <;> cases hplSpec
        have ⟨hxLt, hxLe, hxConst⟩ := planOp32_reassocConst_props hWF
          (by simpa [liftSym32Arena] using hLhs) (by simpa [liftSym32Arena] using hRhs) hplSpec.symm
        have hB1 : a1.nodes.val.length < 4294967295 := by omega
        have ⟨hIntEq, _, hScLt⟩ := intern32_spec hB1 hi1
        have hIntSp := arenaIntern32_spec hWF (nd := .const (u32ToUInt32 sum)) trivial
        simp +zetaHave only [] at hIntSp
        dsimp only [liftSym32] at hIntEq
        rw [← hIntEq] at hIntSp
        have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := hIntSp.2.1
        have hScNode : (liftSym32Arena a1)[sc.val]? = some (.const (u32ToUInt32 sum)) := hIntSp.2.2.2
        have hxLt1 : x.val < a1.nodes.val.length := by simp [liftSym32Arena] at hxLt; omega
        rcases hspec2 hWF1 hxLt1 hScLt hB with ⟨k1, hk1, hEq1⟩
        have hScConst : (isConstSym32 (liftSym32Arena a1)[sc.val]?).isSome = true := by
          rw [hScNode]; rfl
        simp only [hScConst, liftRvAluOp, and_self, ↓reduceIte] at hk1
        have hk1Le : k1 ≤ x.val + 2 := by
          split_ifs at hk1 <;> omega
        refine ⟨k1 + 1, ?_, fun fuel hf => ?_⟩
        · simp only [hNotMbL, ↓reduceIte]
          by_cases hrc : liftRvAluOp op = .add ∧ (isConstSym32 (liftSym32Arena a)[rhs.val]?).isSome = true
          · simp only [hrc.1, hrc.2, and_self, ↓reduceIte]
            have hxLtL := hxConst hrc
            omega
          · simp only [hrc, ↓reduceIte]
            omega
        · cases fuel with
          | zero => omega
          | succ fuel' =>
              rw [mkOp32Fuel, ← hplSpec]
              dsimp only [liftOp32Plan]
              have hEq1' := hEq1 fuel' (by omega)
              dsimp only [liftRvAluOp] at hEq1'
              rw [← hIntEq]
              exact hEq1'

theorem mk_op32_mono {a a' : RSymArena} {op : RAluOp} {lhs rhs id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mk_op32 a op lhs rhs = ok (id, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length :=
  (mk_op32_induct_aux a op lhs rhs (id, a') h).1

theorem mk_op32_refines {a a' : RSymArena} {op : RAluOp} {lhs rhs id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hLhs : lhs.val < a.nodes.val.length) (hRhs : rhs.val < a.nodes.val.length)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mk_op32 a op lhs rhs = ok (id, a')) :
    (liftSym32Arena a', id.val) = mkOp32 (liftSym32Arena a) (liftRvAluOp op) lhs.val rhs.val ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    id.val < a'.nodes.val.length := by
  have ⟨hmono, hspec⟩ := mk_op32_induct_aux a op lhs rhs (id, a') h
  rcases hspec hWF hLhs hRhs hBound with ⟨k, hk, hEq⟩
  have hkLe : k ≤ 2 * (lhs.val + rhs.val) + 6 := by split_ifs at hk <;> omega
  have hMkEq := hEq (2 * (lhs.val + rhs.val) + 6) hkLe
  have hSp := mkOp32_spec hWF (by simpa [liftSym32Arena] using hLhs) (by simpa [liftSym32Arena] using hRhs)
    (op := liftRvAluOp op)
  simp +zetaHave only [mkOp32] at hSp
  rw [← hMkEq] at hSp
  exact ⟨hMkEq, hSp.2.1, hmono, by simpa [liftSym32Arena] using hSp.2.2.1⟩

/-! ## 5. IR Block Lowering Refinement -/

theorem c32_wf_step {a a1 : RSymArena} {v id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hB1 : a1.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.c32 a v = ok (id, a1)) :
    (liftSym32Arena a1, id.val) = c32 (liftSym32Arena a) (u32ToUInt32 v) ∧
    Sym32ArenaWF (liftSym32Arena a1) ∧
    a.nodes.val.length ≤ a1.nodes.val.length ∧
    id.val < a1.nodes.val.length := by
  have ⟨hEq, hM, hLt⟩ := c32_refines hB1 h
  have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := by
    have := (c32_spec hWF (u32ToUInt32 v)).2.1; rw [← hEq] at this; exact this
  exact ⟨hEq, hWF1, hM, hLt⟩

theorem intern32_effLo_wf_step {a a1 : RSymArena} {k id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hB1 : a1.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 a (.EffLo k) = ok (id, a1)) :
    (liftSym32Arena a1, id.val) = arenaIntern32 (liftSym32Arena a) (.effLo k.val) ∧
    Sym32ArenaWF (liftSym32Arena a1) ∧
    a.nodes.val.length ≤ a1.nodes.val.length ∧
    id.val < a1.nodes.val.length := by
  have ⟨hEq, hM, hLt⟩ := intern32_spec hB1 h
  dsimp only [liftSym32] at hEq
  have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := by
    have := (arenaIntern32_spec hWF (nd := .effLo k.val) trivial).2.1
    rw [← hEq] at this; exact this
  exact ⟨hEq, hWF1, hM, hLt⟩

theorem mask_sym32_mono {a a' : RSymArena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mask_sym32 a ty x = ok (id, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mask_sym32 at h
  cases ty
  all_goals first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _)
    | (rcases ok_bind_elim h with ⟨⟨m, a1⟩, hm, h1⟩; simp only [uncurry_apply_pair] at h1;
       exact Nat.le_trans (c32_mono hm) (mk_op32_mono h1))

theorem mask_sym32_refines {a a' : RSymArena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hx : x.val < a.nodes.val.length)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mask_sym32 a ty x = ok (id, a')) :
    (liftSym32Arena a', id.val) = maskSym32 (liftSym32Arena a) (liftIntTy ty) x.val ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    id.val < a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mask_sym32 at h
  unfold maskSym32
  have h255 : u32ToUInt32 255#u32 = 255 := rfl
  have h65535 : u32ToUInt32 65535#u32 = 65535 := rfl
  cases ty
  all_goals first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩;
       exact ⟨rfl, hWF, Nat.le_refl _, hx⟩)
    | (rcases ok_bind_elim h with ⟨⟨m, a1⟩, hm, h1⟩; simp only [uncurry_apply_pair] at h1;
       have hm1 := mk_op32_mono h1
       have ⟨hcEq, hWF1, hcMono, hmLt⟩ := c32_wf_step hWF (by omega) hm
       have ⟨hmkEq, hWF2, hmkMono, hidLt⟩ := mk_op32_refines hWF1 (by omega) hmLt hBound h1
       refine ⟨?_, hWF2, Nat.le_trans hcMono hmkMono, hidLt⟩
       simp only [liftIntTy]; simp only [h255, h65535] at hcEq; rw [← hcEq]; exact hmkEq)

theorem sext_sym32_mono {a a' : RSymArena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sext_sym32 a ty x = ok (id, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sext_sym32 at h
  cases ty
  all_goals first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _)
    | (rcases ok_bind_elim h with ⟨⟨s, a1⟩, hs, h1⟩; simp only [uncurry_apply_pair] at h1;
       rcases ok_bind_elim h1 with ⟨⟨up, a2⟩, hup, h2⟩; simp only [uncurry_apply_pair] at h2;
       exact Nat.le_trans (c32_mono hs) (Nat.le_trans (mk_op32_mono hup) (mk_op32_mono h2)))

theorem sext_sym32_refines {a a' : RSymArena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hx : x.val < a.nodes.val.length)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sext_sym32 a ty x = ok (id, a')) :
    (liftSym32Arena a', id.val) = sextSym32 (liftSym32Arena a) (liftIntTy ty) x.val ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    id.val < a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sext_sym32 at h
  unfold sextSym32
  have h24 : u32ToUInt32 24#u32 = 24 := rfl
  have h16 : u32ToUInt32 16#u32 = 16 := rfl
  cases ty
  all_goals first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩;
       exact ⟨rfl, hWF, Nat.le_refl _, hx⟩)
    | (rcases ok_bind_elim h with ⟨⟨s, a1⟩, hs, h1⟩; simp only [uncurry_apply_pair] at h1;
       rcases ok_bind_elim h1 with ⟨⟨up, a2⟩, hup, h2⟩; simp only [uncurry_apply_pair] at h2;
       have hm2 := mk_op32_mono h2; have hm1 := mk_op32_mono hup
       have ⟨hcEq, hWF1, hcMono, hsLt⟩ := c32_wf_step hWF (by omega) hs
       have ⟨hupEq, hWF2, hupMono, hupLt⟩ := mk_op32_refines hWF1 (by omega) hsLt (by omega) hup
       have ⟨h2Eq, hWF3, h2Mono, hidLt⟩ := mk_op32_refines hWF2 hupLt (by omega) hBound h2
       refine ⟨?_, hWF3, Nat.le_trans hcMono (Nat.le_trans hupMono h2Mono), hidLt⟩
       simp only [liftIntTy]; simp only [h24, h16] at hcEq
       dsimp only [liftRvAluOp] at hupEq h2Eq
       simp only [← hcEq, ← hupEq]; exact h2Eq)

theorem shift_mask_sym32_mono {a a' : RSymArena} {ty : magnetite_ir_v2.IntTy} {b id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.shift_mask_sym32 a ty b = ok (id, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.shift_mask_sym32 at h
  cases ty
  all_goals first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _)
    | (rcases ok_bind_elim h with ⟨⟨m, a1⟩, hm, h1⟩; simp only [uncurry_apply_pair] at h1;
       exact Nat.le_trans (c32_mono hm) (mk_op32_mono h1))

theorem shift_mask_sym32_refines {a a' : RSymArena} {ty : magnetite_ir_v2.IntTy} {b id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hb : b.val < a.nodes.val.length)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.shift_mask_sym32 a ty b = ok (id, a')) :
    (liftSym32Arena a', id.val) = shiftMaskSym32 (liftSym32Arena a) (liftIntTy ty) b.val ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    id.val < a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.shift_mask_sym32 at h
  unfold shiftMaskSym32
  have h7 : u32ToUInt32 7#u32 = 7 := rfl
  have h15 : u32ToUInt32 15#u32 = 15 := rfl
  cases ty
  all_goals first
    | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩;
       exact ⟨rfl, hWF, Nat.le_refl _, hb⟩)
    | (rcases ok_bind_elim h with ⟨⟨m, a1⟩, hm, h1⟩; simp only [uncurry_apply_pair] at h1;
       have hm1 := mk_op32_mono h1
       have ⟨hcEq, hWF1, hcMono, hmLt⟩ := c32_wf_step hWF (by omega) hm
       have ⟨hmkEq, hWF2, hmkMono, hidLt⟩ := mk_op32_refines hWF1 (by omega) hmLt hBound h1
       refine ⟨?_, hWF2, Nat.le_trans hcMono hmkMono, hidLt⟩
       simp only [liftIntTy]; simp only [h7, h15] at hcEq; rw [← hcEq]; exact hmkEq)

private theorem u32_0 : u32ToUInt32 0#u32 = 0 := rfl
private theorem u32_1 : u32ToUInt32 1#u32 = 1 := rfl
private theorem u32_4 : u32ToUInt32 4#u32 = 4 := rfl
private theorem u32_26 : u32ToUInt32 26#u32 = 26 := rfl
private theorem u32_31 : u32ToUInt32 31#u32 = 31 := rfl
private theorem u32_all1 : u32ToUInt32 4294967295#u32 = 0xFFFFFFFF := rfl

theorem intern32_effHi_wf_step {a a1 : RSymArena} {k id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hB1 : a1.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 a (.EffHi k) = ok (id, a1)) :
    (liftSym32Arena a1, id.val) = arenaIntern32 (liftSym32Arena a) (.effHi k.val) ∧
    Sym32ArenaWF (liftSym32Arena a1) ∧
    a.nodes.val.length ≤ a1.nodes.val.length ∧
    id.val < a1.nodes.val.length := by
  have ⟨hEq, hM, hLt⟩ := intern32_spec hB1 h
  dsimp only [liftSym32] at hEq
  have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := by
    have := (arenaIntern32_spec hWF (nd := .effHi k.val) trivial).2.1
    rw [← hEq] at this; exact this
  exact ⟨hEq, hWF1, hM, hLt⟩

private def Lower64Goal (aLo aHi bLo bHi : Std.U32) (a : RSymArena) (op : magnetite_ir_v2.BinOpV2)
    (res : (Std.U32 × Std.U32) × RSymArena) : Prop :=
  a.nodes.val.length ≤ res.2.nodes.val.length ∧
  (Sym32ArenaWF (liftSym32Arena a) →
   aLo.val < a.nodes.val.length → aHi.val < a.nodes.val.length →
   bLo.val < a.nodes.val.length → bHi.val < a.nodes.val.length →
   res.2.nodes.val.length < 4294967295 →
   (liftSym32Arena res.2, res.1.1.val, res.1.2.val) =
     lowerBinOpSym64 (liftSym32Arena a) (liftBinOpV2 op) aLo.val aHi.val bLo.val bHi.val ∧
   Sym32ArenaWF (liftSym32Arena res.2) ∧
   res.1.1.val < res.2.nodes.val.length ∧
   res.1.2.val < res.2.nodes.val.length)

private theorem lower_binop_sym64_add (aLo aHi bLo bHi : Std.U32) (a : RSymArena)
    (res : (Std.U32 × Std.U32) × RSymArena)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a .Add aLo aHi bLo bHi = ok res) :
    Lower64Goal aLo aHi bLo bHi a .Add res := by
  rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only [Lower64Goal]
  rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨lo, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ca, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨h0, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hi, a6⟩, h6, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have hmZ0 := c32_mono hz0; have hmOne := c32_mono hone
  have hm3 := mk_op32_mono h3; have hm4 := mk_op32_mono h4; have hm5 := mk_op32_mono h5; have hm6 := mk_op32_mono h6
  refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
  have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
  have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
  have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
  have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 l3 (by omega) (by omega) h4
  have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) (by omega) (by omega) h5
  have ⟨e6, w6, m6, l6⟩ := mk_op32_refines w5 l5 (by omega) hB h6
  rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3 e4 e5 e6
  refine ⟨?_, w6, by omega, l6⟩
  rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
  rw [← e1]; dsimp only; rw [← e2]; dsimp only
  rw [← e3]; dsimp only; rw [← e4]; dsimp only
  rw [← e5]; dsimp only; rw [← e6]

private theorem lower_binop_sym64_sub (aLo aHi bLo bHi : Std.U32) (a : RSymArena)
    (res : (Std.U32 × Std.U32) × RSymArena)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a .Sub aLo aHi bLo bHi = ok res) :
    Lower64Goal aLo aHi bLo bHi a .Sub res := by
  rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only [Lower64Goal]
  rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨bo, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨lo, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨h0, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hi, a6⟩, h6, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have hmZ0 := c32_mono hz0; have hmOne := c32_mono hone
  have hm3 := mk_op32_mono h3; have hm4 := mk_op32_mono h4; have hm5 := mk_op32_mono h5; have hm6 := mk_op32_mono h6
  refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
  have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
  have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
  have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
  have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) (by omega) (by omega) h4
  have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) (by omega) (by omega) h5
  have ⟨e6, w6, m6, l6⟩ := mk_op32_refines w5 l5 (by omega) hB h6
  rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3 e4 e5 e6
  refine ⟨?_, w6, by omega, l6⟩
  rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
  rw [← e1]; dsimp only; rw [← e2]; dsimp only
  rw [← e3]; dsimp only; rw [← e4]; dsimp only
  rw [← e5]; dsimp only; rw [← e6]

private theorem lower_binop_sym64_shl (aLo aHi bLo bHi : Std.U32) (a : RSymArena)
    (res : (Std.U32 × Std.U32) × RSymArena)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a .Shl aLo aHi bLo bHi = ok res) :
    Lower64Goal aLo aHi bLo bHi a .Shl res := by
  rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only [Lower64Goal]
  rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨c26, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨c31, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨all1, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨big0, a6⟩, h6, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨big, a7⟩, h7, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨nbig, a8⟩, h8, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨s5, a9⟩, h9, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨is5, a10⟩, h10, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ls, a11⟩, h11, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hl, a12⟩, h12, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨lr1, a13⟩, h13, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hr, a14⟩, h14, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hs, a15⟩, h15, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨rlo, a16⟩, h16, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hh1, a17⟩, h17, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hh2, a18⟩, h18, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨rhi, a19⟩, h19, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have hm1 := c32_mono hz0; have hm2 := c32_mono hone
  have hm3 := c32_mono h3; have hm4 := c32_mono h4; have hm5 := c32_mono h5
  have hm6 := mk_op32_mono h6; have hm7 := mk_op32_mono h7; have hm8 := mk_op32_mono h8
  have hm9 := mk_op32_mono h9; have hm10 := mk_op32_mono h10; have hm11 := mk_op32_mono h11
  have hm12 := mk_op32_mono h12; have hm13 := mk_op32_mono h13; have hm14 := mk_op32_mono h14
  have hm15 := mk_op32_mono h15; have hm16 := mk_op32_mono h16; have hm17 := mk_op32_mono h17
  have hm18 := mk_op32_mono h18; have hm19 := mk_op32_mono h19
  refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
  have ⟨e1, w1, _, l1⟩ := c32_wf_step hWF (by omega) hz0
  have ⟨e2, w2, _, l2⟩ := c32_wf_step w1 (by omega) hone
  have ⟨e3, w3, _, l3⟩ := c32_wf_step w2 (by omega) h3
  have ⟨e4, w4, _, l4⟩ := c32_wf_step w3 (by omega) h4
  have ⟨e5, w5, _, l5⟩ := c32_wf_step w4 (by omega) h5
  have ⟨e6, w6, _, l6⟩ := mk_op32_refines w5 (by omega) (by omega) (by omega) h6
  have ⟨e7, w7, _, l7⟩ := mk_op32_refines w6 (by omega) (by omega) (by omega) h7
  have ⟨e8, w8, _, l8⟩ := mk_op32_refines w7 (by omega) (by omega) (by omega) h8
  have ⟨e9, w9, _, l9⟩ := mk_op32_refines w8 (by omega) (by omega) (by omega) h9
  have ⟨e10, w10, _, l10⟩ := mk_op32_refines w9 (by omega) (by omega) (by omega) h10
  have ⟨e11, w11, _, l11⟩ := mk_op32_refines w10 (by omega) (by omega) (by omega) h11
  have ⟨e12, w12, _, l12⟩ := mk_op32_refines w11 (by omega) (by omega) (by omega) h12
  have ⟨e13, w13, _, l13⟩ := mk_op32_refines w12 (by omega) (by omega) (by omega) h13
  have ⟨e14, w14, _, l14⟩ := mk_op32_refines w13 (by omega) (by omega) (by omega) h14
  have ⟨e15, w15, _, l15⟩ := mk_op32_refines w14 (by omega) (by omega) (by omega) h15
  have ⟨e16, w16, _, l16⟩ := mk_op32_refines w15 (by omega) (by omega) (by omega) h16
  have ⟨e17, w17, _, l17⟩ := mk_op32_refines w16 (by omega) (by omega) (by omega) h17
  have ⟨e18, w18, _, l18⟩ := mk_op32_refines w17 (by omega) (by omega) (by omega) h18
  have ⟨e19, w19, _, l19⟩ := mk_op32_refines w18 (by omega) (by omega) hB h19
  rw [u32_0] at e1; rw [u32_1] at e2; rw [u32_26] at e3; rw [u32_31] at e4; rw [u32_all1] at e5
  dsimp only [liftRvAluOp] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
  refine ⟨?_, w19, by omega, l19⟩
  rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
  rw [← e1]; dsimp only; rw [← e2]; dsimp only; rw [← e3]; dsimp only
  rw [← e4]; dsimp only; rw [← e5]; dsimp only; rw [← e6]; dsimp only
  rw [← e7]; dsimp only; rw [← e8]; dsimp only; rw [← e9]; dsimp only
  rw [← e10]; dsimp only; rw [← e11]; dsimp only; rw [← e12]; dsimp only
  rw [← e13]; dsimp only; rw [← e14]; dsimp only; rw [← e15]; dsimp only
  rw [← e16]; dsimp only; rw [← e17]; dsimp only; rw [← e18]; dsimp only
  rw [← e19]

private theorem lower_binop_sym64_shru (aLo aHi bLo bHi : Std.U32) (a : RSymArena)
    (res : (Std.U32 × Std.U32) × RSymArena)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a .ShrU aLo aHi bLo bHi = ok res) :
    Lower64Goal aLo aHi bLo bHi a .ShrU res := by
  rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only [Lower64Goal]
  rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨c26, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨c31, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨all1, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨big0, a6⟩, h6, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨big, a7⟩, h7, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨nbig, a8⟩, h8, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨s5, a9⟩, h9, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨is5, a10⟩, h10, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hs, a11⟩, h11, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨lr, a12⟩, h12, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hl1, a13⟩, h13, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ll, a14⟩, h14, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ls, a15⟩, h15, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨rhi, a16⟩, h16, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ll1, a17⟩, h17, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ll2, a18⟩, h18, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨rlo, a19⟩, h19, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have hm1 := c32_mono hz0; have hm2 := c32_mono hone
  have hm3 := c32_mono h3; have hm4 := c32_mono h4; have hm5 := c32_mono h5
  have hm6 := mk_op32_mono h6; have hm7 := mk_op32_mono h7; have hm8 := mk_op32_mono h8
  have hm9 := mk_op32_mono h9; have hm10 := mk_op32_mono h10; have hm11 := mk_op32_mono h11
  have hm12 := mk_op32_mono h12; have hm13 := mk_op32_mono h13; have hm14 := mk_op32_mono h14
  have hm15 := mk_op32_mono h15; have hm16 := mk_op32_mono h16; have hm17 := mk_op32_mono h17
  have hm18 := mk_op32_mono h18; have hm19 := mk_op32_mono h19
  refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
  have ⟨e1, w1, _, l1⟩ := c32_wf_step hWF (by omega) hz0
  have ⟨e2, w2, _, l2⟩ := c32_wf_step w1 (by omega) hone
  have ⟨e3, w3, _, l3⟩ := c32_wf_step w2 (by omega) h3
  have ⟨e4, w4, _, l4⟩ := c32_wf_step w3 (by omega) h4
  have ⟨e5, w5, _, l5⟩ := c32_wf_step w4 (by omega) h5
  have ⟨e6, w6, _, l6⟩ := mk_op32_refines w5 (by omega) (by omega) (by omega) h6
  have ⟨e7, w7, _, l7⟩ := mk_op32_refines w6 (by omega) (by omega) (by omega) h7
  have ⟨e8, w8, _, l8⟩ := mk_op32_refines w7 (by omega) (by omega) (by omega) h8
  have ⟨e9, w9, _, l9⟩ := mk_op32_refines w8 (by omega) (by omega) (by omega) h9
  have ⟨e10, w10, _, l10⟩ := mk_op32_refines w9 (by omega) (by omega) (by omega) h10
  have ⟨e11, w11, _, l11⟩ := mk_op32_refines w10 (by omega) (by omega) (by omega) h11
  have ⟨e12, w12, _, l12⟩ := mk_op32_refines w11 (by omega) (by omega) (by omega) h12
  have ⟨e13, w13, _, l13⟩ := mk_op32_refines w12 (by omega) (by omega) (by omega) h13
  have ⟨e14, w14, _, l14⟩ := mk_op32_refines w13 (by omega) (by omega) (by omega) h14
  have ⟨e15, w15, _, l15⟩ := mk_op32_refines w14 (by omega) (by omega) (by omega) h15
  have ⟨e16, w16, _, l16⟩ := mk_op32_refines w15 (by omega) (by omega) (by omega) h16
  have ⟨e17, w17, _, l17⟩ := mk_op32_refines w16 (by omega) (by omega) (by omega) h17
  have ⟨e18, w18, _, l18⟩ := mk_op32_refines w17 (by omega) (by omega) (by omega) h18
  have ⟨e19, w19, _, l19⟩ := mk_op32_refines w18 (by omega) (by omega) hB h19
  rw [u32_0] at e1; rw [u32_1] at e2; rw [u32_26] at e3; rw [u32_31] at e4; rw [u32_all1] at e5
  dsimp only [liftRvAluOp] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
  refine ⟨?_, w19, l19, by omega⟩
  rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
  rw [← e1]; dsimp only; rw [← e2]; dsimp only; rw [← e3]; dsimp only
  rw [← e4]; dsimp only; rw [← e5]; dsimp only; rw [← e6]; dsimp only
  rw [← e7]; dsimp only; rw [← e8]; dsimp only; rw [← e9]; dsimp only
  rw [← e10]; dsimp only; rw [← e11]; dsimp only; rw [← e12]; dsimp only
  rw [← e13]; dsimp only; rw [← e14]; dsimp only; rw [← e15]; dsimp only
  rw [← e16]; dsimp only; rw [← e17]; dsimp only; rw [← e18]; dsimp only
  rw [← e19]

private theorem lower_binop_sym64_shrs (aLo aHi bLo bHi : Std.U32) (a : RSymArena)
    (res : (Std.U32 × Std.U32) × RSymArena)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a .ShrS aLo aHi bLo bHi = ok res) :
    Lower64Goal aLo aHi bLo bHi a .ShrS res := by
  rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only [Lower64Goal]
  rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨c26, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨c31, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨all1, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨big0, a6⟩, h6, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨big, a7⟩, h7, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨nbig, a8⟩, h8, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨s5, a9⟩, h9, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨is5, a10⟩, h10, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨sgn, a11⟩, h11, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hs, a12⟩, h12, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨lr, a13⟩, h13, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hl1, a14⟩, h14, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ll, a15⟩, h15, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ls, a16⟩, h16, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hh1, a17⟩, h17, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨hh2, a18⟩, h18, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨rhi, a19⟩, h19, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ll1, a20⟩, h20, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨ll2, a21⟩, h21, h⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨⟨rlo, a22⟩, h22, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  have hm1 := c32_mono hz0; have hm2 := c32_mono hone
  have hm3 := c32_mono h3; have hm4 := c32_mono h4; have hm5 := c32_mono h5
  have hm6 := mk_op32_mono h6; have hm7 := mk_op32_mono h7; have hm8 := mk_op32_mono h8
  have hm9 := mk_op32_mono h9; have hm10 := mk_op32_mono h10; have hm11 := mk_op32_mono h11
  have hm12 := mk_op32_mono h12; have hm13 := mk_op32_mono h13; have hm14 := mk_op32_mono h14
  have hm15 := mk_op32_mono h15; have hm16 := mk_op32_mono h16; have hm17 := mk_op32_mono h17
  have hm18 := mk_op32_mono h18; have hm19 := mk_op32_mono h19; have hm20 := mk_op32_mono h20
  have hm21 := mk_op32_mono h21; have hm22 := mk_op32_mono h22
  refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
  have ⟨e1, w1, _, l1⟩ := c32_wf_step hWF (by omega) hz0
  have ⟨e2, w2, _, l2⟩ := c32_wf_step w1 (by omega) hone
  have ⟨e3, w3, _, l3⟩ := c32_wf_step w2 (by omega) h3
  have ⟨e4, w4, _, l4⟩ := c32_wf_step w3 (by omega) h4
  have ⟨e5, w5, _, l5⟩ := c32_wf_step w4 (by omega) h5
  have ⟨e6, w6, _, l6⟩ := mk_op32_refines w5 (by omega) (by omega) (by omega) h6
  have ⟨e7, w7, _, l7⟩ := mk_op32_refines w6 (by omega) (by omega) (by omega) h7
  have ⟨e8, w8, _, l8⟩ := mk_op32_refines w7 (by omega) (by omega) (by omega) h8
  have ⟨e9, w9, _, l9⟩ := mk_op32_refines w8 (by omega) (by omega) (by omega) h9
  have ⟨e10, w10, _, l10⟩ := mk_op32_refines w9 (by omega) (by omega) (by omega) h10
  have ⟨e11, w11, _, l11⟩ := mk_op32_refines w10 (by omega) (by omega) (by omega) h11
  have ⟨e12, w12, _, l12⟩ := mk_op32_refines w11 (by omega) (by omega) (by omega) h12
  have ⟨e13, w13, _, l13⟩ := mk_op32_refines w12 (by omega) (by omega) (by omega) h13
  have ⟨e14, w14, _, l14⟩ := mk_op32_refines w13 (by omega) (by omega) (by omega) h14
  have ⟨e15, w15, _, l15⟩ := mk_op32_refines w14 (by omega) (by omega) (by omega) h15
  have ⟨e16, w16, _, l16⟩ := mk_op32_refines w15 (by omega) (by omega) (by omega) h16
  have ⟨e17, w17, _, l17⟩ := mk_op32_refines w16 (by omega) (by omega) (by omega) h17
  have ⟨e18, w18, _, l18⟩ := mk_op32_refines w17 (by omega) (by omega) (by omega) h18
  have ⟨e19, w19, _, l19⟩ := mk_op32_refines w18 (by omega) (by omega) (by omega) h19
  have ⟨e20, w20, _, l20⟩ := mk_op32_refines w19 (by omega) (by omega) (by omega) h20
  have ⟨e21, w21, _, l21⟩ := mk_op32_refines w20 (by omega) (by omega) (by omega) h21
  have ⟨e22, w22, _, l22⟩ := mk_op32_refines w21 (by omega) (by omega) hB h22
  rw [u32_0] at e1; rw [u32_1] at e2; rw [u32_26] at e3; rw [u32_31] at e4; rw [u32_all1] at e5
  dsimp only [liftRvAluOp] at e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22
  refine ⟨?_, w22, l22, by omega⟩
  rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
  rw [← e1]; dsimp only; rw [← e2]; dsimp only; rw [← e3]; dsimp only
  rw [← e4]; dsimp only; rw [← e5]; dsimp only; rw [← e6]; dsimp only
  rw [← e7]; dsimp only; rw [← e8]; dsimp only; rw [← e9]; dsimp only
  rw [← e10]; dsimp only; rw [← e11]; dsimp only; rw [← e12]; dsimp only
  rw [← e13]; dsimp only; rw [← e14]; dsimp only; rw [← e15]; dsimp only
  rw [← e16]; dsimp only; rw [← e17]; dsimp only; rw [← e18]; dsimp only
  rw [← e19]; dsimp only; rw [← e20]; dsimp only; rw [← e21]; dsimp only
  rw [← e22]

private theorem lower_binop_sym64_ltgt (aLo aHi bLo bHi : Std.U32) (a : RSymArena)
    (op : magnetite_ir_v2.BinOpV2)
    (hop : op = .LtU ∨ op = .GtU ∨ op = .LtS ∨ op = .GtS)
    (res : (Std.U32 × Std.U32) × RSymArena)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a op aLo aHi bLo bHi = ok res) :
    Lower64Goal aLo aHi bLo bHi a op res := by
  rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only [Lower64Goal]
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
    rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨hlt, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨hxor, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨heq, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨llt, a6⟩, h6, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨tie, a7⟩, h7, h⟩; simp only [uncurry_apply_pair] at h
    rcases ok_bind_elim h with ⟨⟨r, a8⟩, h8, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    have hmZ0 := c32_mono hz0; have hmOne := c32_mono hone
    have hm3 := mk_op32_mono h3; have hm4 := mk_op32_mono h4; have hm5 := mk_op32_mono h5
    have hm6 := mk_op32_mono h6; have hm7 := mk_op32_mono h7; have hm8 := mk_op32_mono h8
    refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
    have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
    have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
    have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
    have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) (by omega) (by omega) h4
    have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) (by omega) (by omega) h5
    have ⟨e6, w6, m6, l6⟩ := mk_op32_refines w5 (by omega) (by omega) (by omega) h6
    have ⟨e7, w7, m7, l7⟩ := mk_op32_refines w6 (by omega) (by omega) (by omega) h7
    have ⟨e8, w8, m8, l8⟩ := mk_op32_refines w7 (by omega) (by omega) hB h8
    rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3 e4 e5 e6 e7 e8
    refine ⟨?_, w8, l8, by omega⟩
    rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
    rw [← e1]; dsimp only; rw [← e2]; dsimp only
    rw [lowerLt64Aux]
    rw [← e3]; dsimp only; rw [← e4]; dsimp only; rw [← e5]; dsimp only
    rw [← e6]; dsimp only; rw [← e7]; dsimp only; rw [← e8]

theorem lower_binop_sym64_induct (aLo aHi bLo bHi : Std.U32) :
    ∀ (a : RSymArena) (op : magnetite_ir_v2.BinOpV2)
      (res : (Std.U32 × Std.U32) × RSymArena),
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64 a op aLo aHi bLo bHi = ok res →
      a.nodes.val.length ≤ res.2.nodes.val.length ∧
      (Sym32ArenaWF (liftSym32Arena a) →
       aLo.val < a.nodes.val.length → aHi.val < a.nodes.val.length →
       bLo.val < a.nodes.val.length → bHi.val < a.nodes.val.length →
       res.2.nodes.val.length < 4294967295 →
       (liftSym32Arena res.2, res.1.1.val, res.1.2.val) =
         lowerBinOpSym64 (liftSym32Arena a) (liftBinOpV2 op) aLo.val aHi.val bLo.val bHi.val ∧
       Sym32ArenaWF (liftSym32Arena res.2) ∧
       res.1.1.val < res.2.nodes.val.length ∧
       res.1.2.val < res.2.nodes.val.length) := by
  intro a op res h
  cases op with
  | Add => exact lower_binop_sym64_add aLo aHi bLo bHi a res h
  | Sub => exact lower_binop_sym64_sub aLo aHi bLo bHi a res h
  | Shl => exact lower_binop_sym64_shl aLo aHi bLo bHi a res h
  | ShrU => exact lower_binop_sym64_shru aLo aHi bLo bHi a res h
  | ShrS => exact lower_binop_sym64_shrs aLo aHi bLo bHi a res h
  | LtU => exact lower_binop_sym64_ltgt aLo aHi bLo bHi a .LtU (Or.inl rfl) res h
  | GtU => exact lower_binop_sym64_ltgt aLo aHi bLo bHi a .GtU (Or.inr (Or.inl rfl)) res h
  | LtS => exact lower_binop_sym64_ltgt aLo aHi bLo bHi a .LtS (Or.inr (Or.inr (Or.inl rfl))) res h
  | GtS => exact lower_binop_sym64_ltgt aLo aHi bLo bHi a .GtS (Or.inr (Or.inr (Or.inr rfl))) res h
  | And | Or | Xor =>
      rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
      rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨lo, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨hi, a4⟩, h4, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have hmZ0 := c32_mono hz0; have hmOne := c32_mono hone
      have hm3 := mk_op32_mono h3; have hm4 := mk_op32_mono h4
      refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
      have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
      have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
      have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
      have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) (by omega) hB h4
      rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3 e4
      refine ⟨?_, w4, by omega, l4⟩
      rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
      rw [← e1]; dsimp only; rw [← e2]; dsimp only
      rw [← e3]; dsimp only; rw [← e4]
  | Eq | Ne =>
      rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
      rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨xlo, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨xhi, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨diff, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨r, a6⟩, h6, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have hmZ0 := c32_mono hz0; have hmOne := c32_mono hone
      have hm3 := mk_op32_mono h3; have hm4 := mk_op32_mono h4; have hm5 := mk_op32_mono h5; have hm6 := mk_op32_mono h6
      refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
      have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
      have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
      have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
      have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) (by omega) (by omega) h4
      have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) (by omega) (by omega) h5
      have ⟨e6, w6, m6, l6⟩ := mk_op32_refines w5 (by omega) (by omega) hB h6
      rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3 e4 e5 e6
      refine ⟨?_, w6, l6, by omega⟩
      rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
      rw [← e1]; dsimp only; rw [← e2]; dsimp only
      rw [← e3]; dsimp only; rw [← e4]; dsimp only
      rw [← e5]; dsimp only; rw [← e6]
  | LeU | GeU | LeS | GeS =>
      rcases res with ⟨⟨rLo, rHi⟩, a'⟩; dsimp only
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym64.eq_1] at h
      rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨⟨sub, _⟩, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨r, a4⟩, h4, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have hmZ0 := c32_mono hz0; have hmOne := c32_mono hone
      have ⟨hm3, hsp3⟩ := lower_binop_sym64_ltgt aLo aHi bLo bHi a2 _ (by simp) _ h3
      dsimp only at hm3 hsp3
      have hm4 := mk_op32_mono h4
      refine ⟨by omega, fun hWF hAL hAH hBL hBH hB => ?_⟩
      have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
      have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
      have ⟨e3, w3, l3a, _⟩ := hsp3 w2 (by omega) (by omega) (by omega) (by omega) (by omega)
      have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 l3a (by omega) hB h4
      rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftBinOpV2, liftRvAluOp] at e3 e4
      refine ⟨?_, w4, l4, by omega⟩
      rw [lowerBinOpSym64] at e3
      rw [lowerBinOpSym64]; dsimp only [liftBinOpV2]
      rw [← e1]; dsimp only; rw [← e2]; dsimp only
      cases h1 : c32 (liftSym32Arena a2) 0 with | mk n2 zero2 =>
      rw [h1] at e3; dsimp only at e3 ⊢
      cases h2 : c32 n2 1 with | mk n3 one2 =>
      rw [h2] at e3; dsimp only at e3 ⊢
      simp only [Prod.mk.injEq] at e3; rcases e3 with ⟨e3a, e3b, _⟩
      rw [← e3a, ← e3b, ← e4]

theorem lower_binop_sym_mono {a a' : RSymArena} {op : magnetite_ir_v2.BinOpV2} {opTy : magnetite_ir_v2.IntTy}
    {aLo aHi bLo bHi rLo rHi : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym a op opTy aLo aHi bLo bHi =
      ok ((rLo, rHi), a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym at h
  rw [intTy_is_64_spec, bind_ok] at h
  cases h64 : (liftIntTy opTy).is64 with
  | true =>
      simp only [h64, ↓reduceIte] at h
      exact (lower_binop_sym64_induct aLo aHi bLo bHi a op ((rLo, rHi), a') h).1
  | false =>
      simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
      have hm1 := c32_mono hz0; have hm2 := c32_mono hone
      cases op
      all_goals
        repeat (first
          | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega)
          | (rcases ok_bind_elim h with ⟨⟨_, _⟩, hstep, h⟩; simp only [uncurry_apply_pair] at h;
             first
             | (have := mk_op32_mono hstep)
             | (have := mask_sym32_mono hstep)
             | (have := sext_sym32_mono hstep)
             | (have := shift_mask_sym32_mono hstep)))

theorem lower_binop_sym_refines {a a' : RSymArena} {op : magnetite_ir_v2.BinOpV2} {opTy : magnetite_ir_v2.IntTy}
    {aLo aHi bLo bHi rLo rHi : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hAL : aLo.val < a.nodes.val.length) (hAH : aHi.val < a.nodes.val.length)
    (hBL : bLo.val < a.nodes.val.length) (hBH : bHi.val < a.nodes.val.length)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym a op opTy aLo aHi bLo bHi =
      ok ((rLo, rHi), a')) :
    (liftSym32Arena a', rLo.val, rHi.val) =
      lowerBinOpSym (liftSym32Arena a) (liftBinOpV2 op) (liftIntTy opTy) aLo.val aHi.val bLo.val bHi.val ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    rLo.val < a'.nodes.val.length ∧
    rHi.val < a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_binop_sym at h
  unfold lowerBinOpSym
  rw [intTy_is_64_spec, bind_ok] at h
  cases h64 : (liftIntTy opTy).is64 with
  | true =>
      simp only [h64, ↓reduceIte] at h ⊢
      have ⟨hm, hsp⟩ := lower_binop_sym64_induct aLo aHi bLo bHi a op ((rLo, rHi), a') h
      have ⟨he, hw, hl1, hl2⟩ := hsp hWF hAL hAH hBL hBH hBound
      exact ⟨he, hw, hm, hl1, hl2⟩
  | false =>
      simp only [h64, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨one, a2⟩, hone, h⟩; simp only [uncurry_apply_pair] at h
      have hm1 := c32_mono hz0; have hm2 := c32_mono hone
      cases op with
      | Add | Sub =>
          rcases ok_bind_elim h with ⟨⟨s, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a4⟩, h4, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := mk_op32_mono h3; have hm4 := mask_sym32_mono h4
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := mask_sym32_refines w3 l3 hBound h4
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3
          refine ⟨?_, w4, by omega, l4, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4]
      | And | Or | Xor | LtU | GtU =>
          rcases ok_bind_elim h with ⟨⟨r, a3⟩, h3, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := mk_op32_mono h3
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) hBound h3
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3
          refine ⟨?_, w3, by omega, l3, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3]
      | Shl =>
          rcases ok_bind_elim h with ⟨⟨sh, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨s, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a5⟩, h5, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := shift_mask_sym32_mono h3; have hm4 := mk_op32_mono h4; have hm5 := mask_sym32_mono h5
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := shift_mask_sym32_refines w2 (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) l3 (by omega) h4
          have ⟨e5, w5, m5, l5⟩ := mask_sym32_refines w4 l4 hBound h5
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e4
          refine ⟨?_, w5, by omega, l5, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4, ← e5]
      | ShrU =>
          rcases ok_bind_elim h with ⟨⟨sh, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a4⟩, h4, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := shift_mask_sym32_mono h3; have hm4 := mk_op32_mono h4
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := shift_mask_sym32_refines w2 (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) l3 hBound h4
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e4
          refine ⟨?_, w4, by omega, l4, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4]
      | ShrS =>
          rcases ok_bind_elim h with ⟨⟨sa, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨sh, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨s, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a6⟩, h6, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := sext_sym32_mono h3; have hm4 := shift_mask_sym32_mono h4
          have hm5 := mk_op32_mono h5; have hm6 := mask_sym32_mono h6
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := sext_sym32_refines w2 (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := shift_mask_sym32_refines w3 (by omega) (by omega) h4
          have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) l4 (by omega) h5
          have ⟨e6, w6, m6, l6⟩ := mask_sym32_refines w5 l5 hBound h6
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e5
          refine ⟨?_, w6, by omega, l6, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
      | Eq | Ne | LeU | GeU =>
          rcases ok_bind_elim h with ⟨⟨x, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a4⟩, h4, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := mk_op32_mono h3; have hm4 := mk_op32_mono h4
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := mk_op32_refines w2 (by omega) (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) (by omega) hBound h4
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e3 e4
          refine ⟨?_, w4, by omega, l4, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4]
      | LtS | GtS =>
          rcases ok_bind_elim h with ⟨⟨sa, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨sb, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a5⟩, h5, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := sext_sym32_mono h3; have hm4 := sext_sym32_mono h4; have hm5 := mk_op32_mono h5
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := sext_sym32_refines w2 (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := sext_sym32_refines w3 (by omega) (by omega) h4
          have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) (by omega) hBound h5
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e5
          refine ⟨?_, w5, by omega, l5, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4, ← e5]
      | LeS | GeS =>
          rcases ok_bind_elim h with ⟨⟨sa, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨sb, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨cmp, a5⟩, h5, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨r, a6⟩, h6, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := sext_sym32_mono h3; have hm4 := sext_sym32_mono h4
          have hm5 := mk_op32_mono h5; have hm6 := mk_op32_mono h6
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) hone
          have ⟨e3, w3, m3, l3⟩ := sext_sym32_refines w2 (by omega) (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := sext_sym32_refines w3 (by omega) (by omega) h4
          have ⟨e5, w5, m5, l5⟩ := mk_op32_refines w4 (by omega) (by omega) (by omega) h5
          have ⟨e6, w6, m6, l6⟩ := mk_op32_refines w5 l5 (by omega) hBound h6
          rw [u32_0] at e1; rw [u32_1] at e2; dsimp only [liftRvAluOp] at e5 e6
          refine ⟨?_, w6, by omega, l6, by omega⟩
          simp only [liftBinOpV2, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6]

theorem lower_cast_sym_mono {a a' : RSymArena} {op : magnetite_ir_v2.CastOp}
    {sTy dTy : magnetite_ir_v2.IntTy} {sLo sHi rLo rHi : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_cast_sym a op sTy dTy sLo sHi =
      ok ((rLo, rHi), a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_cast_sym at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := c32_mono hz0
  cases op with
  | ZExt => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hm1
  | Bitcast =>
      rw [intTy_is_64_spec, bind_ok] at h
      cases h64 : (liftIntTy dTy).is64 <;>
        simp only [h64, ↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h <;>
        (rcases h with ⟨_, rfl⟩; exact hm1)
  | Trunc =>
      rcases ok_bind_elim h with ⟨⟨i, a2⟩, h2, h⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      exact Nat.le_trans hm1 (mask_sym32_mono h2)
  | SExt =>
      rcases ok_bind_elim h with ⟨⟨s32, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      have hm2 := sext_sym32_mono h2
      rw [intTy_is_64_spec, bind_ok] at h
      cases h64 : (liftIntTy dTy).is64 with
      | true =>
          simp only [h64, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨hi, a4⟩, h4, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans (c32_mono h3) (mk_op32_mono h4)))
      | false =>
          simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨i, a3⟩, h3, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact Nat.le_trans hm1 (Nat.le_trans hm2 (mask_sym32_mono h3))

theorem lower_cast_sym_refines {a a' : RSymArena} {op : magnetite_ir_v2.CastOp}
    {sTy dTy : magnetite_ir_v2.IntTy} {sLo sHi rLo rHi : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hSL : sLo.val < a.nodes.val.length) (hSH : sHi.val < a.nodes.val.length)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_cast_sym a op sTy dTy sLo sHi =
      ok ((rLo, rHi), a')) :
    (liftSym32Arena a', rLo.val, rHi.val) =
      lowerCastSym (liftSym32Arena a) (liftCastOp op) (liftIntTy sTy) (liftIntTy dTy) sLo.val sHi.val ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    rLo.val < a'.nodes.val.length ∧
    rHi.val < a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_cast_sym at h
  unfold lowerCastSym
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := c32_mono hz0
  cases op with
  | ZExt =>
      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF hBound hz0
      rw [u32_0] at e1
      refine ⟨?_, w1, m1, by omega, l1⟩
      simp only [liftCastOp, ← e1]
  | Bitcast =>
      rw [intTy_is_64_spec, bind_ok] at h
      cases h64 : (liftIntTy dTy).is64 with
      | true =>
          simp only [h64, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have ⟨e1, w1, m1, _⟩ := c32_wf_step hWF hBound hz0
          rw [u32_0] at e1
          refine ⟨?_, w1, m1, by omega, by omega⟩
          simp only [liftCastOp, ↓reduceIte, ← e1]
      | false =>
          simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF hBound hz0
          rw [u32_0] at e1
          refine ⟨?_, w1, m1, by omega, l1⟩
          simp only [liftCastOp, Bool.false_eq_true, ↓reduceIte, ← e1]
  | Trunc =>
      rcases ok_bind_elim h with ⟨⟨i, a2⟩, h2, h⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      have hm2 := mask_sym32_mono h2
      have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
      have ⟨e2, w2, m2, l2⟩ := mask_sym32_refines w1 (by omega) hBound h2
      rw [u32_0] at e1
      refine ⟨?_, w2, by omega, l2, by omega⟩
      simp only [liftCastOp, ← e1, ← e2]
  | SExt =>
      rcases ok_bind_elim h with ⟨⟨s32, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      have hm2 := sext_sym32_mono h2
      rw [intTy_is_64_spec, bind_ok] at h
      cases h64 : (liftIntTy dTy).is64 with
      | true =>
          simp only [h64, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨hi, a4⟩, h4, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := c32_mono h3; have hm4 := mk_op32_mono h4
          have ⟨e1, w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := sext_sym32_refines w1 (by omega) (by omega) h2
          have ⟨e3, w3, m3, l3⟩ := c32_wf_step w2 (by omega) h3
          have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) l3 hBound h4
          rw [u32_0] at e1; rw [u32_31] at e3; dsimp only [liftRvAluOp] at e4
          refine ⟨?_, w4, by omega, by omega, l4⟩
          simp only [liftCastOp, ↓reduceIte, ← e1, ← e2, ← e3, ← e4]
      | false =>
          simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨i, a3⟩, h3, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          have hm3 := mask_sym32_mono h3
          have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := sext_sym32_refines w1 (by omega) (by omega) h2
          have ⟨e3, w3, m3, l3⟩ := mask_sym32_refines w2 l2 hBound h3
          rw [u32_0] at e1
          refine ⟨?_, w3, by omega, l3, by omega⟩
          simp only [liftCastOp, Bool.false_eq_true, ↓reduceIte, ← e1, ← e2, ← e3]

theorem ir_lower_load_mono {a a' : RSymArena} {w : magnetite_ir_v2.MemWidth} {sgn : Bool}
    {dTy : magnetite_ir_v2.IntTy} {addr rLo rHi : Std.U32}
    {effs effs' : alloc.vec.Vec RMachEff}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_load a w sgn dTy addr effs =
      ok ((rLo, rHi), a', effs')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ effs.val.length ≤ effs'.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_load at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := c32_mono hz0
  cases w with
  | Byte =>
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_elim h with ⟨⟨i1, a2⟩, h2, h⟩
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        exact ⟨Nat.le_trans hm1 (intern32_mono h2), by rw [vec_push_ok he1]; simp⟩
      · simp only [↓reduceIte] at h
        rcases intTy_bit_width_spec dTy with ⟨bw, hbw, _⟩
        rw [hbw, bind_ok] at h
        split at h
        · simp only [lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨raw, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          have hm2 := intern32_mono h2
          rw [intTy_is_64_spec, bind_ok] at h
          cases h64 : (liftIntTy dTy).is64 with
          | true =>
              simp only [h64, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨i2, a4⟩, h4, h⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans (c32_mono h3) (mk_op32_mono h4))),
                by rw [vec_push_ok he1]; simp⟩
          | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨i2, a3⟩, h3, h⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (mask_sym32_mono h3)), by rw [vec_push_ok he1]; simp⟩
        · simp only [lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨i2, a2⟩, h2, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          exact ⟨Nat.le_trans hm1 (intern32_mono h2), by rw [vec_push_ok he1]; simp⟩
  | Half =>
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_elim h with ⟨⟨i1, a2⟩, h2, h⟩
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        exact ⟨Nat.le_trans hm1 (intern32_mono h2), by rw [vec_push_ok he1]; simp⟩
      · simp only [↓reduceIte] at h
        rcases intTy_bit_width_spec dTy with ⟨bw, hbw, _⟩
        rw [hbw, bind_ok] at h
        split at h
        · simp only [lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨raw, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          have hm2 := intern32_mono h2
          rw [intTy_is_64_spec, bind_ok] at h
          cases h64 : (liftIntTy dTy).is64 with
          | true =>
              simp only [h64, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨i2, a4⟩, h4, h⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans (c32_mono h3) (mk_op32_mono h4))),
                by rw [vec_push_ok he1]; simp⟩
          | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩
              exact ⟨Nat.le_trans hm1 hm2, by rw [vec_push_ok he1]; simp⟩
        · simp only [lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨i2, a2⟩, h2, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          exact ⟨Nat.le_trans hm1 (intern32_mono h2), by rw [vec_push_ok he1]; simp⟩
  | Word =>
      simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_elim h with ⟨⟨raw, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      have hm2 := intern32_mono h2
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
        exact ⟨Nat.le_trans hm1 hm2, by rw [vec_push_ok he1]; simp⟩
      · simp only [↓reduceIte, intTy_is_64_spec, bind_ok] at h
        cases h64 : (liftIntTy dTy).is64 with
        | true =>
            simp only [h64, ↓reduceIte] at h
            rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
            rcases ok_bind_elim h with ⟨⟨i1, a4⟩, h4, h⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
            exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_trans (c32_mono h3) (mk_op32_mono h4))),
              by rw [vec_push_ok he1]; simp⟩
        | false =>
            simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩
            exact ⟨Nat.le_trans hm1 hm2, by rw [vec_push_ok he1]; simp⟩
  | DWord =>
      simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_elim h with ⟨⟨c4, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨ahi, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨e2, he2, h⟩
      rcases ok_bind_elim h with ⟨⟨i2, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨i3, a5⟩, h5, h⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_trans hm1 (Nat.le_trans (c32_mono h2) (Nat.le_trans (mk_op32_mono h3)
        (Nat.le_trans (intern32_mono h4) (intern32_mono h5)))),
        by rw [vec_push_ok he2, vec_push_ok he1]; simp⟩

theorem ir_lower_load_refines {a a' : RSymArena} {w : magnetite_ir_v2.MemWidth} {sgn : Bool}
    {dTy : magnetite_ir_v2.IntTy} {addr rLo rHi : Std.U32}
    {effs effs' : alloc.vec.Vec RMachEff}
    (hWF : Sym32ArenaWF (liftSym32Arena a)) (hAddr : addr.val < a.nodes.val.length)
    (hBoundA : a'.nodes.val.length < 4294967295) (hBoundE : effs'.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_load a w sgn dTy addr effs =
      ok ((rLo, rHi), a', effs')) :
    (liftSym32Arena a', effs'.val.map liftMachEffect, rLo.val, rHi.val) =
      irLowerLoad (liftSym32Arena a) (liftMemWidth w) sgn (liftIntTy dTy) addr.val (effs.val.map liftMachEffect) ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    effs.val.length ≤ effs'.val.length ∧
    rLo.val < a'.nodes.val.length ∧
    rHi.val < a'.nodes.val.length := by
  have ⟨_, hEMono⟩ := ir_lower_load_mono h
  have hELen : effs.val.length < 2 ^ 32 := by omega
  have hKCast : (UScalar.cast .U32 (alloc.vec.Vec.len effs)).val = effs.val.length :=
    usize_cast_u32_val (by rw [vec_len_val]; exact hELen)
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_load at h
  unfold irLowerLoad
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := c32_mono hz0
  cases w with
  | Byte =>
      cases sgn with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨i1, a2⟩, h2, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          have hm2 := intern32_mono h2
          have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
          rw [u32_0] at e1'; rw [hKCast] at e2
          refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
          simp only [liftMemWidth, Bool.false_and, Bool.false_eq_true, ↓reduceIte, vec_push_ok he1,
            List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map, ← e1', ← e2]
      | true =>
          simp only [↓reduceIte] at h
          rcases intTy_bit_width_spec dTy with ⟨bw, hbw, hbwV⟩
          rw [hbw, bind_ok] at h
          by_cases hgt : (liftIntTy dTy).bitWidth > 8
          · have hgtU : (bw > 8#u32) := by change 8 < bw.val; omega
            simp only [hgtU, ↓reduceIte, lift, bind_ok] at h
            rcases ok_bind_elim h with ⟨e1, he1, h⟩
            rcases ok_bind_elim h with ⟨⟨raw, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
            have hm2 := intern32_mono h2
            rw [intTy_is_64_spec, bind_ok] at h
            cases h64 : (liftIntTy dTy).is64 with
            | true =>
                simp only [h64, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
                rcases ok_bind_elim h with ⟨⟨i2, a4⟩, h4, h⟩
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hm3 := c32_mono h3; have hm4 := mk_op32_mono h4
                have ⟨e1', w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
                have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 (by omega) h2
                have ⟨e3, w3, m3, l3⟩ := c32_wf_step w2 (by omega) h3
                have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) l3 hBoundA h4
                rw [u32_0] at e1'; rw [hKCast] at e2; rw [u32_31] at e3; dsimp only [liftRvAluOp] at e4
                refine ⟨?_, w4, by omega, by rw [vec_push_ok he1]; simp, by omega, l4⟩
                simp only [liftMemWidth, Bool.true_and, decide_eq_true hgt, ↓reduceIte, vec_push_ok he1,
                  List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map,
                  ← e1', ← e2, ← e3, ← e4]
            | false =>
                simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨⟨i2, a3⟩, h3, h⟩
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hm3 := mask_sym32_mono h3
                have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
                have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 (by omega) h2
                have ⟨e3, w3, m3, l3⟩ := mask_sym32_refines w2 l2 hBoundA h3
                rw [u32_0] at e1'; rw [hKCast] at e2
                refine ⟨?_, w3, by omega, by rw [vec_push_ok he1]; simp, l3, by omega⟩
                simp only [liftMemWidth, Bool.true_and, decide_eq_true hgt, ↓reduceIte, Bool.false_eq_true,
                  vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftMachEffect,
                  List.length_map, ← e1', ← e2, ← e3]
          · have hgtU : ¬(bw > 8#u32) := by change ¬(8 < bw.val); omega
            simp only [hgtU, ↓reduceIte, lift, bind_ok] at h
            rcases ok_bind_elim h with ⟨e1, he1, h⟩
            rcases ok_bind_elim h with ⟨⟨i2, a2⟩, h2, h⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            have hm2 := intern32_mono h2
            have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
            have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
            rw [u32_0] at e1'; rw [hKCast] at e2
            refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
            simp only [liftMemWidth, Bool.true_and, decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte,
              vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftMachEffect,
              List.length_map, ← e1', ← e2]
  | Half =>
      cases sgn with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨i1, a2⟩, h2, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          have hm2 := intern32_mono h2
          have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
          rw [u32_0] at e1'; rw [hKCast] at e2
          refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
          simp only [liftMemWidth, Bool.false_and, Bool.false_eq_true, ↓reduceIte, vec_push_ok he1,
            List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map, ← e1', ← e2]
      | true =>
          simp only [↓reduceIte] at h
          rcases intTy_bit_width_spec dTy with ⟨bw, hbw, hbwV⟩
          rw [hbw, bind_ok] at h
          by_cases hgt : (liftIntTy dTy).bitWidth > 16
          · have hgtU : (bw > 16#u32) := by change 16 < bw.val; omega
            simp only [hgtU, ↓reduceIte, lift, bind_ok] at h
            rcases ok_bind_elim h with ⟨e1, he1, h⟩
            rcases ok_bind_elim h with ⟨⟨raw, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
            have hm2 := intern32_mono h2
            rw [intTy_is_64_spec, bind_ok] at h
            cases h64 : (liftIntTy dTy).is64 with
            | true =>
                simp only [h64, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
                rcases ok_bind_elim h with ⟨⟨i2, a4⟩, h4, h⟩
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have hm3 := c32_mono h3; have hm4 := mk_op32_mono h4
                have ⟨e1', w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
                have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 (by omega) h2
                have ⟨e3, w3, m3, l3⟩ := c32_wf_step w2 (by omega) h3
                have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) l3 hBoundA h4
                rw [u32_0] at e1'; rw [hKCast] at e2; rw [u32_31] at e3; dsimp only [liftRvAluOp] at e4
                refine ⟨?_, w4, by omega, by rw [vec_push_ok he1]; simp, by omega, l4⟩
                simp only [liftMemWidth, Bool.true_and, decide_eq_true hgt, ↓reduceIte, vec_push_ok he1,
                  List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map,
                  ← e1', ← e2, ← e3, ← e4]
            | false =>
                simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
                have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
                rw [u32_0] at e1'; rw [hKCast] at e2
                refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
                simp only [liftMemWidth, Bool.true_and, decide_eq_true hgt, ↓reduceIte, Bool.false_eq_true,
                  vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftMachEffect,
                  List.length_map, ← e1', ← e2]
          · have hgtU : ¬(bw > 16#u32) := by change ¬(16 < bw.val); omega
            simp only [hgtU, ↓reduceIte, lift, bind_ok] at h
            rcases ok_bind_elim h with ⟨e1, he1, h⟩
            rcases ok_bind_elim h with ⟨⟨i2, a2⟩, h2, h⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            have hm2 := intern32_mono h2
            have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
            have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
            rw [u32_0] at e1'; rw [hKCast] at e2
            refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
            simp only [liftMemWidth, Bool.true_and, decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte,
              vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftMachEffect,
              List.length_map, ← e1', ← e2]
  | Word =>
      simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_elim h with ⟨⟨raw, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      have hm2 := intern32_mono h2
      cases sgn with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
          rw [u32_0] at e1'; rw [hKCast] at e2
          refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
          simp only [liftMemWidth, Bool.false_and, Bool.false_eq_true, ↓reduceIte, vec_push_ok he1,
            List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map, ← e1', ← e2]
      | true =>
          simp only [↓reduceIte, intTy_is_64_spec, bind_ok] at h
          cases h64 : (liftIntTy dTy).is64 with
          | true =>
              simp only [h64, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨c31, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨i1, a4⟩, h4, h⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have hm3 := c32_mono h3; have hm4 := mk_op32_mono h4
              have ⟨e1', w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
              have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 (by omega) h2
              have ⟨e3, w3, m3, l3⟩ := c32_wf_step w2 (by omega) h3
              have ⟨e4, w4, m4, l4⟩ := mk_op32_refines w3 (by omega) l3 hBoundA h4
              rw [u32_0] at e1'; rw [hKCast] at e2; rw [u32_31] at e3; dsimp only [liftRvAluOp] at e4
              refine ⟨?_, w4, by omega, by rw [vec_push_ok he1]; simp, by omega, l4⟩
              simp only [liftMemWidth, Bool.true_and, ↓reduceIte, vec_push_ok he1,
                List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map,
                ← e1', ← e2, ← e3, ← e4]
          | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
              have ⟨e2, w2, m2, l2⟩ := intern32_effLo_wf_step w1 hBoundA h2
              rw [u32_0] at e1'; rw [hKCast] at e2
              refine ⟨?_, w2, by omega, by rw [vec_push_ok he1]; simp, l2, by omega⟩
              simp only [liftMemWidth, Bool.true_and, Bool.false_eq_true, ↓reduceIte, vec_push_ok he1,
                List.map_append, List.map_cons, List.map_nil, liftMachEffect, List.length_map, ← e1', ← e2]
  | DWord =>
      simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_elim h with ⟨⟨c4, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨ahi, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨e2, he2, h⟩
      rcases ok_bind_elim h with ⟨⟨i2, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨i3, a5⟩, h5, h⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      have hm2 := c32_mono h2; have hm3 := mk_op32_mono h3; have hm4 := intern32_mono h4; have hm5 := intern32_mono h5
      have he1v := vec_push_ok he1; have he2v := vec_push_ok he2
      have hK1Cast : (UScalar.cast .U32 (alloc.vec.Vec.len e1)).val = e1.val.length :=
        usize_cast_u32_val (by rw [vec_len_val, he1v]; rw [he2v, he1v] at hBoundE; simp at hBoundE ⊢; omega)
      have ⟨e1', w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
      have ⟨e2', w2, m2, l2⟩ := c32_wf_step w1 (by omega) h2
      have ⟨e3', w3, m3, l3⟩ := mk_op32_refines w2 (by omega) l2 (by omega) h3
      have ⟨e4', w4, m4, l4⟩ := intern32_effLo_wf_step w3 (by omega) h4
      have ⟨e5', w5, m5, l5⟩ := intern32_effLo_wf_step w4 hBoundA h5
      rw [u32_0] at e1'; rw [u32_4] at e2'; rw [hKCast] at e4'; rw [hK1Cast] at e5'; dsimp only [liftRvAluOp] at e3'
      refine ⟨?_, w5, by omega, by rw [he2v, he1v]; simp, by omega, l5⟩
      simp only [liftMemWidth, he2v, he1v, List.map_append, List.map_cons, List.map_nil, liftMachEffect,
        List.length_append, List.length_cons, List.length_nil, List.length_map] at e5' ⊢
      simp only [← e1', ← e2', ← e3', ← e4', ← e5']

/-! ### `flatten_call_args_at`, `gather_edge_pairs_at`, `bind_ir_block_params_at` -/

theorem flatten_call_args_at_spec (f : magnetite_ir_v2.FunctionV2)
    (vlo vhi : Slice Std.U32) (vdef : Slice Bool) (args : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (out res : alloc.vec.Vec Std.U32),
      args.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.flatten_call_args_at f vlo vhi vdef args i out =
        ok (some res) →
      ∃ tail, flattenCallArgs (liftFunctionV2 f) (u32sToNatList vlo.val) (u32sToNatList vhi.val) vdef.val
          (u32sToNatList (args.val.drop i.val)) = some tail ∧
        u32sToNatList res.val = u32sToNatList out.val ++ tail := by
  intro n; induction n with
  | zero =>
      intro i out res hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.flatten_call_args_at] at h
      have hge : i ≥ Slice.len args := by change (Slice.len args).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      have hdrop : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨[], by simp [hdrop, u32sToNatList, flattenCallArgs], by simp⟩
  | succ k ih =>
      intro i out res hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.flatten_call_args_at] at h
      have hlt : i.val < args.val.length := by omega
      have hnotge : ¬(i ≥ Slice.len args) := by change ¬((Slice.len args).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨a32, ha32, h⟩; simp only [lift, bind_ok] at h
      have ⟨_, hga32⟩ := slice_index_ok ha32
      have haV : (UScalar.cast .Usize a32).val = a32.val := u32_cast_usize_val a32
      split at h; · simp only [ok.injEq] at h; cases h
      rename_i hltVT
      split at h; · simp only [ok.injEq] at h; cases h
      rename_i hltLo
      split at h; · simp only [ok.injEq] at h; cases h
      rename_i hltHi
      rcases ok_bind_elim h with ⟨bd, hbd, h⟩
      have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [haV] at hgbd
      cases bd with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨lo, hlo, h⟩
          rcases ok_bind_elim h with ⟨out1, hout1, h⟩
          rcases ok_bind_elim h with ⟨it, hit, h⟩
          rw [intTy_is_64_spec, bind_ok] at h
          have ⟨_, hglo⟩ := slice_index_ok hlo; rw [haV] at hglo
          have ⟨_, hgit⟩ := vec_index_ok hit; rw [haV] at hgit
          have hout1v := vec_push_ok hout1
          have hDrop : args.val.drop i.val = a32 :: args.val.drop (i.val + 1) := list_drop_cons hga32
          have hVt : (liftFunctionV2 f).valueTypes[a32.val]? = some (liftIntTy it) := by
            simp [liftFunctionV2, List.getElem?_map, hgit]
          have hLoM : (u32sToNatList vlo.val)[a32.val]? = some lo.val := by
            simp [u32sToNatList, List.getElem?_map, hglo]
          cases h64 : (liftIntTy it).is64 with
          | true =>
              simp only [h64, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨out2, hout2, h⟩
              rcases ok_bind_elim hout2 with ⟨hi, hhi, hout2⟩
              rcases ok_bind_elim h with ⟨i7, hi7, hrec⟩
              have ⟨_, hghi⟩ := slice_index_ok hhi; rw [haV] at hghi
              have hHiM : (u32sToNatList vhi.val)[a32.val]? = some hi.val := by
                simp [u32sToNatList, List.getElem?_map, hghi]
              have hout2v := vec_push_ok hout2
              have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
              rcases ih i7 out2 res (by rw [hi7v]; omega) hrec with
                ⟨tail, hfl, hres⟩
              rw [hi7v] at hfl
              refine ⟨lo.val :: hi.val :: tail, ?_, ?_⟩
              · rw [hDrop]; simp only [u32sToNatList, List.map_cons, flattenCallArgs]
                simp only [u32sToNatList] at hLoM hHiM hfl
                rw [hVt, hLoM, hHiM, hgbd, hfl]; simp [h64]
              · rw [hres, hout2v, hout1v]; simp [u32sToNatList, List.append_assoc]
          | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
              rcases ok_bind_elim h with ⟨i7, hi7, hrec⟩
              have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
              have hHiLt : a32.val < vhi.val.length := by
                have : ¬((Slice.len vhi).val ≤ (UScalar.cast .Usize a32).val) := hltHi
                rw [slice_len_val, haV] at this; omega
              have hHiM : (u32sToNatList vhi.val)[a32.val]? = some (vhi.val[a32.val]'hHiLt).val := by
                simp [u32sToNatList, List.getElem?_map, List.getElem?_eq_getElem hHiLt]
              rcases ih i7 out1 res (by rw [hi7v]; omega) hrec with
                ⟨tail, hfl, hres⟩
              rw [hi7v] at hfl
              refine ⟨lo.val :: tail, ?_, ?_⟩
              · rw [hDrop]; simp only [u32sToNatList, List.map_cons, flattenCallArgs]
                simp only [u32sToNatList] at hLoM hHiM hfl
                rw [hVt, hLoM, hHiM, hgbd, hfl]; simp [h64]
              · rw [hres, hout1v]; simp [u32sToNatList, List.append_assoc]

theorem gather_edge_pairs_at_spec (vlo vhi : Slice Std.U32) (vdef : Slice Bool) (args : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (out res : alloc.vec.Vec (Std.U32 × Std.U32)),
      args.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_edge_pairs_at vlo vhi vdef args i out =
        ok (some res) →
      ∃ tail, gatherEdgePairs (u32sToNatList vlo.val) (u32sToNatList vhi.val) vdef.val
          (u32sToNatList (args.val.drop i.val)) = some tail ∧
        u32PairsToNat res.val = u32PairsToNat out.val ++ tail := by
  intro n; induction n with
  | zero =>
      intro i out res hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_edge_pairs_at] at h
      have hge : i ≥ Slice.len args := by change (Slice.len args).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      have hdrop : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨[], by simp [hdrop, u32sToNatList, gatherEdgePairs], by simp⟩
  | succ k ih =>
      intro i out res hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_edge_pairs_at] at h
      have hlt : i.val < args.val.length := by omega
      have hnotge : ¬(i ≥ Slice.len args) := by change ¬((Slice.len args).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨a32, ha32, h⟩; simp only [lift, bind_ok] at h
      have ⟨_, hga32⟩ := slice_index_ok ha32
      have haV : (UScalar.cast .Usize a32).val = a32.val := u32_cast_usize_val a32
      split at h; · simp only [ok.injEq] at h; cases h
      split at h; · simp only [ok.injEq] at h; cases h
      rcases ok_bind_elim h with ⟨bd, hbd, h⟩
      have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [haV] at hgbd
      cases bd with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨lo, hlo, h⟩
          rcases ok_bind_elim h with ⟨hi, hhi, h⟩
          rcases ok_bind_elim h with ⟨out1, hout1, h⟩
          rcases ok_bind_elim h with ⟨i7, hi7, hrec⟩
          have ⟨_, hglo⟩ := slice_index_ok hlo; rw [haV] at hglo
          have ⟨_, hghi⟩ := slice_index_ok hhi; rw [haV] at hghi
          have hout1v := vec_push_ok hout1
          have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
          have hDrop : args.val.drop i.val = a32 :: args.val.drop (i.val + 1) := list_drop_cons hga32
          rcases ih i7 out1 res (by rw [hi7v]; omega) hrec with
            ⟨tail, hgp, hres⟩
          rw [hi7v] at hgp
          refine ⟨(lo.val, hi.val) :: tail, ?_, ?_⟩
          · rw [hDrop]; simp only [u32sToNatList, List.map_cons, gatherEdgePairs, List.getElem?_map, hglo, hghi, hgbd, Option.map_some]
            simp only [u32sToNatList] at hgp
            rw [hgp]
          · rw [hres, hout1v]; simp [u32PairsToNat, List.append_assoc]

def IrValsWF (arenaLen : Nat) (vlo vhi : List Std.U32) (vdef : List Bool) : Prop :=
  (∀ (i : Nat) (x : Std.U32), vdef[i]? = some true → vlo[i]? = some x → x.val < arenaLen) ∧
  (∀ (i : Nat) (x : Std.U32), vdef[i]? = some true → vhi[i]? = some x → x.val < arenaLen)

private theorem irValsWF_mono {n1 n2 : Nat} {vlo vhi : List Std.U32} {vdef : List Bool}
    (hle : n1 ≤ n2) (h : IrValsWF n1 vlo vhi vdef) : IrValsWF n2 vlo vhi vdef :=
  ⟨fun i x hd hl => Nat.lt_of_lt_of_le (h.1 i x hd hl) hle,
   fun i x hd hh => Nat.lt_of_lt_of_le (h.2 i x hd hh) hle⟩

private theorem irValsWF_set {n : Nat} {vlo vhi : List Std.U32} {vdef : List Bool}
    {d : Nat} {lo hi : Std.U32}
    (h : IrValsWF n vlo vhi vdef) (hLo : lo.val < n) (hHi : hi.val < n) :
    IrValsWF n (vlo.set d lo) (vhi.set d hi) (vdef.set d true) := by
  constructor
  · intro i x hd hl
    by_cases he : i = d
    · subst he
      have hlt : i < vlo.length := by
        have := (List.getElem?_eq_some_iff.mp hl).1; simpa using this
      rw [List.getElem?_set_self hlt] at hl; cases hl; exact hLo
    · rw [List.getElem?_set_ne (Ne.symm he)] at hd hl; exact h.1 i x hd hl
  · intro i x hd hh
    by_cases he : i = d
    · subst he
      have hlt : i < vhi.length := by
        have := (List.getElem?_eq_some_iff.mp hh).1; simpa using this
      rw [List.getElem?_set_self hlt] at hh; cases hh; exact hHi
    · rw [List.getElem?_set_ne (Ne.symm he)] at hd hh; exact h.2 i x hd hh

theorem bind_ir_block_params_at_mono (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : RSymArena) (vlo vhi vlo' vhi' : Slice Std.U32)
      (vdef vdef' : Slice Bool) (b : Bool),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bind_ir_block_params_at a f params i vlo vhi vdef =
        ok (b, a', vlo', vhi', vdef') →
      a.nodes.val.length ≤ a'.nodes.val.length := by
  intro n; induction n with
  | zero =>
      intro i a a' vlo vhi vlo' vhi' vdef vdef' b hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bind_ir_block_params_at] at h
      have hge : i ≥ Slice.len params := by change (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact Nat.le_refl _
  | succ k ih =>
      intro i a a' vlo vhi vlo' vhi' vdef vdef' b hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bind_ir_block_params_at] at h
      have hnotge : ¬(i ≥ Slice.len params) := by change ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨_, _, h⟩; simp only [lift, bind_ok] at h
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact Nat.le_refl _
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact Nat.le_refl _
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact Nat.le_refl _
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact Nat.le_refl _
      rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨it, hit, h⟩
      rw [intTy_is_64_spec, bind_ok] at h
      have hm1 := intern32_mono hlo
      rcases ok_bind_elim h with ⟨⟨a2, hi⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
      have hm2 : a1.nodes.val.length ≤ a2.nodes.val.length := by
        split at hhi
        · rcases ok_bind_elim hhi with ⟨⟨_, a3⟩, ha3, hok⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
          exact intern32_mono ha3
        · rcases ok_bind_elim hhi with ⟨⟨_, a3⟩, ha3, hok⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
          exact c32_mono ha3
      rcases ok_bind_elim h with ⟨vlo1, _, h⟩
      rcases ok_bind_elim h with ⟨vhi1, _, h⟩
      rcases ok_bind_elim h with ⟨vdef1, _, h⟩
      rcases ok_bind_elim h with ⟨i8, hi8, hrec⟩
      have hi8v := uscalar_add_ok hi8
      have hih := ih i8 a2 a' vlo1 vhi1 vlo' vhi' vdef1 vdef' b
        (by rw [hi8v]; change params.val.length - (i.val + 1) = k; omega) hrec
      omega

theorem bind_ir_block_params_at_refines (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32)
    (hPLen : params.val.length < 4294967295) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : RSymArena) (vlo vhi vlo' vhi' : Slice Std.U32)
      (vdef vdef' : Slice Bool),
      params.val.length - i.val = n →
      Sym32ArenaWF (liftSym32Arena a) →
      IrValsWF a.nodes.val.length vlo.val vhi.val vdef.val →
      a'.nodes.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bind_ir_block_params_at a f params i vlo vhi vdef =
        ok (true, a', vlo', vhi', vdef') →
      bindIrBlockParams (liftFunctionV2 f) (liftSym32Arena a) (u32sToNatList (params.val.drop i.val)) i.val
          (u32sToNatList vlo.val) (u32sToNatList vhi.val) vdef.val =
        some (liftSym32Arena a', u32sToNatList vlo'.val, u32sToNatList vhi'.val, vdef'.val) ∧
      Sym32ArenaWF (liftSym32Arena a') ∧
      IrValsWF a'.nodes.val.length vlo'.val vhi'.val vdef'.val ∧
      vlo'.val.length = vlo.val.length ∧ vhi'.val.length = vhi.val.length ∧ vdef'.val.length = vdef.val.length := by
  intro n; induction n with
  | zero =>
      intro i a a' vlo vhi vlo' vhi' vdef vdef' hn hWF hVWF hB h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bind_ir_block_params_at] at h
      have hge : i ≥ Slice.len params := by change (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
      have hdrop : params.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨by simp [hdrop, u32sToNatList, bindIrBlockParams], hWF, hVWF, rfl, rfl, rfl⟩
  | succ k ih =>
      intro i a a' vlo vhi vlo' vhi' vdef vdef' hn hWF hVWF hB h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bind_ir_block_params_at] at h
      have hlt : i.val < params.val.length := by omega
      have hnotge : ¬(i ≥ Slice.len params) := by change ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨p32, hp32, h⟩; simp only [lift, bind_ok] at h
      have ⟨_, hgp32⟩ := slice_index_ok hp32
      have hpV : (UScalar.cast .Usize p32).val = p32.val := u32_cast_usize_val p32
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨it, hit, h⟩
      rw [intTy_is_64_spec, bind_ok] at h
      rcases ok_bind_elim h with ⟨⟨a2, hi⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨vlo1, hvlo1, h⟩
      rcases ok_bind_elim h with ⟨vhi1, hvhi1, h⟩
      rcases ok_bind_elim h with ⟨vdef1, hvdef1, h⟩
      rcases ok_bind_elim h with ⟨i8, hi8, hrec⟩
      have hi8v := uscalar_add_ok hi8
      have hmRec := bind_ir_block_params_at_mono f params k i8 a2 a' vlo1 vhi1 vlo' vhi' vdef1 vdef' true
        (by rw [hi8v]; change params.val.length - (i.val + 1) = k; omega) hrec
      have hm2 : a1.nodes.val.length ≤ a2.nodes.val.length := by
        split at hhi
        · rcases ok_bind_elim hhi with ⟨⟨_, a3⟩, ha3, hok⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
          exact intern32_mono ha3
        · rcases ok_bind_elim hhi with ⟨⟨_, a3⟩, ha3, hok⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
          exact c32_mono ha3
      have hICast : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (by omega)
      have ⟨eLo, mLo, lLo⟩ := intern32_spec (by omega) hlo
      dsimp only [liftSym32] at eLo; rw [hICast] at eLo
      have w1 : Sym32ArenaWF (liftSym32Arena a1) := by
        have := (arenaIntern32_spec hWF (nd := .paramLo i.val) trivial).2.1; rw [← eLo] at this; exact this
      have hHiInfo :
          (liftSym32Arena a2, hi.val) =
            (if (liftIntTy it).is64 then arenaIntern32 (liftSym32Arena a1) (.paramHi i.val)
             else c32 (liftSym32Arena a1) 0) ∧
          Sym32ArenaWF (liftSym32Arena a2) ∧ hi.val < a2.nodes.val.length := by
        cases h64 : (liftIntTy it).is64 with
        | true =>
            simp only [h64, ↓reduceIte] at hhi ⊢
            rcases ok_bind_elim hhi with ⟨⟨hi1, a3⟩, ha3, hok⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
            have ⟨eHi, _, lHi⟩ := intern32_spec (by omega) ha3
            dsimp only [liftSym32] at eHi; rw [hICast] at eHi
            have w2 : Sym32ArenaWF (liftSym32Arena a3) := by
              have := (arenaIntern32_spec w1 (nd := .paramHi i.val) trivial).2.1; rw [← eHi] at this; exact this
            exact ⟨eHi, w2, lHi⟩
        | false =>
            simp only [h64, Bool.false_eq_true, ↓reduceIte] at hhi ⊢
            rcases ok_bind_elim hhi with ⟨⟨hi1, a3⟩, ha3, hok⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
            have ⟨eHi, w2, _, lHi⟩ := c32_wf_step w1 (by omega) ha3
            rw [u32_0] at eHi
            exact ⟨eHi, w2, lHi⟩
      rcases hHiInfo with ⟨eHi, w2, lHi⟩
      have ⟨hP1, hsu1⟩ := slice_update_ok hvlo1; rw [hpV] at hP1 hsu1
      have ⟨hP2, hsu2⟩ := slice_update_ok hvhi1; rw [hpV] at hP2 hsu2
      have ⟨hP3, hsu3⟩ := slice_update_ok hvdef1; rw [hpV] at hP3 hsu3
      have hVWF2 : IrValsWF a2.nodes.val.length vlo1.val vhi1.val vdef1.val := by
        rw [hsu1, hsu2, hsu3]
        exact irValsWF_set (irValsWF_mono (by omega) hVWF) (by omega) lHi
      have ⟨hih, wF, vwfF, hl1, hl2, hl3⟩ := ih i8 a2 a' vlo1 vhi1 vlo' vhi' vdef1 vdef'
        (by rw [hi8v]; change params.val.length - (i.val + 1) = k; omega) w2 hVWF2 hB hrec
      have ⟨_, hgit⟩ := vec_index_ok hit; rw [hpV] at hgit
      have hVt : (liftFunctionV2 f).valueTypes[p32.val]? = some (liftIntTy it) := by
        simp [liftFunctionV2, List.getElem?_map, hgit]
      have hDrop : params.val.drop i.val = p32 :: params.val.drop (i.val + 1) := list_drop_cons hgp32
      refine ⟨?_, wF, vwfF, by rw [hl1, hsu1]; simp, by rw [hl2, hsu2]; simp, by rw [hl3, hsu3]; simp⟩
      rw [hDrop]; simp only [u32sToNatList, List.map_cons, bindIrBlockParams]
      rw [hVt]
      simp only [List.length_map, hP1, hP2, hP3, decide_true, Bool.and_self, ↓reduceIte]
      simp only [← eLo, ← eHi]
      rw [hi8v, hsu1, hsu2, hsu3] at hih
      simpa [u32sToNatList, List.map_set] using hih

/-! ### `ir_lower_one_instr`, `ir_lower_instrs_at`, and `lower_ir_block_sym` Refinement -/

theorem ir_lower_one_instr_mono {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {f : magnetite_ir_v2.FunctionV2} {ins : magnetite_ir_v2.InstrV2} {st st' : RIrLower} {b : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_one_instr a m f ins st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_one_instr at h
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := c32_mono hz0
  cases ins with
  | Const dst ty val =>
      simp only [lift, bind_ok] at h
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      rcases ok_bind_elim h with ⟨mv, _, h⟩
      rcases ok_bind_elim h with ⟨⟨lo, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨i4, _, h⟩
      rcases ok_bind_elim h with ⟨⟨hi, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨_, _, h⟩
      rcases ok_bind_elim h with ⟨_, _, h⟩
      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_trans hm1 (Nat.le_trans (c32_mono h2) (c32_mono h3)), Nat.le_refl _⟩
  | Copy dst src =>
      simp only [lift, bind_ok] at h
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩))
      rcases ok_bind_elim h with ⟨bd, _, h⟩
      split at h
      · rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
  | Binary dst op opTy lhs rhs =>
      simp only [lift, bind_ok] at h
      by_cases hc1 : UScalar.cast .Usize dst ≥ st.val_lo.len
      · simp only [hc1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : UScalar.cast .Usize lhs ≥ st.val_lo.len
      · simp only [hc2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc2, ↓reduceIte] at h
      by_cases hc3 : UScalar.cast .Usize rhs ≥ st.val_lo.len
      · simp only [hc3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc3, ↓reduceIte] at h
      by_cases hc4 : UScalar.cast .Usize dst ≥ st.val_hi.len
      · simp only [hc4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc4, ↓reduceIte] at h
      by_cases hc5 : UScalar.cast .Usize lhs ≥ st.val_hi.len
      · simp only [hc5, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc5, ↓reduceIte] at h
      by_cases hc6 : UScalar.cast .Usize rhs ≥ st.val_hi.len
      · simp only [hc6, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc6, ↓reduceIte] at h
      by_cases hc7 : UScalar.cast .Usize dst ≥ st.val_def.len
      · simp only [hc7, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc7, ↓reduceIte] at h
      by_cases hc8 : UScalar.cast .Usize lhs ≥ st.val_def.len
      · simp only [hc8, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc8, ↓reduceIte] at h
      by_cases hc9 : UScalar.cast .Usize rhs ≥ st.val_def.len
      · simp only [hc9, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      simp only [hc9, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b1, _, h⟩
      split at h
      · rcases ok_bind_elim h with ⟨b2, _, h⟩
        split at h
        · rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨⟨⟨_, _⟩, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          exact ⟨Nat.le_trans hm1 (lower_binop_sym_mono h2), Nat.le_refl _⟩
        · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
  | Cast dst op sTy dTy src =>
      simp only [lift, bind_ok] at h
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩))
      rcases ok_bind_elim h with ⟨b1, _, h⟩
      split at h
      · rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨⟨⟨_, _⟩, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        exact ⟨Nat.le_trans hm1 (lower_cast_sym_mono h2), Nat.le_refl _⟩
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
  | Load dst w sgn dTy addr =>
      simp only [lift, bind_ok] at h
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩))
      rcases ok_bind_elim h with ⟨b1, _, h⟩
      split at h
      · rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨⟨⟨_, _⟩, a2, e2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        have ⟨hma, hme⟩ := ir_lower_load_mono h2
        exact ⟨Nat.le_trans hm1 hma, hme⟩
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
  | Store w addr val =>
      simp only [lift, bind_ok] at h
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩))
      rcases ok_bind_elim h with ⟨b1, _, h⟩
      split at h
      · rcases ok_bind_elim h with ⟨b2, _, h⟩
        split at h
        · rcases ok_bind_elim h with ⟨_, _, h⟩
          cases w with
          | DWord =>
              rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_elim h with ⟨v1, hv1, h⟩
              rcases ok_bind_elim h with ⟨⟨_, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_elim h with ⟨v2, hv2, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              exact ⟨Nat.le_trans hm1 (Nat.le_trans (c32_mono h2) (mk_op32_mono h3)),
                by rw [vec_push_ok hv2, vec_push_ok hv1]; simp⟩
          | _ =>
              rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_elim h with ⟨v1, hv1, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              exact ⟨hm1, by rw [vec_push_ok hv1]; simp⟩
        · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
  | Call dst callee args =>
      simp only [lift, bind_ok] at h
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩))
      rcases ok_bind_elim h with ⟨o, _, h⟩
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      | some fa =>
          simp only at h
          rcases ok_bind_elim h with ⟨v, hv, h⟩
          rcases ok_bind_elim h with ⟨⟨_, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          exact ⟨Nat.le_trans hm1 (Nat.le_trans (intern32_mono h2) (intern32_mono h3)),
            by rw [vec_push_ok hv]; simp⟩

theorem ir_lower_one_instr_refines {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {f : magnetite_ir_v2.FunctionV2} {ins : magnetite_ir_v2.InstrV2} {st st' : RIrLower}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hVWF : IrValsWF a.nodes.val.length st.val_lo.val st.val_hi.val st.val_def.val)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (hBoundE : st'.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_one_instr a m f ins st = ok (true, a', st')) :
    irLowerOneInstr (liftModuleV2 m) (liftFunctionV2 f) (liftSym32Arena a)
        (u32sToNatList st.val_lo.val) (u32sToNatList st.val_hi.val) st.val_def.val
        (st.effects.val.map liftMachEffect) (liftInstrV2 ins) =
      some (liftSym32Arena a', u32sToNatList st'.val_lo.val, u32sToNatList st'.val_hi.val,
        st'.val_def.val, st'.effects.val.map liftMachEffect) ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    IrValsWF a'.nodes.val.length st'.val_lo.val st'.val_hi.val st'.val_def.val ∧
    st'.val_lo.val.length = st.val_lo.val.length ∧
    st'.val_hi.val.length = st.val_hi.val.length ∧
    st'.val_def.val.length = st.val_def.val.length := by
  have ⟨hmA, hmE⟩ := ir_lower_one_instr_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_one_instr at h
  unfold irLowerOneInstr
  rcases ok_bind_elim h with ⟨⟨z0, a1⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := c32_mono hz0
  cases ins with
  | Const dst ty val =>
      simp only [lift, bind_ok] at h
      have hdV : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      rcases ok_bind_elim h with ⟨mv, hmv, h⟩
      rcases ok_bind_elim h with ⟨⟨lo, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨i4, hi4, h⟩
      rcases ok_bind_elim h with ⟨⟨hiVal, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
      rw [intTy_is_64_spec, bind_ok] at h
      rcases ok_bind_elim h with ⟨hi, hhi, h⟩
      rcases ok_bind_elim h with ⟨⟨_, bLo⟩, hbLo, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨_, bHi⟩, hbHi, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨⟨_, bDef⟩, hbDef, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩
      have hm2 := c32_mono h2; have hm3 := c32_mono h3
      have ⟨e1, w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
      have ⟨e2, w2, m2, l2⟩ := c32_wf_step w1 (by omega) h2
      have ⟨e3, w3, m3, l3⟩ := c32_wf_step w2 hBoundA h3
      rw [u32_0] at e1
      have hHiEq : hi = if (liftIntTy ty).is64 then hiVal else z0 := by
        cases h64 : (liftIntTy ty).is64 <;> simp [h64] at hhi <;> exact hhi.symm
      have hHiLt : hi.val < a3.nodes.val.length := by rw [hHiEq]; split <;> omega
      rcases mask_val_spec ty val with ⟨mv', hmv', hmvEq⟩
      rw [hmv'] at hmv; simp only [ok.injEq] at hmv; subst mv'
      have hi4Eq := u64_shr_32_eq hi4
      have ⟨hd1, _, hbLoEq⟩ := vec_index_mut_ok hbLo; rw [hdV] at hd1 hbLoEq
      have ⟨hd2, _, hbHiEq⟩ := vec_index_mut_ok hbHi; rw [hdV] at hd2 hbHiEq
      have ⟨hd3, _, hbDefEq⟩ := vec_index_mut_ok hbDef; rw [hdV] at hd3 hbDefEq
      refine ⟨?_, w3, ?_, by simp [hbLoEq], by simp [hbHiEq], by simp [hbDefEq]⟩
      · simp only [liftInstrV2, ← e1]
        have hCond : (dst.val < (u32sToNatList st.val_lo.val).length &&
            dst.val < (u32sToNatList st.val_hi.val).length &&
            dst.val < st.val_def.val.length) = true := by simp [u32sToNatList, hd1, hd2, hd3]
        rw [hCond]; simp only [↓reduceIte]
        rw [u64_cast_u32_eq, hmvEq] at e2
        rw [u64_cast_u32_eq, hi4Eq, hmvEq] at e3
        simp only [← e2, ← e3]
        have hHiV : hi.val = if (liftIntTy ty).is64 then hiVal.val else z0.val := by rw [hHiEq]; split <;> rfl
        simp [u32sToNatList, hbLoEq, hbHiEq, hbDefEq, List.map_set, hHiV]
      · rw [hbLoEq, hbHiEq, hbDefEq]
        exact irValsWF_set (irValsWF_mono (by omega) hVWF) (by omega) hHiLt
  | Copy dst src =>
      simp only [lift, bind_ok] at h
      have hdV : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hsV : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1))
      rcases ok_bind_elim h with ⟨bd, hbd, h⟩
      cases bd with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨lo, hlo, h⟩
          rcases ok_bind_elim h with ⟨⟨_, bLo⟩, hbLo, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨hi, hhi, h⟩
          rcases ok_bind_elim h with ⟨⟨_, bHi⟩, hbHi, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bDef⟩, hbDef, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          have ⟨e1, w1, m1, _⟩ := c32_wf_step hWF hBoundA hz0
          rw [u32_0] at e1
          have ⟨_, hgbd⟩ := vec_index_ok hbd; rw [hsV] at hgbd
          have ⟨_, hglo⟩ := vec_index_ok hlo; rw [hsV] at hglo
          have ⟨_, hghi⟩ := vec_index_ok hhi; rw [hsV] at hghi
          have ⟨hd1, _, hbLoEq⟩ := vec_index_mut_ok hbLo; rw [hdV] at hd1 hbLoEq
          have ⟨hd2, _, hbHiEq⟩ := vec_index_mut_ok hbHi; rw [hdV] at hd2 hbHiEq
          have ⟨hd3, _, hbDefEq⟩ := vec_index_mut_ok hbDef; rw [hdV] at hd3 hbDefEq
          have hLoLt := hVWF.1 src.val lo hgbd hglo
          have hHiLt := hVWF.2 src.val hi hgbd hghi
          refine ⟨?_, w1, ?_, by simp [hbLoEq], by simp [hbHiEq], by simp [hbDefEq]⟩
          · simp only [liftInstrV2, ← e1]
            have hCond : (dst.val < (u32sToNatList st.val_lo.val).length &&
                dst.val < (u32sToNatList st.val_hi.val).length &&
                dst.val < st.val_def.val.length) = true := by simp [u32sToNatList, hd1, hd2, hd3]
            rw [hCond]; simp only [↓reduceIte]
            simp [u32sToNatList, List.getElem?_map, hglo, hghi, hgbd, hbLoEq, hbHiEq, hbDefEq, List.map_set]
          · rw [hbLoEq, hbHiEq, hbDefEq]
            exact irValsWF_set (irValsWF_mono m1 hVWF) (by omega) (by omega)
  | Binary dst op opTy lhs rhs =>
      simp only [lift, bind_ok] at h
      have hdV : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hlV : (UScalar.cast .Usize lhs).val = lhs.val := u32_cast_usize_val lhs
      have hrV : (UScalar.cast .Usize rhs).val = rhs.val := u32_cast_usize_val rhs
      by_cases hc1 : UScalar.cast .Usize dst ≥ st.val_lo.len
      · simp only [hc1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : UScalar.cast .Usize lhs ≥ st.val_lo.len
      · simp only [hc2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc2, ↓reduceIte] at h
      by_cases hc3 : UScalar.cast .Usize rhs ≥ st.val_lo.len
      · simp only [hc3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc3, ↓reduceIte] at h
      by_cases hc4 : UScalar.cast .Usize dst ≥ st.val_hi.len
      · simp only [hc4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc4, ↓reduceIte] at h
      by_cases hc5 : UScalar.cast .Usize lhs ≥ st.val_hi.len
      · simp only [hc5, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc5, ↓reduceIte] at h
      by_cases hc6 : UScalar.cast .Usize rhs ≥ st.val_hi.len
      · simp only [hc6, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc6, ↓reduceIte] at h
      by_cases hc7 : UScalar.cast .Usize dst ≥ st.val_def.len
      · simp only [hc7, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc7, ↓reduceIte] at h
      by_cases hc8 : UScalar.cast .Usize lhs ≥ st.val_def.len
      · simp only [hc8, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc8, ↓reduceIte] at h
      by_cases hc9 : UScalar.cast .Usize rhs ≥ st.val_def.len
      · simp only [hc9, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      simp only [hc9, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bl, hbl, h⟩
      cases bl with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨br, hbr, h⟩
          cases br with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨alo, halo, h⟩
              rcases ok_bind_elim h with ⟨ahi, hahi, h⟩
              rcases ok_bind_elim h with ⟨blo, hblo, h⟩
              rcases ok_bind_elim h with ⟨bhi, hbhi, h⟩
              rcases ok_bind_elim h with ⟨⟨⟨lo, hi⟩, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, bLo⟩, hbLo, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, bHi⟩, hbHi, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, bDef⟩, hbDef, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩
              have hm2 := lower_binop_sym_mono h2
              have ⟨e1, w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
              rw [u32_0] at e1
              have ⟨_, hgbl⟩ := vec_index_ok hbl; rw [hlV] at hgbl
              have ⟨_, hgbr⟩ := vec_index_ok hbr; rw [hrV] at hgbr
              have ⟨_, hgalo⟩ := vec_index_ok halo; rw [hlV] at hgalo
              have ⟨_, hgahi⟩ := vec_index_ok hahi; rw [hlV] at hgahi
              have ⟨_, hgblo⟩ := vec_index_ok hblo; rw [hrV] at hgblo
              have ⟨_, hgbhi⟩ := vec_index_ok hbhi; rw [hrV] at hgbhi
              have hAL := hVWF.1 lhs.val alo hgbl hgalo; have hAH := hVWF.2 lhs.val ahi hgbl hgahi
              have hBL := hVWF.1 rhs.val blo hgbr hgblo; have hBH := hVWF.2 rhs.val bhi hgbr hgbhi
              have ⟨e2, w2, m2, lLo, lHi⟩ := lower_binop_sym_refines w1 (by omega) (by omega) (by omega) (by omega) hBoundA h2
              have ⟨hd1, _, hbLoEq⟩ := vec_index_mut_ok hbLo; rw [hdV] at hd1 hbLoEq
              have ⟨hd2, _, hbHiEq⟩ := vec_index_mut_ok hbHi; rw [hdV] at hd2 hbHiEq
              have ⟨hd3, _, hbDefEq⟩ := vec_index_mut_ok hbDef; rw [hdV] at hd3 hbDefEq
              refine ⟨?_, w2, ?_, by simp [hbLoEq], by simp [hbHiEq], by simp [hbDefEq]⟩
              · simp only [liftInstrV2, ← e1]
                have hCond : (dst.val < (u32sToNatList st.val_lo.val).length &&
                    dst.val < (u32sToNatList st.val_hi.val).length &&
                    dst.val < st.val_def.val.length) = true := by simp [u32sToNatList, hd1, hd2, hd3]
                rw [hCond]; simp only [↓reduceIte]
                simp only [u32sToNatList, List.getElem?_map, hgalo, hgahi, hgbl, hgblo, hgbhi, hgbr, Option.map_some, ← e2]
                simp [hbLoEq, hbHiEq, hbDefEq, List.map_set]
              · rw [hbLoEq, hbHiEq, hbDefEq]
                exact irValsWF_set (irValsWF_mono (by omega) hVWF) lLo lHi
  | Cast dst op sTy dTy src =>
      simp only [lift, bind_ok] at h
      have hdV : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hsV : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1))
      rcases ok_bind_elim h with ⟨bd, hbd, h⟩
      cases bd with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨slo, hslo, h⟩
          rcases ok_bind_elim h with ⟨shi, hshi, h⟩
          rcases ok_bind_elim h with ⟨⟨⟨lo, hi⟩, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bLo⟩, hbLo, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bHi⟩, hbHi, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bDef⟩, hbDef, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          have hm2 := lower_cast_sym_mono h2
          have ⟨e1, w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
          rw [u32_0] at e1
          have ⟨_, hgbd⟩ := vec_index_ok hbd; rw [hsV] at hgbd
          have ⟨_, hgslo⟩ := vec_index_ok hslo; rw [hsV] at hgslo
          have ⟨_, hgshi⟩ := vec_index_ok hshi; rw [hsV] at hgshi
          have hSL := hVWF.1 src.val slo hgbd hgslo; have hSH := hVWF.2 src.val shi hgbd hgshi
          have ⟨e2, w2, m2, lLo, lHi⟩ := lower_cast_sym_refines w1 (by omega) (by omega) hBoundA h2
          have ⟨hd1, _, hbLoEq⟩ := vec_index_mut_ok hbLo; rw [hdV] at hd1 hbLoEq
          have ⟨hd2, _, hbHiEq⟩ := vec_index_mut_ok hbHi; rw [hdV] at hd2 hbHiEq
          have ⟨hd3, _, hbDefEq⟩ := vec_index_mut_ok hbDef; rw [hdV] at hd3 hbDefEq
          refine ⟨?_, w2, ?_, by simp [hbLoEq], by simp [hbHiEq], by simp [hbDefEq]⟩
          · simp only [liftInstrV2, ← e1]
            have hCond : (dst.val < (u32sToNatList st.val_lo.val).length &&
                dst.val < (u32sToNatList st.val_hi.val).length &&
                dst.val < st.val_def.val.length) = true := by simp [u32sToNatList, hd1, hd2, hd3]
            rw [hCond]; simp only [↓reduceIte]
            simp only [u32sToNatList, List.getElem?_map, hgslo, hgshi, hgbd, Option.map_some, ← e2]
            simp [hbLoEq, hbHiEq, hbDefEq, List.map_set]
          · rw [hbLoEq, hbHiEq, hbDefEq]
            exact irValsWF_set (irValsWF_mono (by omega) hVWF) lLo lHi
  | Load dst w sgn dTy addr =>
      simp only [lift, bind_ok] at h
      have hdV : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have haV : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1))
      rcases ok_bind_elim h with ⟨bd, hbd, h⟩
      cases bd with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨aSym, haSym, h⟩
          rcases ok_bind_elim h with ⟨⟨⟨lo, hi⟩, a2, e2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bLo⟩, hbLo, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bHi⟩, hbHi, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bDef⟩, hbDef, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          have ⟨hm2, _⟩ := ir_lower_load_mono h2
          have ⟨e1, w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
          rw [u32_0] at e1
          have ⟨_, hgbd⟩ := vec_index_ok hbd; rw [haV] at hgbd
          have ⟨_, hgaS⟩ := vec_index_ok haSym; rw [haV] at hgaS
          have hALt := hVWF.1 addr.val aSym hgbd hgaS
          have ⟨e2Eq, w2, m2, _, lLo, lHi⟩ := ir_lower_load_refines w1 (by omega) hBoundA hBoundE h2
          have ⟨hd1, _, hbLoEq⟩ := vec_index_mut_ok hbLo; rw [hdV] at hd1 hbLoEq
          have ⟨hd2, _, hbHiEq⟩ := vec_index_mut_ok hbHi; rw [hdV] at hd2 hbHiEq
          have ⟨hd3, _, hbDefEq⟩ := vec_index_mut_ok hbDef; rw [hdV] at hd3 hbDefEq
          refine ⟨?_, w2, ?_, by simp [hbLoEq], by simp [hbHiEq], by simp [hbDefEq]⟩
          · simp only [liftInstrV2, ← e1]
            have hCond : (dst.val < (u32sToNatList st.val_lo.val).length &&
                dst.val < (u32sToNatList st.val_hi.val).length &&
                dst.val < st.val_def.val.length) = true := by simp [u32sToNatList, hd1, hd2, hd3]
            rw [hCond]; simp only [↓reduceIte]
            simp only [u32sToNatList, List.getElem?_map, hgaS, hgbd, Option.map_some, ← e2Eq]
            simp [hbLoEq, hbHiEq, hbDefEq, List.map_set]
          · rw [hbLoEq, hbHiEq, hbDefEq]
            exact irValsWF_set (irValsWF_mono (by omega) hVWF) lLo lHi
  | Store w addr val =>
      simp only [lift, bind_ok] at h
      have haV : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
      have hvV : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      rename_i hValHi
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      rcases ok_bind_elim h with ⟨ba, hba, h⟩
      cases ba with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨bv, hbv, h⟩
          cases bv with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨aSym, haSym, h⟩
              have ⟨_, hgba⟩ := vec_index_ok hba; rw [haV] at hgba
              have ⟨_, hgbv⟩ := vec_index_ok hbv; rw [hvV] at hgbv
              have ⟨_, hgaS⟩ := vec_index_ok haSym; rw [haV] at hgaS
              have hALt := hVWF.1 addr.val aSym hgba hgaS
              have hvHiLt : val.val < st.val_hi.val.length := by
                have : ¬((alloc.vec.Vec.len st.val_hi).val ≤ (UScalar.cast .Usize val).val) := hValHi
                rw [vec_len_val, hvV] at this; omega
              cases w with
              | DWord =>
                  rcases ok_bind_elim h with ⟨vloS, hvloS, h⟩
                  rcases ok_bind_elim h with ⟨e1, he1, h⟩
                  rcases ok_bind_elim h with ⟨⟨c4, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨ahi, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨vhiS, hvhiS, h⟩
                  rcases ok_bind_elim h with ⟨e2, he2, h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                  have hm2 := c32_mono h2; have hm3 := mk_op32_mono h3
                  have ⟨e1', w1, m1, _⟩ := c32_wf_step hWF (by omega) hz0
                  have ⟨e2', w2, m2, l2⟩ := c32_wf_step w1 (by omega) h2
                  have ⟨e3', w3, m3, _⟩ := mk_op32_refines w2 (by omega) l2 hBoundA h3
                  rw [u32_0] at e1'; rw [u32_4] at e2'; dsimp only [liftRvAluOp] at e3'
                  have ⟨_, hgvlo⟩ := vec_index_ok hvloS; rw [hvV] at hgvlo
                  have ⟨_, hgvhi⟩ := vec_index_ok hvhiS; rw [hvV] at hgvhi
                  refine ⟨?_, w3, irValsWF_mono (by omega) hVWF, rfl, rfl, rfl⟩
                  simp only [liftInstrV2, liftMemWidth, ← e1']
                  simp only [u32sToNatList, List.getElem?_map, hgaS, hgba, hgvlo, hgvhi, hgbv, Option.map_some, ← e2', ← e3']
                  simp [vec_push_ok he2, vec_push_ok he1, liftMachEffect, liftMemWidth, List.append_assoc]
              | Byte | Half | Word =>
                  rcases ok_bind_elim h with ⟨vloS, hvloS, h⟩
                  rcases ok_bind_elim h with ⟨e1, he1, h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                  have ⟨e1', w1, m1, _⟩ := c32_wf_step hWF hBoundA hz0
                  rw [u32_0] at e1'
                  have ⟨_, hgvlo⟩ := vec_index_ok hvloS; rw [hvV] at hgvlo
                  have hgvhi : st.val_hi.val[val.val]? = some (st.val_hi.val[val.val]'hvHiLt) :=
                    List.getElem?_eq_getElem hvHiLt
                  refine ⟨?_, w1, irValsWF_mono m1 hVWF, rfl, rfl, rfl⟩
                  simp only [liftInstrV2, liftMemWidth, ← e1']
                  simp only [u32sToNatList, List.getElem?_map, hgaS, hgba, hgvlo, hgvhi, hgbv]
                  simp [vec_push_ok he1, liftMachEffect, liftMemWidth]
  | Call dst callee args =>
      simp only [lift, bind_ok] at h
      have hdV : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hcV : (UScalar.cast .Usize callee).val = callee.val := u32_cast_usize_val callee
      repeat (split at h; · (simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1))
      simp only [vec_deref_eq] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      | some flatArgs =>
          simp only at h
          rcases ok_bind_elim h with ⟨e1, he1, h⟩
          rcases ok_bind_elim h with ⟨⟨effLo, a2⟩, h2, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨effHi, a3⟩, h3, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bLo⟩, hbLo, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨cf, hcf, h⟩
          rw [intTy_is_64_spec, bind_ok] at h
          rcases ok_bind_elim h with ⟨⟨v1, effHi1⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bHi⟩, hbHi, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨_, bDef⟩, hbDef, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩
          have hm2 := intern32_mono h2; have hm3 := intern32_mono h3
          have ⟨e1', w1, m1, l1⟩ := c32_wf_step hWF (by omega) hz0
          have ⟨e2', w2, m2, l2⟩ := intern32_effLo_wf_step w1 (by omega) h2
          have ⟨e3', w3, m3, l3⟩ := intern32_effHi_wf_step w2 hBoundA h3
          rw [u32_0] at e1'
          have hhiPair : v1 = bLo effLo ∧ effHi1 = if (liftIntTy cf.ret_ty).is64 then effHi else z0 := by
            cases h64 : (liftIntTy cf.ret_ty).is64 <;> simp [h64] at hhi <;> exact ⟨hhi.1.symm, hhi.2.symm⟩
          rcases hhiPair with ⟨rfl, rfl⟩
          have hEHiLt : (if (liftIntTy cf.ret_ty).is64 then effHi else z0).val < a3.nodes.val.length := by
            split <;> omega
          have ⟨hd1, _, hbLoEq⟩ := vec_index_mut_ok hbLo; rw [hdV] at hd1 hbLoEq
          have ⟨hd2, _, hbHiEq⟩ := vec_index_mut_ok hbHi; rw [hdV] at hd2 hbHiEq
          have ⟨hd3, _, hbDefEq⟩ := vec_index_mut_ok hbDef; rw [hdV] at hd3 hbDefEq
          have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcV] at hgcf
          have hFl := flatten_call_args_at_spec f st.val_lo.slice st.val_hi.slice st.val_def.slice args.slice
            args.val.length 0#usize _ flatArgs (by simp) ho
          rcases hFl with ⟨tail, hfl, hres⟩
          have h0u : (0#usize).val = 0 := rfl
          simp [vec_slice_val, h0u, alloc.vec.Vec.new, u32sToNatList] at hfl hres
          have hKCast : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length :=
            usize_cast_u32_val (by rw [vec_len_val]; omega)
          rw [hKCast] at e2' e3'
          refine ⟨?_, w3, ?_, by simp [hbLoEq], by simp [hbHiEq], by simp [hbDefEq]⟩
          · simp only [liftInstrV2, ← e1']
            have hCond : (dst.val < (u32sToNatList st.val_lo.val).length &&
                dst.val < (u32sToNatList st.val_hi.val).length &&
                dst.val < st.val_def.val.length) = true := by simp [u32sToNatList, hd1, hd2, hd3]
            rw [hCond]; simp only [↓reduceIte]
            have hCfM : (liftModuleV2 m).functions[callee.val]? = some (liftFunctionV2 cf) := by
              simp [liftModuleV2, List.getElem?_map, hgcf]
            rw [hCfM]; simp only [u32sToNatList] at hfl ⊢; rw [hfl]
            simp only [List.length_map, ← e2', ← e3']
            have hHiV : (if (liftIntTy cf.ret_ty).is64 then effHi else z0).val =
                if (liftFunctionV2 cf).retTy.is64 then effHi.val else z0.val := by
              change (if (liftIntTy cf.ret_ty).is64 then effHi else z0).val =
                if (liftIntTy cf.ret_ty).is64 then effHi.val else z0.val
              split <;> rfl
            simp [hbLoEq, hbHiEq, hbDefEq, vec_push_ok he1, liftMachEffect, List.map_set, hHiV, u32sToNatList, hres]
          · rw [hbLoEq, hbHiEq, hbDefEq]
            exact irValsWF_set (irValsWF_mono (by omega) hVWF) (by omega) hEHiLt

theorem ir_lower_instrs_at_mono (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (instrs : Slice magnetite_ir_v2.InstrV2) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : RSymArena) (st st' : RIrLower) (b : Bool),
      instrs.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_instrs_at a m f instrs i st = ok (b, a', st') →
      a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  intro n; induction n with
  | zero =>
      intro i a a' st st' b hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_instrs_at] at h
      have hge : i ≥ Slice.len instrs := by change (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
      intro i a a' st st' b hn h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_instrs_at] at h
      have hnotge : ¬(i ≥ Slice.len instrs) := by change ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨iv, _, h⟩
      rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, h1, h⟩; simp only [uncurry_apply_pair] at h
      have ⟨hma1, hme1⟩ := ir_lower_one_instr_mono h1
      cases b1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩; exact ⟨hma1, hme1⟩
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
          have hi2v := uscalar_add_ok hi2
          have ⟨hma2, hme2⟩ := ih i2 a1 a' st1 st' b
            (by rw [hi2v]; change instrs.val.length - (i.val + 1) = k; omega) hrec
          exact ⟨Nat.le_trans hma1 hma2, Nat.le_trans hme1 hme2⟩

theorem ir_lower_instrs_at_refines (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (instrs : Slice magnetite_ir_v2.InstrV2) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : RSymArena) (st st' : RIrLower),
      instrs.val.length - i.val = n →
      Sym32ArenaWF (liftSym32Arena a) →
      IrValsWF a.nodes.val.length st.val_lo.val st.val_hi.val st.val_def.val →
      a'.nodes.val.length < 4294967295 →
      st'.effects.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_instrs_at a m f instrs i st = ok (true, a', st') →
      irLowerInstrs (liftModuleV2 m) (liftFunctionV2 f) (liftSym32Arena a)
          ((instrs.val.drop i.val).map liftInstrV2)
          (u32sToNatList st.val_lo.val) (u32sToNatList st.val_hi.val) st.val_def.val
          (st.effects.val.map liftMachEffect) =
        some (liftSym32Arena a', u32sToNatList st'.val_lo.val, u32sToNatList st'.val_hi.val,
          st'.val_def.val, st'.effects.val.map liftMachEffect) ∧
      Sym32ArenaWF (liftSym32Arena a') ∧
      IrValsWF a'.nodes.val.length st'.val_lo.val st'.val_hi.val st'.val_def.val ∧
      st'.val_lo.val.length = st.val_lo.val.length ∧
      st'.val_hi.val.length = st.val_hi.val.length ∧
      st'.val_def.val.length = st.val_def.val.length := by
  intro n; induction n with
  | zero =>
      intro i a a' st st' hn hWF hVWF hBA hBE h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_instrs_at] at h
      have hge : i ≥ Slice.len instrs := by change (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      have hdrop : instrs.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨by simp [hdrop, irLowerInstrs], hWF, hVWF, rfl, rfl, rfl⟩
  | succ k ih =>
      intro i a a' st st' hn hWF hVWF hBA hBE h
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.ir_lower_instrs_at] at h
      have hnotge : ¬(i ≥ Slice.len instrs) := by change ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hnotge, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨iv, hiv, h⟩
      have ⟨_, hgiv⟩ := slice_index_ok hiv
      rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, h1, h⟩; simp only [uncurry_apply_pair] at h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
          have hi2v := uscalar_add_ok hi2
          have ⟨hma2, hme2⟩ := ir_lower_instrs_at_mono m f instrs k i2 a1 a' st1 st' true
            (by rw [hi2v]; change instrs.val.length - (i.val + 1) = k; omega) hrec
          have ⟨hOne, w1, vwf1, hl1, hl2, hl3⟩ :=
            ir_lower_one_instr_refines hWF hVWF (by omega) (by omega) h1
          have ⟨hRec, wF, vwfF, hl1', hl2', hl3'⟩ :=
            ih i2 a1 a' st1 st' (by rw [hi2v]; change instrs.val.length - (i.val + 1) = k; omega)
              w1 vwf1 hBA hBE hrec
          have hDrop : instrs.val.drop i.val = iv :: instrs.val.drop (i.val + 1) := list_drop_cons hgiv
          refine ⟨?_, wF, vwfF, by omega, by omega, by omega⟩
          rw [hDrop, List.map_cons, irLowerInstrs, hOne]
          rw [hi2v] at hRec; exact hRec

theorem lower_ir_block_sym_mono {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {f : magnetite_ir_v2.FunctionV2} {blk : magnetite_ir_v2.BlockV2} {o : Option RIrBlockSym}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_ir_block_sym a m f blk = ok (o, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_ir_block_sym at h
  rcases ok_bind_elim h with ⟨v, _, h⟩
  rcases ok_bind_elim h with ⟨v1, _, h⟩
  simp only [lift, bind_ok, vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨⟨b, a1, s4, s5, s6⟩, hbp, h⟩; simp only [uncurry_apply_pair] at h
  have hm1 := bind_ir_block_params_at_mono f blk.params.slice blk.params.val.length 0#usize
    a a1 _ _ s4 s5 _ s6 b (by simp) hbp
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hm1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨b1, a2, st⟩, hi, h⟩; simp only [uncurry_apply_pair] at h
      have ⟨hm2, _⟩ := ir_lower_instrs_at_mono m f blk.instrs.slice blk.instrs.val.length 0#usize
        a1 a2 _ st b1 (by simp) hi
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨z0, a3⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
          have hm3 := c32_mono hz0
          cases htm : blk.term with
          | Trap =>
              rw [htm] at h; dsimp only at h
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
          | Jump _ args =>
              rw [htm] at h; dsimp only at h
              rcases ok_bind_elim h with ⟨o1, _, h⟩
              cases o1 <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega)
          | Return val =>
              rw [htm] at h; dsimp only at h
              split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
              rcases ok_bind_elim h with ⟨b2, _, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
          | BrIf cond _ ta _ ea =>
              rw [htm] at h; dsimp only at h
              split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
              rcases ok_bind_elim h with ⟨b2, _, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨⟨_, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
                  have hm4 := mk_op32_mono h4
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨o1, _, h⟩
                  cases o1 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega
                  | some _ =>
                      rcases ok_bind_elim h with ⟨o2, _, h⟩
                      cases o2 <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; omega)

theorem lower_ir_block_sym_refines {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {f : magnetite_ir_v2.FunctionV2} {blk : magnetite_ir_v2.BlockV2} {res : RIrBlockSym}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hPLen : blk.params.val.length < 4294967295)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (hBoundE : res.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_ir_block_sym a m f blk = ok (some res, a')) :
    lowerIrBlockSym (liftSym32Arena a) (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 blk) =
      some (liftSym32Arena a', liftIrBlockSym res) ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length := by
  have hmAll := lower_ir_block_sym_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.lower_ir_block_sym at h
  rcases ok_bind_elim h with ⟨v0, hv0, h⟩
  rcases ok_bind_elim h with ⟨v1, hv1, h⟩
  have hv0v : v0.val = List.replicate f.value_types.val.length 0#u32 := by
    have := vec_from_elem_ok (cl := core.clone.CloneU32) (x := 0#u32) rfl hv0
    simpa [vec_len_val] using this
  have hv1v : v1.val = List.replicate f.value_types.val.length false := by
    have := vec_from_elem_ok (cl := core.clone.CloneBool) (x := false) rfl hv1
    simpa [vec_len_val] using this
  simp only [lift, bind_ok, vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨⟨b, a1, s4, s5, s6⟩, hbp, h⟩; simp only [uncurry_apply_pair] at h
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨b1, a2, st⟩, hi, h⟩; simp only [uncurry_apply_pair] at h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨z0, a3⟩, hz0, h⟩; simp only [uncurry_apply_pair] at h
          have hm3 := c32_mono hz0
          -- Monotonicity of tail + `st.effects = res.effects`
          have hTailBounds : a3.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects = res.effects := by
            cases htm : blk.term with
            | Trap =>
                rw [htm] at h; dsimp only at h
                simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
            | Jump _ args =>
                rw [htm] at h; dsimp only at h
                rcases ok_bind_elim h with ⟨o1, _, h⟩
                cases o1 with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                | some _ => simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
            | Return val =>
                rw [htm] at h; dsimp only at h
                split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                rcases ok_bind_elim h with ⟨b2, _, h⟩
                cases b2 with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                | true =>
                    simp only [↓reduceIte] at h
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
            | BrIf cond _ ta _ ea =>
                rw [htm] at h; dsimp only at h
                split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                rcases ok_bind_elim h with ⟨b2, _, h⟩
                cases b2 with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                | true =>
                    simp only [↓reduceIte] at h
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    rcases ok_bind_elim h with ⟨⟨_, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    rcases ok_bind_elim h with ⟨_, _, h⟩
                    rcases ok_bind_elim h with ⟨o1, _, h⟩
                    cases o1 with
                    | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                    | some _ =>
                        rcases ok_bind_elim h with ⟨o2, _, h⟩
                        cases o2 with
                        | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                        | some _ =>
                            simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                            rcases h with ⟨rfl, rfl⟩; exact ⟨mk_op32_mono h4, rfl⟩
          rcases hTailBounds with ⟨hA3Le, hEffEq⟩
          have ⟨hm2, _⟩ := ir_lower_instrs_at_mono m f blk.instrs.slice blk.instrs.val.length 0#usize
            a1 a2 _ st true (by simp) hi
          have hVWF0 : IrValsWF a.nodes.val.length v0.slice.val v0.slice.val v1.slice.val := by
            constructor
            · intro i x hd _
              rw [vec_slice_val, hv1v] at hd
              have hm := List.mem_of_getElem? hd
              rw [List.mem_replicate] at hm
              cases hm.2
            · intro i x hd _
              rw [vec_slice_val, hv1v] at hd
              have hm := List.mem_of_getElem? hd
              rw [List.mem_replicate] at hm
              cases hm.2
          have ⟨hBp, w1, vwf1, hlen1, hlen2, hlen3⟩ :=
            bind_ir_block_params_at_refines f blk.params.slice (by simpa using hPLen)
              blk.params.val.length 0#usize a a1 v0.slice v0.slice s4 s5 v1.slice s6
              (by simp) hWF hVWF0 (by omega) hbp
          have ⟨hIns, w2, vwf2, hlen1', hlen2', hlen3'⟩ :=
            ir_lower_instrs_at_refines m f blk.instrs.slice blk.instrs.val.length 0#usize
              a1 a2 { val_lo := ⟨s4⟩, val_hi := ⟨s5⟩, val_def := ⟨s6⟩, effects := alloc.vec.Vec.new _ } st
              (by simp) w1 vwf1 (by omega) (by rw [hEffEq]; exact hBoundE) hi
          have ⟨e3, w3, m3, l3⟩ := c32_wf_step w2 (by omega) hz0
          rw [u32_0] at e3
          have h0u : (0#usize).val = 0 := rfl
          have hVecMk : ∀ {α : Type} (s : Slice α), (({ slice := s } : alloc.vec.Vec α)).val = s.val := fun _ => rfl
          dsimp only at hIns
          rw [hVecMk s4, hVecMk s5, hVecMk s6] at hIns
          unfold lowerIrBlockSym
          have hBp' : bindIrBlockParams (liftFunctionV2 f) (liftSym32Arena a) (liftBlockV2 blk).params 0
              (List.replicate (liftFunctionV2 f).valueTypes.length 0)
              (List.replicate (liftFunctionV2 f).valueTypes.length 0)
              (List.replicate (liftFunctionV2 f).valueTypes.length false) =
            some (liftSym32Arena a1, u32sToNatList s4.val, u32sToNatList s5.val, s6.val) := by
            simp only [vec_slice_val, h0u, List.drop_zero, hv0v, hv1v, u32sToNatList, List.map_replicate] at hBp
            simpa [liftBlockV2, liftFunctionV2, u32sToNatList] using hBp
          have hIns' : irLowerInstrs (liftModuleV2 m) (liftFunctionV2 f) (liftSym32Arena a1)
              (liftBlockV2 blk).instrs (u32sToNatList s4.val) (u32sToNatList s5.val) s6.val [] =
            some (liftSym32Arena a2, u32sToNatList st.val_lo.val, u32sToNatList st.val_hi.val,
              st.val_def.val, st.effects.val.map liftMachEffect) := by
            simpa [vec_slice_val, h0u, alloc.vec.Vec.new, liftBlockV2] using hIns
          dsimp only
          rw [hBp']; dsimp only; rw [hIns']; dsimp only; rw [← e3]
          cases htm : blk.term with
          | Jump _ args =>
              rw [htm] at h; dsimp only at h; simp only [liftBlockV2, htm, liftTermV2] at h ⊢
              rcases ok_bind_elim h with ⟨o1, ho1, h⟩
              cases o1 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
              | some v5 =>
                  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  rcases gather_edge_pairs_at_spec st.val_lo.slice st.val_hi.slice st.val_def.slice args.slice
                    args.val.length 0#usize _ v5 (by simp) ho1 with ⟨tail, hgp, hres⟩
                  simp [vec_slice_val, h0u, alloc.vec.Vec.new, u32PairsToNat] at hgp hres
                  rw [hgp]; refine ⟨?_, w3, hmAll⟩
                  simp [liftIrBlockSym, u32PairsToNat, ← hres, alloc.vec.Vec.new]
          | Return val =>
              rw [htm] at h; dsimp only at h; simp only [liftBlockV2, htm, liftTermV2] at h ⊢
              have hvV : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
              split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
              rcases ok_bind_elim h with ⟨b2, hb2, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨i0, hi0, h⟩
                  rcases ok_bind_elim h with ⟨i1, hi1, h⟩
                  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hvV] at hgb2
                  have ⟨_, hgi0⟩ := vec_index_ok hi0; rw [hvV] at hgi0
                  have ⟨_, hgi1⟩ := vec_index_ok hi1; rw [hvV] at hgi1
                  refine ⟨?_, w3, hmAll⟩
                  simp [u32sToNatList, List.getElem?_map, hgi0, hgi1, hgb2, liftIrBlockSym,
                    u32PairsToNat, alloc.vec.Vec.new]
          | BrIf cond _ ta _ ea =>
              rw [htm] at h; dsimp only at h; simp only [liftBlockV2, htm, liftTermV2] at h ⊢
              have hcV : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
              split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
              rcases ok_bind_elim h with ⟨b2, hb2, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨clo, hclo, h⟩
                  rcases ok_bind_elim h with ⟨chi, hchi, h⟩
                  rcases ok_bind_elim h with ⟨⟨or64, a4⟩, h4, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨it, hit, h⟩
                  rw [intTy_is_64_spec, bind_ok] at h
                  rw [choose_u32_spec, bind_ok] at h
                  rcases ok_bind_elim h with ⟨o1, ho1, h⟩
                  cases o1 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                  | some v5 =>
                      rcases ok_bind_elim h with ⟨o2, ho2, h⟩
                      cases o2 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                      | some v6 =>
                          simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
                          have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hcV] at hgb2
                          have ⟨_, hgclo⟩ := vec_index_ok hclo; rw [hcV] at hgclo
                          have ⟨_, hgchi⟩ := vec_index_ok hchi; rw [hcV] at hgchi
                          have ⟨_, hgit⟩ := vec_index_ok hit; rw [hcV] at hgit
                          have hCL := vwf2.1 cond.val clo hgb2 hgclo
                          have hCH := vwf2.2 cond.val chi hgb2 hgchi
                          have ⟨e4, w4, _, _⟩ := mk_op32_refines w3 (by omega) (by omega) hBoundA h4
                          dsimp only [liftRvAluOp] at e4
                          rcases gather_edge_pairs_at_spec st.val_lo.slice st.val_hi.slice st.val_def.slice ta.slice
                            ta.val.length 0#usize _ v5 (by simp) ho1 with ⟨t1, hgp1, hres1⟩
                          rcases gather_edge_pairs_at_spec st.val_lo.slice st.val_hi.slice st.val_def.slice ea.slice
                            ea.val.length 0#usize _ v6 (by simp) ho2 with ⟨t2, hgp2, hres2⟩
                          simp [vec_slice_val, h0u, alloc.vec.Vec.new, u32PairsToNat] at hgp1 hres1 hgp2 hres2
                          have hVt : (liftFunctionV2 f).valueTypes[cond.val]? = some (liftIntTy it) := by
                            simp [liftFunctionV2, List.getElem?_map, hgit]
                          have hCsV : (if (liftIntTy it).is64 then or64 else clo).val =
                              if (liftIntTy it).is64 then or64.val else clo.val := by split <;> rfl
                          refine ⟨?_, w4, hmAll⟩
                          simp only [hVt, u32sToNatList, List.getElem?_map, hgclo, hgchi, hgb2, Option.map_some]
                          rw [← e4]
                          simp only [u32sToNatList] at hgp1 hgp2
                          rw [hgp1, hgp2]
                          simp [liftIrBlockSym, u32PairsToNat, ← hres1, ← hres2, hCsV]
          | Trap =>
              rw [htm] at h; dsimp only at h; simp only [liftBlockV2, htm, liftTermV2] at h ⊢
              simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
              refine ⟨?_, w3, hmAll⟩
              simp [liftIrBlockSym, u32PairsToNat, alloc.vec.Vec.new]

end Magnetite.Proofs.Rv32iV2IsaSymRefinement
