import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.AArch64.Syntax
import Magnetite.AArch64.Encode
import Magnetite.AArch64.Semantics
import Magnetite.AArch64.V2ValidatorSpec
import Magnetite.AArch64.V2BootImageSpec
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2IrOptRefinement

/-!
# Gate 2 AArch64 (`A64`) Aeneas Refinement (`Magnetite.Proofs.AArch64V2Refinement`)

Connects the Charon+Aeneas-extracted Rust implementations in `Magnetite.Extracted.MagnetiteV2Core`
for:
- `magnetite_v2_validator::aarch64_isa::decode_a64_bytes`
- `magnetite_v2_validator::aarch64_val::validate_aarch64_v2`
- `magnetite_v2_validator::validate_v2_aarch64_pipeline`
- `magnetite_v2_validator::aarch64_image::build_aarch64_v2_boot_image`

directly to the pure Lean 4 specifications in `Magnetite.AArch64.{Encode,V2ValidatorSpec,V2BootImageSpec}`
and `Magnetite.MiniIRv2.OptValidator`.

All top-level refinement theorems are unconditional (zero extra bounds hypotheses — monotonicity
of the symbolic 64-bit arena and effect log propagates the Rust `< NO_SYM` and
`code_bytes.len() <= 65536` guards backward to every `as u32` / `as u16` / `as u8` cast).
Standard Lean axioms only (no `sorry`, no `admit`, no `native_decide`, no `bv_decide`).
-/

namespace Magnetite.Proofs.AArch64V2Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Magnetite.MiniIRv2

private theorem ok_inj {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by
  simp only [ok.injEq] at h; exact h
open Magnetite.MiniIRv2.OptValidator
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.Semantics
open Magnetite.AArch64.V2ValidatorSpec
open Magnetite.AArch64.V2BootImageSpec
open Magnetite.Proofs.V2EvalRefinement

private theorem ok_bind_pair_elim {α β γ : Type} {x : Result (α × β)}
    {f : α → β → Result γ} {z : γ}
    (h : (do let (a, b) ← x; f a b) = ok z) :
    ∃ a b, x = ok (a, b) ∧ f a b = ok z := by
  rcases ok_bind_elim h with ⟨⟨a, b⟩, hx, hf⟩
  exact ⟨a, b, hx, hf⟩

private theorem ok_bind_triple_elim {α β γ δ : Type} {x : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {z : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok z) :
    ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok z := by
  rcases ok_bind_elim h with ⟨⟨a, b, c⟩, hx, hf⟩
  exact ⟨a, b, c, hx, hf⟩
open Magnetite.Proofs.V2IrOptRefinement

/-! ## 1. Type Aliases & AST Lift Bridges -/

abbrev RA64Instr      := magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr
abbrev RA64ValLoc     := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.AArch64ValLoc
abbrev RA64BlockPlan  := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.AArch64BlockPlan
abbrev RA64FuncPlan   := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.AArch64FuncPlan
abbrev RA64Plan       := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.AArch64Plan
abbrev RA64AluOp      := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp
abbrev RSym64         := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64
abbrev RSym64Arena    := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64Arena
abbrev RA64MachEff    := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64MachEffect
abbrev RA64MachEffect := RA64MachEff
abbrev RCmpState      := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.CmpState
abbrev RA64SymMach    := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.SymMachState
abbrev RIrLowerA64    := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.IrLowerStateA64
abbrev RIrLowerStateA64 := RIrLowerA64
abbrev RA64IrBlockSym := magnetite_ir_v2.magnetite_v2_validator.aarch64_val.IrBlockSym
abbrev RIrBlockSym    := RA64IrBlockSym
abbrev RA64BootConfig := magnetite_ir_v2.magnetite_v2_validator.aarch64_image.AArch64BootImageConfig
abbrev RA64BootImage  := magnetite_ir_v2.magnetite_v2_validator.aarch64_image.AArch64BootImage
abbrev RModuleV2      := magnetite_ir_v2.ModuleV2
abbrev RFunctionV2    := magnetite_ir_v2.FunctionV2
abbrev RBlockV2       := magnetite_ir_v2.BlockV2
abbrev RInstrV2       := magnetite_ir_v2.InstrV2

def u16ToUInt16 (x : Std.U16) : UInt16 := UInt16.ofBitVec x.bv

def u8sToRegList (xs : List Std.U8) : List Reg := xs.map (fun x => x.val)

def liftA64Instr : RA64Instr → A64Instr
  | .Movz sf rd imm16 hw      => .movz sf rd.val (u16ToUInt16 imm16) hw.val
  | .Movk sf rd imm16 hw      => .movk sf rd.val (u16ToUInt16 imm16) hw.val
  | .OrrReg sf rd rn rm       => .orrReg sf rd.val rn.val rm.val
  | .AndReg sf rd rn rm       => .andReg sf rd.val rn.val rm.val
  | .EorReg sf rd rn rm       => .eorReg sf rd.val rn.val rm.val
  | .AddReg sf rd rn rm       => .addReg sf rd.val rn.val rm.val
  | .SubReg sf rd rn rm       => .subReg sf rd.val rn.val rm.val
  | .SubsReg sf rd rn rm      => .subsReg sf rd.val rn.val rm.val
  | .AddExtUxtw rd rn rm      => .addExtUxtw rd.val rn.val rm.val
  | .AddImm sf rd rn imm12    => .addImm sf rd.val rn.val (u16ToUInt16 imm12)
  | .SubImm sf rd rn imm12    => .subImm sf rd.val rn.val (u16ToUInt16 imm12)
  | .Lslv sf rd rn rm         => .lslv sf rd.val rn.val rm.val
  | .Lsrv sf rd rn rm         => .lsrv sf rd.val rn.val rm.val
  | .Asrv sf rd rn rm         => .asrv sf rd.val rn.val rm.val
  | .Csinc sf rd rn rm cond   => .csinc sf rd.val rn.val rm.val cond.val
  | .Sbfm sf rd rn immr imms  => .sbfm sf rd.val rn.val immr.val imms.val
  | .Ldrb rt rn               => .ldrb rt.val rn.val
  | .Ldrh rt rn               => .ldrh rt.val rn.val
  | .LdrW rt rn               => .ldrW rt.val rn.val
  | .LdrsbW rt rn             => .ldrsbW rt.val rn.val
  | .LdrshW rt rn             => .ldrshW rt.val rn.val
  | .LdrsbX rt rn             => .ldrsbX rt.val rn.val
  | .LdrshX rt rn             => .ldrshX rt.val rn.val
  | .LdrswX rt rn             => .ldrswX rt.val rn.val
  | .Strb rt rn               => .strb rt.val rn.val
  | .Strh rt rn               => .strh rt.val rn.val
  | .StrW rt rn               => .strW rt.val rn.val
  | .LdrXImm rt rn imm12      => .ldrXImm rt.val rn.val (u16ToUInt16 imm12)
  | .StrXImm rt rn imm12      => .strXImm rt.val rn.val (u16ToUInt16 imm12)
  | .B imm26                  => .b (u32ToUInt32 imm26)
  | .Bl imm26                 => .bl (u32ToUInt32 imm26)
  | .Cbz sf rt imm19          => .cbz sf rt.val (u32ToUInt32 imm19)
  | .Cbnz sf rt imm19         => .cbnz sf rt.val (u32ToUInt32 imm19)
  | .Ret                      => .ret

def liftAArch64ValLoc : RA64ValLoc → AArch64ValLoc
  | .Reg64 r   => .reg64 r.val
  | .Spill64 s => .spill64 s.val

def liftAArch64BlockPlan (bp : RA64BlockPlan) : AArch64BlockPlan :=
  { startIdx    := bp.start_idx.val
    endIdx      := bp.end_idx.val
    brIdx       := bp.br_idx.val
    elseStubIdx := bp.else_stub_idx.val
    paramLocs   := bp.param_locs.val.map liftAArch64ValLoc }

def liftAArch64FuncPlan (fp : RA64FuncPlan) : AArch64FuncPlan :=
  { entryIdx   := fp.entry_idx.val
    frameBytes := fp.frame_bytes.val
    spillSlots := fp.spill_slots.val
    savedRegs  := u8sToRegList fp.saved_regs.val
    blocks     := fp.blocks.val.map liftAArch64BlockPlan }

def liftAArch64Plan (p : RA64Plan) : AArch64Plan :=
  { funcs := p.funcs.val.map liftAArch64FuncPlan }

def liftA64AluOp : RA64AluOp → A64AluOp
  | .Add64      => .add64
  | .Sub64      => .sub64
  | .And64      => .and64
  | .Or64       => .or64
  | .Xor64      => .xor64
  | .Shl64      => .shl64
  | .ShrU64     => .shrU64
  | .ShrS64     => .shrS64
  | .Add32      => .add32
  | .Sub32      => .sub32
  | .And32      => .and32
  | .Or32       => .or32
  | .Xor32      => .xor32
  | .Shl32      => .shl32
  | .ShrU32     => .shrU32
  | .ShrS32     => .shrS32
  | .AddExtUxtw => .addExtUxtw
  | .Sxtb32     => .sxtb32
  | .Sxth32     => .sxth32
  | .Sxtb64     => .sxtb64
  | .Sxth64     => .sxth64
  | .Sxtw64     => .sxtw64
  | .Eq32       => .eq32
  | .Ne32       => .ne32
  | .LtU32      => .ltU32
  | .LeU32      => .leU32
  | .GtU32      => .gtU32
  | .GeU32      => .geU32
  | .LtS32      => .ltS32
  | .LeS32      => .leS32
  | .GtS32      => .gtS32
  | .GeS32      => .geS32
  | .Eq64       => .eq64
  | .Ne64       => .ne64
  | .LtU64      => .ltU64
  | .LeU64      => .leU64
  | .GtU64      => .gtU64
  | .GeU64      => .geU64
  | .LtS64      => .ltS64
  | .LeS64      => .leS64
  | .GtS64      => .gtS64
  | .GeS64      => .geS64

def liftSym64 : RSym64 → Sym64
  | .Const v      => .const (u64ToUInt64 v)
  | .Param i      => .param i.val
  | .Eff i        => .eff i.val
  | .MemBase      => .memBase
  | .Op op l r    => .op (liftA64AluOp op) l.val r.val

def liftA64MachEffect : RA64MachEff → A64MachEffect
  | .Load64 w s d a  => .load64 (liftMemWidth w) s d a.val
  | .Store64 w a v   => .store64 (liftMemWidth w) a.val v.val
  | .Call c args     => .call c.val (u32sToNatList args.val)

def liftSym64Arena (a : RSym64Arena) : List Sym64 :=
  a.nodes.val.map liftSym64

def liftOptSymIdA64 (x : Std.U32) : Nat := x.val

def liftCmpState (c : RCmpState) : CmpState :=
  { sf := c.sf, lhs := c.lhs.val, rhs := c.rhs.val }

def liftSymMachState (st : RA64SymMach) : SymMachState :=
  { regs    := u32sToNatList st.regs.val
    spills  := u32sToNatList st.spills.val
    effects := st.effects.val.map liftA64MachEffect
    flags   := st.flags.map liftCmpState }

def liftIrLowerStateA64 (st : RIrLowerA64) : IrLowerStateA64 :=
  { valSym  := u32sToNatList st.val_sym.val
    valDef  := st.val_def.val
    effects := st.effects.val.map liftA64MachEffect }

def liftIrBlockSym (s : RA64IrBlockSym) : IrBlockSym :=
  { effects   := s.effects.val.map liftA64MachEffect
    retSym    := s.ret_sym.val
    edge1Syms := u32sToNatList s.edge1_syms.val
    edge2Syms := u32sToNatList s.edge2_syms.val
    condSym   := s.cond_sym.val }

def liftAArch64BootImageConfig (cfg : RA64BootConfig) : AArch64BootImageConfig :=
  { imageBase   := u64ToUInt64 cfg.image_base
    stackTop    := u64ToUInt64 cfg.stack_top
    stackBudget := u64ToUInt64 cfg.stack_budget
    memBase     := u64ToUInt64 cfg.mem_base
    argsBase    := u64ToUInt64 cfg.args_base }

def liftAArch64BootImage (img : RA64BootImage) : AArch64BootImage :=
  { imageBytes      := bytesToList img.image_bytes.val
    stubBytesLen    := img.stub_bytes_len.val
    haltOffset      := img.halt_offset.val
    staticPeakStack := img.static_peak_stack.val
    argCount        := img.arg_count.val }

/-! ## 2. Scalar, Bitvector, and List Helpers -/

private theorem no_sym_val :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM.val = 4294967295 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM; rfl

private theorem noSym_eq : noSym = 4294967295 := rfl

private theorem vec_is_empty_spec {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by
  unfold alloc.vec.Vec.is_empty
  cases hv : v.val <;> simp [alloc.vec.Vec.length, hv]

private theorem slice_is_empty_spec {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = ok s.val.isEmpty := by
  unfold core.slice.Slice.is_empty
  cases hs : s.val <;> simp [hs]

private theorem isize_val_eq_iff (a b : Std.Isize) : (a = b) ↔ (a.val = b.val) :=
  ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩

private theorem u16ToUInt16_toNat (x : Std.U16) : (u16ToUInt16 x).toNat = x.val := rfl

private theorem u16_cast_u32_eq (x : Std.U16) :
    u32ToUInt32 (UScalar.cast .U32 x) = (u16ToUInt16 x).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  show (UScalar.cast .U32 x).bv = x.bv.setWidth 32
  exact UScalar.cast_bv_eq .U32 x

private theorem u16_cast_u64_eq (x : Std.U16) :
    u64ToUInt64 (UScalar.cast .U64 x) = (u16ToUInt16 x).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  show (UScalar.cast .U64 x).bv = x.bv.setWidth 64
  exact UScalar.cast_bv_eq .U64 x

private theorem u8_cast_u32_eq (x : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 x) = (u8ToUInt8 x).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  show (UScalar.cast .U32 x).bv = x.bv.setWidth 32
  exact UScalar.cast_bv_eq .U32 x

private theorem u8_cast_u32_ofNat (x : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 x) = UInt32.ofNat x.val := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hx : x.val < 256 := x.hBounds
  change (UScalar.cast .U32 x).bv.toNat = x.val % 2 ^ 32
  rw [UScalar.cast_bv_eq .U32 x, BitVec.toNat_setWidth]
  change x.val % 2 ^ 32 = x.val % 2 ^ 32
  rfl

private theorem u32_cast_u16_eq (x : Std.U32) :
    u16ToUInt16 (UScalar.cast .U16 x) = (u32ToUInt32 x).toUInt16 := by
  apply UInt16.eq_of_toBitVec_eq
  show (UScalar.cast .U16 x).bv = x.bv.setWidth 16
  exact UScalar.cast_bv_eq .U16 x

private theorem u32_cast_u8_eq (x : Std.U32) :
    u8ToUInt8 (UScalar.cast .U8 x) = (u32ToUInt32 x).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  show (UScalar.cast .U8 x).bv = x.bv.setWidth 8
  exact UScalar.cast_bv_eq .U8 x

private theorem u64_cast_u16_eq (x : Std.U64) :
    u16ToUInt16 (UScalar.cast .U16 x) = (u64ToUInt64 x).toUInt16 := by
  apply UInt16.eq_of_toBitVec_eq
  show (UScalar.cast .U16 x).bv = x.bv.setWidth 16
  exact UScalar.cast_bv_eq .U16 x

private theorem u32_cast_u64_val (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  change (UScalar.cast .U64 x).bv.toNat = x.bv.toNat
  rw [UScalar.cast_bv_eq .U64 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))

private theorem u32_cast_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  have h32 : 32 ≤ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h32
  change (UScalar.cast .Usize x).bv.toNat = x.bv.toNat
  rw [UScalar.cast_bv_eq .Usize x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)

private theorem u8_cast_usize_val (x : Std.U8) : (UScalar.cast .Usize x).val = x.val := by
  have h32 : 32 ≤ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hx : x.val < 2 ^ 8 := x.hBounds
  have hpow : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by omega)
  change (UScalar.cast .Usize x).bv.toNat = x.bv.toNat
  rw [UScalar.cast_bv_eq .Usize x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)

private theorem usize_cast_u64_val (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  have h64 : UScalarTy.Usize.numBits ≤ 64 := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have hpow : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h64
  change (UScalar.cast .U64 x).bv.toNat = x.bv.toNat
  rw [UScalar.cast_bv_eq .U64 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)

private theorem usize_cast_u64_ofNat (x : Std.Usize) :
    u64ToUInt64 (UScalar.cast .U64 x) = UInt64.ofNat x.val := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hv := usize_cast_u64_val x
  have h64 : UScalarTy.Usize.numBits ≤ 64 := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hx : x.val < 2 ^ 64 := Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) h64)
  change (UScalar.cast .U64 x).val = x.val % 2 ^ 64
  rw [hv, Nat.mod_eq_of_lt hx]

private theorem usize_cast_u32_val {x : Std.Usize} (h : x.val < 4294967296) :
    (UScalar.cast .U32 x).val = x.val := by
  change (UScalar.cast .U32 x).bv.toNat = x.val
  rw [UScalar.cast_bv_eq .U32 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

private theorem u32_cast_u16_val {x : Std.U32} (h : x.val < 65536) :
    (UScalar.cast .U16 x).val = x.val := by
  change (UScalar.cast .U16 x).bv.toNat = x.val
  rw [UScalar.cast_bv_eq .U16 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

private theorem u32_cast_u16_ofNat {x : Std.U32} (h : x.val < 65536) :
    u16ToUInt16 (UScalar.cast .U16 x) = UInt16.ofNat x.val := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hv := u32_cast_u16_val h
  change (UScalar.cast .U16 x).val = x.val % 2 ^ 16
  rw [hv, Nat.mod_eq_of_lt h]

private theorem u32_cast_u8_val {x : Std.U32} (h : x.val < 256) :
    (UScalar.cast .U8 x).val = x.val := by
  change (UScalar.cast .U8 x).bv.toNat = x.val
  rw [UScalar.cast_bv_eq .U8 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

private theorem usize_cast_u8_val {x : Std.Usize} (h : x.val < 256) :
    (UScalar.cast .U8 x).val = x.val := by
  change (UScalar.cast .U8 x).bv.toNat = x.val
  rw [UScalar.cast_bv_eq .U8 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

private theorem u32_ofNat_eq (x : Std.U32) : UInt32.ofNat x.val = u32ToUInt32 x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change x.val % 2 ^ 32 = x.val
  exact Nat.mod_eq_of_lt x.hBounds

private theorem u32ToUInt32_wrapping_add (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32])

private theorem u32ToUInt32_wrapping_sub (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_sub x y) = u32ToUInt32 x - u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32])

private theorem u32ToUInt32_complement (x : Std.U32) :
    u32ToUInt32 (~~~ x) = ~~~ (u32ToUInt32 x) :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32, UScalar.bv_not])

private theorem u32ToUInt32_lt (x y : Std.U32) : u32ToUInt32 x < u32ToUInt32 y ↔ x.val < y.val := by
  rw [UInt32.lt_iff_toNat_lt, u32ToUInt32_toNat, u32ToUInt32_toNat]

private theorem u32ToUInt32_le (x y : Std.U32) : u32ToUInt32 x ≤ u32ToUInt32 y ↔ x.val ≤ y.val := by
  rw [UInt32.le_iff_toNat_le, u32ToUInt32_toNat, u32ToUInt32_toNat]

private theorem u32_shl_i32_eq {a res : Std.U32} {sh : Std.I32} (h : a <<< sh = ok res) :
    0 ≤ sh.val ∧ sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a <<< UInt32.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar] at h
  split at h
  · rename_i hge
    simp only [UScalar.shiftLeft] at h
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have htn : sh.val.toNat < 32 := hlt
      refine ⟨hge, by omega, ?_⟩
      apply UInt32.eq_of_toBitVec_eq
      have hm : (UInt32.ofNat sh.val.toNat).toNat % 32 = sh.val.toNat := by
        change (sh.val.toNat % 2 ^ 32) % 32 = sh.val.toNat
        omega
      change a.bv.shiftLeft sh.val.toNat = a.bv <<< ((UInt32.ofNat sh.val.toNat).toNat % 32)
      rw [hm]; rfl
    · simp at h
  · simp at h

private theorem u32_shr_i32_eq {a res : Std.U32} {sh : Std.I32} (h : a >>> sh = ok res) :
    0 ≤ sh.val ∧ sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a >>> UInt32.ofNat sh.val.toNat := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar] at h
  split at h
  · rename_i hge
    simp only [UScalar.shiftRight] at h
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have htn : sh.val.toNat < 32 := hlt
      refine ⟨hge, by omega, ?_⟩
      apply UInt32.eq_of_toBitVec_eq
      have hm : (UInt32.ofNat sh.val.toNat).toNat % 32 = sh.val.toNat := by
        change (sh.val.toNat % 2 ^ 32) % 32 = sh.val.toNat
        omega
      change a.bv.ushiftRight sh.val.toNat = a.bv >>> ((UInt32.ofNat sh.val.toNat).toNat % 32)
      rw [hm]; rfl
    · simp at h
  · simp at h

private theorem u32_shl_u32_eq {a res : Std.U32} {sh : Std.U32} (h : a <<< sh = ok res) :
    sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a <<< u32ToUInt32 sh := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i h32
    simp only [ok.injEq] at h; subst h
    refine ⟨h32, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    have hm : sh.bv.toNat % 32 = sh.val := Nat.mod_eq_of_lt h32
    change a.bv.shiftLeft sh.val = a.bv <<< (sh.bv.toNat % 32)
    rw [hm]; rfl
  · simp at h

private theorem u32_shr_u32_eq {a res : Std.U32} {sh : Std.U32} (h : a >>> sh = ok res) :
    sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a >>> u32ToUInt32 sh := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · rename_i h32
    simp only [ok.injEq] at h; subst h
    refine ⟨h32, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    have hm : sh.bv.toNat % 32 = sh.val := Nat.mod_eq_of_lt h32
    change a.bv.ushiftRight sh.val = a.bv >>> (sh.bv.toNat % 32)
    rw [hm]; rfl
  · simp at h

private theorem u64_shl_i32_eq {a res : Std.U64} {sh : Std.I32} (h : a <<< sh = ok res) :
    0 ≤ sh.val ∧ sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a <<< UInt64.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar] at h
  split at h
  · rename_i hge
    simp only [UScalar.shiftLeft] at h
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have htn : sh.val.toNat < 64 := hlt
      refine ⟨hge, by omega, ?_⟩
      apply UInt64.eq_of_toBitVec_eq
      have hm : (UInt64.ofNat sh.val.toNat).toNat % 64 = sh.val.toNat := by
        change (sh.val.toNat % 2 ^ 64) % 64 = sh.val.toNat
        omega
      change a.bv.shiftLeft sh.val.toNat = a.bv <<< ((UInt64.ofNat sh.val.toNat).toNat % 64)
      rw [hm]; rfl
    · simp at h
  · simp at h

private theorem u64_shr_i32_eq {a res : Std.U64} {sh : Std.I32} (h : a >>> sh = ok res) :
    0 ≤ sh.val ∧ sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a >>> UInt64.ofNat sh.val.toNat := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar] at h
  split at h
  · rename_i hge
    simp only [UScalar.shiftRight] at h
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have htn : sh.val.toNat < 64 := hlt
      refine ⟨hge, by omega, ?_⟩
      apply UInt64.eq_of_toBitVec_eq
      have hm : (UInt64.ofNat sh.val.toNat).toNat % 64 = sh.val.toNat := by
        change (sh.val.toNat % 2 ^ 64) % 64 = sh.val.toNat
        omega
      change a.bv.ushiftRight sh.val.toNat = a.bv >>> ((UInt64.ofNat sh.val.toNat).toNat % 64)
      rw [hm]; rfl
    · simp at h
  · simp at h

private theorem u64_shl_u32_eq {a res : Std.U64} {sh : Std.U32} (h : a <<< sh = ok res) :
    sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a <<< (u32ToUInt32 sh).toUInt64 := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i h64
    simp only [ok.injEq] at h; subst h
    have h64' : sh.val < 64 := by simpa [UScalarTy.numBits] using h64
    refine ⟨h64', ?_⟩
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hm : (u32ToUInt32 sh).toUInt64.toNat % 64 = sh.val := by
      have htn : (u32ToUInt32 sh).toUInt64.toNat = sh.val := by
        change (sh.bv.setWidth 64).toNat = sh.bv.toNat
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans sh.hBounds (by decide))
      rw [htn]; exact Nat.mod_eq_of_lt h64'
    change (a.bv.shiftLeft sh.val).toNat = (a.bv <<< ((u32ToUInt32 sh).toUInt64.toNat % 64)).toNat
    rw [hm]; exact congrArg BitVec.toNat (by simp [])
  · simp at h

private theorem u64_shl_u64_eq {a res : Std.U64} {sh : Std.U64} (h : a <<< sh = ok res) :
    sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a <<< u64ToUInt64 sh := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i h64
    simp only [ok.injEq] at h; subst h
    refine ⟨h64, ?_⟩
    apply UInt64.eq_of_toBitVec_eq
    have hm : sh.bv.toNat % 64 = sh.val := Nat.mod_eq_of_lt h64
    change a.bv.shiftLeft sh.val = a.bv <<< (sh.bv.toNat % 64)
    rw [hm]; rfl
  · simp at h

private theorem u64_shr_u64_eq {a res : Std.U64} {sh : Std.U64} (h : a >>> sh = ok res) :
    sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a >>> u64ToUInt64 sh := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · rename_i h64
    simp only [ok.injEq] at h; subst h
    refine ⟨h64, ?_⟩
    apply UInt64.eq_of_toBitVec_eq
    have hm : sh.bv.toNat % 64 = sh.val := Nat.mod_eq_of_lt h64
    change a.bv.ushiftRight sh.val = a.bv >>> (sh.bv.toNat % 64)
    rw [hm]; rfl
  · simp at h

private theorem list_drop_cons {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hx : xs[i] = x := by
    have := List.getElem?_eq_getElem hi; rw [this] at h; cases h; rfl
  rw [← hx]
  exact List.drop_eq_getElem_cons hi

private theorem bytes_drop_eq_decodeA64BytesAux_step (bytes : List Std.U8) (i : Nat)
    (b0 b1 b2 b3 : Std.U8)
    (h0 : bytes[i]? = some b0) (h1 : bytes[i + 1]? = some b1)
    (h2 : bytes[i + 2]? = some b2) (h3 : bytes[i + 3]? = some b3) :
    (bytesToList bytes).drop i =
      u8ToUInt8 b0 :: u8ToUInt8 b1 :: u8ToUInt8 b2 :: u8ToUInt8 b3 :: (bytesToList bytes).drop (i + 4) := by
  have hg0 : (bytesToList bytes)[i]? = some (u8ToUInt8 b0) := by
    simp [bytesToList, List.getElem?_map, h0]
  have hg1 : (bytesToList bytes)[i + 1]? = some (u8ToUInt8 b1) := by
    simp [bytesToList, List.getElem?_map, h1]
  have hg2 : (bytesToList bytes)[i + 2]? = some (u8ToUInt8 b2) := by
    simp [bytesToList, List.getElem?_map, h2]
  have hg3 : (bytesToList bytes)[i + 3]? = some (u8ToUInt8 b3) := by
    simp [bytesToList, List.getElem?_map, h3]
  rw [list_drop_cons hg0, list_drop_cons hg1, list_drop_cons hg2, list_drop_cons hg3]

private theorem decodeA64BytesAux_len (bytes : List UInt8) (prog : List A64Instr)
    (h : decodeA64BytesAux bytes = some prog) :
    prog.length * 4 = bytes.length := by
  match bytes with
  | [] => simp [decodeA64BytesAux] at h; subst h; rfl
  | [_] | [_, _] | [_, _, _] => simp [decodeA64BytesAux] at h
  | b0 :: b1 :: b2 :: b3 :: rest =>
      unfold decodeA64BytesAux at h
      cases hd : decodeA64Word (bytes4ToWordLE b0 b1 b2 b3) with
      | none => simp [hd] at h
      | some ins =>
          cases hr : decodeA64BytesAux rest with
          | none => simp [hd, hr] at h
          | some tail =>
              simp [hd, hr] at h; subst h
              have := decodeA64BytesAux_len rest tail hr
              simp; omega

/-! ## 3. `aarch64_isa` Refinement -/

private theorem sf_bit_spec (sf : Bool) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sf_bit sf = ok (if sf then 2147483648#u32 else 0#u32) := by
  cases sf <;> rfl

private theorem is_callee_saved_reg_a64_spec (r : Std.U8) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.is_callee_saved_reg_a64 r =
      ok (isCalleeSavedRegA64 r.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.is_callee_saved_reg_a64
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X19
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X28
    isCalleeSavedRegA64 regX19 regX28
  by_cases h1 : r ≥ 19#u8
  · have h1' : 19 ≤ r.val := h1
    simp only [h1, ↓reduceIte, ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_le_iff]
    change (r.val ≤ 28) ↔ (r.val ≥ 19 ∧ r.val ≤ 28)
    omega
  · have h1' : ¬(19 ≤ r.val) := h1
    simp only [h1, ↓reduceIte, ok.injEq]
    symm
    apply Bool.eq_false_iff.mpr
    intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact h1' ht.1

private theorem is_caller_saved_reg_a64_spec (r : Std.U8) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.is_caller_saved_reg_a64 r =
      ok (isCallerSavedRegA64 r.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.is_caller_saved_reg_a64
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X17
    isCallerSavedRegA64 regX17
  simp only [ok.injEq]
  rfl

private theorem sbfm_valid_spec (sf : Bool) (immr imms : Std.U8) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sbfm_valid sf immr imms =
      ok (sbfmValid sf immr.val imms.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sbfm_valid sbfmValid
  by_cases h0 : immr != 0#u8
  · have h0v : immr.val ≠ 0 := uscalar_bne_true h0
    simp [h0, h0v]
  · have h0v : immr.val = 0 := uscalar_bne_false h0
    simp only [h0, h0v, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
    cases sf <;> simp only [↓reduceIte, Bool.false_eq_true]
    · by_cases h7 : imms = 7#u8
      · simp [h7]
      · have hv : imms.val ≠ 7 := fun e => h7 (UScalar.eq_of_val_eq e)
        simp only [h7, ↓reduceIte, ok.injEq]
        apply Bool.eq_iff_iff.mpr
        simp [uscalar_eq_iff, hv]
    · by_cases h7 : imms = 7#u8
      · simp [h7]
      · have hv : imms.val ≠ 7 := fun e => h7 (UScalar.eq_of_val_eq e)
        simp only [h7, ↓reduceIte]
        by_cases h15 : imms = 15#u8
        · simp [h15]
        · have hv15 : imms.val ≠ 15 := fun e => h15 (UScalar.eq_of_val_eq e)
          simp only [h15, ↓reduceIte, ok.injEq]
          apply Bool.eq_iff_iff.mpr
          simp [uscalar_eq_iff, hv, hv15]

private theorem u32_and_const_toNat (x m : Std.U32) (c : UInt32) (hc : u32ToUInt32 m = c) :
    (x &&& m).val = (u32ToUInt32 x &&& c).toNat := by
  rw [← hc, ← u32ToUInt32_and]; rfl

private theorem u32_and_small_lt {x : Std.U32} {m : Std.U32} (hm : m.val < 256) :
    (x &&& m).val < 256 := by
  change (x.bv &&& m.bv).toNat < 256
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right hm

private theorem sext19_spec (imm19 : Std.U32) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sext19 imm19 = ok res) :
    u64ToUInt64 res = sext19 (u32ToUInt32 imm19) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sext19 at h
  unfold sext19
  simp only [lift, bind_ok] at h
  have hM : u64ToUInt64 (UScalar.cast .U64 (imm19 &&& 524287#u32)) =
      (u32ToUInt32 imm19 &&& (0x0007FFFF : UInt32)).toUInt64 := by
    rw [u32_cast_u64_eq, u32ToUInt32_and]
    rfl
  have hBit : ((u32ToUInt32 imm19 &&& (0x0007FFFF : UInt32)).toUInt64 &&& (0x00040000 : UInt64)).toNat =
      (UScalar.cast .U64 (imm19 &&& 524287#u32) &&& 262144#u64).val := by
    rw [← hM]
    change (u64ToUInt64 (UScalar.cast .U64 (imm19 &&& 524287#u32)) &&& u64ToUInt64 262144#u64).toNat = _
    rw [← u64ToUInt64_and]; rfl
  split at h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hv : (UScalar.cast .U64 (imm19 &&& 524287#u32) &&& 262144#u64).val ≠ 0 := uscalar_bne_true hne
    have hne' : ((u32ToUInt32 imm19 &&& (0x0007FFFF : UInt32)).toUInt64 &&& (0x00040000 : UInt64) != 0) = true :=
      bne_iff_ne.mpr (fun he => hv (by rw [← hBit, he]; rfl))
    simp only [hne', ↓reduceIte, u64ToUInt64_or, hM]; rfl
  · rename_i heq
    simp only [ok.injEq] at h; subst h
    have hv : (UScalar.cast .U64 (imm19 &&& 524287#u32) &&& 262144#u64).val = 0 := uscalar_bne_false heq
    have heq0 : (u32ToUInt32 imm19 &&& (0x0007FFFF : UInt32)).toUInt64 &&& (0x00040000 : UInt64) = 0 :=
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change ((u32ToUInt32 imm19 &&& (0x0007FFFF : UInt32)).toUInt64 &&& (0x00040000 : UInt64)).toNat = 0
        rw [hBit, hv]))
    simp only [heq0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hM]

private theorem sext26_spec (imm26 : Std.U32) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sext26 imm26 = ok res) :
    u64ToUInt64 res = sext26 (u32ToUInt32 imm26) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.sext26 at h
  unfold sext26
  simp only [lift, bind_ok] at h
  have hM : u64ToUInt64 (UScalar.cast .U64 (imm26 &&& 67108863#u32)) =
      (u32ToUInt32 imm26 &&& (0x03FFFFFF : UInt32)).toUInt64 := by
    rw [u32_cast_u64_eq, u32ToUInt32_and]
    rfl
  have hBit : ((u32ToUInt32 imm26 &&& (0x03FFFFFF : UInt32)).toUInt64 &&& (0x02000000 : UInt64)).toNat =
      (UScalar.cast .U64 (imm26 &&& 67108863#u32) &&& 33554432#u64).val := by
    rw [← hM]
    change (u64ToUInt64 (UScalar.cast .U64 (imm26 &&& 67108863#u32)) &&& u64ToUInt64 33554432#u64).toNat = _
    rw [← u64ToUInt64_and]; rfl
  split at h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hv : (UScalar.cast .U64 (imm26 &&& 67108863#u32) &&& 33554432#u64).val ≠ 0 := uscalar_bne_true hne
    have hne' : ((u32ToUInt32 imm26 &&& (0x03FFFFFF : UInt32)).toUInt64 &&& (0x02000000 : UInt64) != 0) = true :=
      bne_iff_ne.mpr (fun he => hv (by rw [← hBit, he]; rfl))
    simp only [hne', ↓reduceIte, u64ToUInt64_or, hM]; rfl
  · rename_i heq
    simp only [ok.injEq] at h; subst h
    have hv : (UScalar.cast .U64 (imm26 &&& 67108863#u32) &&& 33554432#u64).val = 0 := uscalar_bne_false heq
    have heq0 : (u32ToUInt32 imm26 &&& (0x03FFFFFF : UInt32)).toUInt64 &&& (0x02000000 : UInt64) = 0 :=
      UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change ((u32ToUInt32 imm26 &&& (0x03FFFFFF : UInt32)).toUInt64 &&& (0x02000000 : UInt64)).toNat = 0
        rw [hBit, hv]))
    simp only [heq0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hM]

private theorem as_b_imm26_spec (ins : RA64Instr) {o : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.as_b_imm26 ins = ok o) :
    o.map u32ToUInt32 = asBImm26 (liftA64Instr ins) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.as_b_imm26 at h
  cases ins <;> simp only [ok.injEq] at h <;> subst h <;> rfl

private theorem as_cbz_or_cbnz_spec (ins : RA64Instr) {o : Option (Bool × Bool × Std.U8 × Std.U32)}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.as_cbz_or_cbnz ins = ok o) :
    o.map (fun (c, sf, rt, imm) => (c, sf, rt.val, u32ToUInt32 imm)) = asCbzOrCbnz (liftA64Instr ins) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.as_cbz_or_cbnz at h
  cases ins <;> simp only [ok.injEq] at h <;> subst h <;> rfl

private theorem encode_a64_instr_spec (ins : RA64Instr) {w : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr ins = ok w) :
    u32ToUInt32 w = encodeA64Instr (liftA64Instr ins) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr at h
  have hsh : ∀ {a r : Std.U32} {sh : Std.I32}, a <<< sh = ok r →
      u32ToUInt32 r = u32ToUInt32 a <<< UInt32.ofNat sh.val.toNat :=
    fun hs => (u32_shl_i32_eq hs).2.2
  cases ins <;> dsimp only at h <;> try (simp only [sf_bit_spec, lift, bind_ok] at h)
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, u16_cast_u32_eq, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, u16_cast_u32_eq, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, u16_cast_u32_eq, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, u16_cast_u32_eq, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩; rcases ok_bind_elim h with ⟨s3, hs3, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2, hsh hs3]
    cases ‹Bool› <;> rfl
  · cases ‹Bool›
    · rcases ok_bind_elim h with ⟨s0, hs0, h⟩; rcases ok_bind_elim h with ⟨s1, hs1, h⟩
      rcases ok_bind_elim h with ⟨s2, hs2, h⟩; rcases ok_bind_elim h with ⟨s3, hs3, h⟩
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs0 h; subst hs0; subst h
      simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2, hsh hs3]; rfl
    · rcases ok_bind_elim h with ⟨s0, hs0, h⟩; rcases ok_bind_elim h with ⟨s1, hs1, h⟩
      rcases ok_bind_elim h with ⟨s2, hs2, h⟩; rcases ok_bind_elim h with ⟨s3, hs3, h⟩
      simp only [↓reduceIte, ok.injEq] at hs0 h; subst hs0; subst h
      simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1, hsh hs2, hsh hs3]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, u16_cast_u32_eq, hsh hs1, hsh hs2]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
    simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, u16_cast_u32_eq, hsh hs1, hsh hs2]; rfl
  · simp only [ok.injEq] at h; subst h; simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and]; rfl
  · simp only [ok.injEq] at h; subst h; simp only [encodeA64Instr, liftA64Instr, u32ToUInt32_or, u32ToUInt32_and]; rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]
    cases ‹Bool› <;> rfl
  · rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok.injEq] at h; subst h
    simp only [encodeA64Instr, liftA64Instr, sfBit, u32ToUInt32_or, u32ToUInt32_and, u8_cast_u32_ofNat, hsh hs1]
    cases ‹Bool› <;> rfl
  · simp only [ok.injEq] at h; subst h; rfl

private theorem decode_a64_bytes_loop_spec (bytes : Slice Std.U8) :
    ∀ (n : Nat) (out : alloc.vec.Vec RA64Instr) (off : Std.Usize) (ok1 : Bool)
      (resOut : alloc.vec.Vec RA64Instr) (resOk : Bool),
      bytes.val.length - off.val = n →
      off.val % 4 = 0 →
      (∀ (ins : Std.U32) (o : Option RA64Instr),
        magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_word ins = ok o →
        o.map liftA64Instr = decodeA64Word (u32ToUInt32 ins)) →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_bytes_loop bytes out off ok1 =
        ok (resOut, resOk) →
      (if ok1 then
        if resOk then
          ∃ tail, decodeA64BytesAux ((bytesToList bytes.val).drop off.val) = some tail ∧
            resOut.val.map liftA64Instr = out.val.map liftA64Instr ++ tail
        else
          decodeA64BytesAux ((bytesToList bytes.val).drop off.val) = none
       else resOk = false) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro out off ok1 resOut resOk hn hmod hDecWord h
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_bytes_loop at h
    rw [loop] at h
    rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_bytes_loop.body at hcf
    cases ok1 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; subst hcf
        simp only [ok.injEq, Prod.mk.injEq] at hloop
        exact hloop.2.symm
    | true =>
        simp only [↓reduceIte] at hcf
        by_cases hlt : off < Slice.len bytes
        · simp only [hlt, ↓reduceIte, lift, bind_ok] at hcf
          rcases ok_bind_elim hcf with ⟨b0, hb0, hcf⟩
          rcases ok_bind_elim hcf with ⟨off1, hoff1, hcf⟩
          rcases ok_bind_elim hcf with ⟨b1, hb1, hcf⟩
          rcases ok_bind_elim hcf with ⟨s1, hs1, hcf⟩
          rcases ok_bind_elim hcf with ⟨off2, hoff2, hcf⟩
          rcases ok_bind_elim hcf with ⟨b2, hb2, hcf⟩
          rcases ok_bind_elim hcf with ⟨s2, hs2, hcf⟩
          rcases ok_bind_elim hcf with ⟨off3, hoff3, hcf⟩
          rcases ok_bind_elim hcf with ⟨b3, hb3, hcf⟩
          rcases ok_bind_elim hcf with ⟨s3, hs3, hcf⟩
          rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
          have ⟨_, hgb0⟩ := slice_index_ok hb0
          have ⟨_, hgb1⟩ := slice_index_ok hb1
          have ⟨_, hgb2⟩ := slice_index_ok hb2
          have ⟨_, hgb3⟩ := slice_index_ok hb3
          have h1u : (1#usize).val = 1 := rfl
          have h2u : (2#usize).val = 2 := rfl
          have h3u : (3#usize).val = 3 := rfl
          have h4u : (4#usize).val = 4 := rfl
          rw [uscalar_add_ok hoff1, h1u] at hgb1
          rw [uscalar_add_ok hoff2, h2u] at hgb2
          rw [uscalar_add_ok hoff3, h3u] at hgb3
          have hDrop := bytes_drop_eq_decodeA64BytesAux_step bytes.val off.val b0 b1 b2 b3 hgb0 hgb1 hgb2 hgb3
          have hWord : u32ToUInt32 ((((UScalar.cast .U32 b0) ||| s1) ||| s2) ||| s3) =
              bytes4ToWordLE (u8ToUInt8 b0) (u8ToUInt8 b1) (u8ToUInt8 b2) (u8ToUInt8 b3) := by
            rw [u32ToUInt32_or, u32ToUInt32_or, u32ToUInt32_or,
                (u32_shl_i32_eq hs1).2.2, (u32_shl_i32_eq hs2).2.2, (u32_shl_i32_eq hs3).2.2,
                u8_cast_u32_eq, u8_cast_u32_eq, u8_cast_u32_eq, u8_cast_u32_eq]
            rfl
          have hDec := hDecWord _ o ho
          rw [hWord] at hDec
          rw [hDrop, decodeA64BytesAux]
          cases o with
          | none =>
              simp only [Option.map_none] at hDec
              simp only [ok.injEq] at hcf; subst hcf
              dsimp only at hloop
              rw [loop] at hloop
              rcases ok_bind_elim hloop with ⟨cf2, hcf2, hloop2⟩
              unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_bytes_loop.body at hcf2
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf2; subst hcf2
              simp only [ok.injEq, Prod.mk.injEq] at hloop2
              have hF : resOk = false := hloop2.2.symm
              rw [hF]; simp [← hDec]
          | some ins =>
              simp only [Option.map_some] at hDec
              rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
              rcases ok_bind_elim hcf with ⟨offNext, hoffNext, hcf⟩
              simp only [ok.injEq] at hcf; subst hcf
              dsimp only at hloop
              have hout1v := vec_push_ok hout1
              have hoffv : offNext.val = off.val + 4 := by rw [uscalar_add_ok hoffNext, h4u]
              have hltLen : off.val + 4 ≤ bytes.val.length := by
                have := (slice_index_ok hb3).1
                have := uscalar_add_ok hoff3; rw [h3u] at this; omega
              have hStep := ih (bytes.val.length - offNext.val) (by omega)
                out1 offNext true resOut resOk rfl (by omega) hDecWord hloop
              rw [hoffv] at hStep
              rw [← hDec]
              cases resOk with
              | false =>
                  simp only [↓reduceIte, Bool.false_eq_true] at hStep ⊢
                  simp [hStep]
              | true =>
                  simp only [↓reduceIte] at hStep ⊢
                  rcases hStep with ⟨tail, hTail, hEq⟩
                  refine ⟨liftA64Instr ins :: tail, ?_, ?_⟩
                  · rw [hTail]
                  · rw [hEq, hout1v, List.map_append, List.map_singleton, List.append_assoc]; rfl
        · simp only [hlt, ↓reduceIte, ok.injEq] at hcf; subst hcf
          simp only [ok.injEq, Prod.mk.injEq] at hloop
          have hge : bytes.val.length ≤ off.val := by
            have : ¬(off.val < (Slice.len bytes).val) := hlt
            rw [slice_len_val] at this; omega
          have hnil : (bytesToList bytes.val).drop off.val = [] :=
            List.drop_eq_nil_of_le (by simp [bytesToList]; omega)
          rw [← hloop.1, ← hloop.2, hnil]
          exact ⟨[], rfl, by simp⟩

private theorem u32_and_eq_const_iff (x m xc : Std.U32) (mc c : UInt32)
    (hm : u32ToUInt32 m = mc := by rfl) (hc : u32ToUInt32 xc = c := by rfl) :
    ((x &&& m) = xc) ↔ (((u32ToUInt32 x &&& mc) == c) = true) := by
  rw [← hm, ← hc, ← u32ToUInt32_and, beq_iff_eq, u32ToUInt32_inj]

private theorem u32_eq_const_iff (x : Std.U32) (c : UInt32) (xc : Std.U32)
    (hc : u32ToUInt32 xc = c) : (x = xc) ↔ (u32ToUInt32 x == c) = true := by
  rw [← hc, beq_iff_eq, u32ToUInt32_inj]

private theorem u32_bne_const_iff (x : Std.U32) (c : UInt32) (xc : Std.U32)
    (hc : u32ToUInt32 xc = c) : ((x != xc) = true) ↔ ((u32ToUInt32 x != c) = true) := by
  rw [← hc, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, u32ToUInt32_inj]

private theorem u16_bne_zero_iff (x : Std.U16) :
    ((x != 0#u16) = true) ↔ ((u16ToUInt16 x != (0 : UInt16)) = true) := by
  rw [bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
  constructor
  · intro h he; apply h; exact UScalar.eq_of_val_eq (congrArg UInt16.toNat he)
  · intro h he; apply h; subst he; rfl

private theorem decode_a64_word_tail_spec (w i2 i4 : Std.U32) (res : Option RA64Instr)
    (hi2v : u32ToUInt32 i2 = u32ToUInt32 w >>> UInt32.ofNat (5#i32).val.toNat)
    (hi4v : u32ToUInt32 i4 = u32ToUInt32 w >>> UInt32.ofNat (16#i32).val.toNat)
    (ht :
      (if w &&& 4292934656#u32 = 2334146560#u32 then
        ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.AddExtUxtw
          (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) (UScalar.cast .U8 (i4 &&& 31#u32))))
      else if w &&& 2145386496#u32 = 448790528#u32 then do
        let i10 ← w >>> 10#i32
        let opc ← lift (i10 &&& 63#u32)
        if opc = 8#u32 then
          ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Lslv
            (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) (UScalar.cast .U8 (i4 &&& 31#u32))))
        else if opc = 9#u32 then
          ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Lsrv
            (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) (UScalar.cast .U8 (i4 &&& 31#u32))))
        else if opc = 10#u32 then
          ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Asrv
            (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) (UScalar.cast .U8 (i4 &&& 31#u32))))
        else ok none
      else if w &&& 2145389568#u32 = 444597248#u32 then do
        let i11 ← w >>> 12#i32
        let i12 ← lift (i11 &&& 15#u32)
        let cond ← lift (UScalar.cast .U8 i12)
        ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Csinc
          (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) (UScalar.cast .U8 (i4 &&& 31#u32)) cond))
      else if w &&& 1056964608#u32 = 956301312#u32 then do
        let size_opc ← lift (w &&& 4290772992#u32)
        let i12 ← w >>> 10#i32
        let i13 ← lift (i12 &&& 4095#u32)
        let imm12 ← lift (UScalar.cast .U16 i13)
        if size_opc = 4177526784#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.StrXImm (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) imm12))
        else if size_opc = 4181721088#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrXImm (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32)) imm12))
        else if imm12 != 0#u16 then ok none
        else if size_opc = 956301312#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Strb (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 960495616#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Ldrb (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 964689920#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrsbX (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 968884224#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrsbW (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 2030043136#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Strh (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 2034237440#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Ldrh (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 2038431744#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrshX (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 2042626048#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrshW (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 3103784960#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.StrW (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 3107979264#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrW (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else if size_opc = 3112173568#u32 then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrswX (UScalar.cast .U8 (w &&& 31#u32)) (UScalar.cast .U8 (i2 &&& 31#u32))))
        else ok none
      else ok none) = ok res) :
    res.map liftA64Instr =
      let w32 := u32ToUInt32 w
      let sf := (w32 &&& 0x80000000) != 0
      let rd := (w32 &&& 0x1F).toNat
      let rn := ((w32 >>> 5) &&& 0x1F).toNat
      let rm := ((w32 >>> 16) &&& 0x1F).toNat
      if (w32 &&& 0xFFE0FC00) == 0x8B204000 then some (.addExtUxtw rd rn rm)
      else if (w32 &&& 0x7FE00000) == 0x1AC00000 then
        let opc := (w32 >>> 10) &&& 0x3F
        if opc == 0x08 then some (.lslv sf rd rn rm)
        else if opc == 0x09 then some (.lsrv sf rd rn rm)
        else if opc == 0x0A then some (.asrv sf rd rn rm)
        else none
      else if (w32 &&& 0x7FE00C00) == 0x1A800400 then
        some (.csinc sf rd rn rm ((w32 >>> 12) &&& 0xF).toNat)
      else if (w32 &&& 0x3F000000) == 0x39000000 then
        let sizeOpc := w32 &&& 0xFFC00000
        let imm12 := ((w32 >>> 10) &&& 0xFFF).toUInt16
        if sizeOpc == 0xF9000000 then some (.strXImm rd rn imm12)
        else if sizeOpc == 0xF9400000 then some (.ldrXImm rd rn imm12)
        else if imm12 != 0 then none
        else if sizeOpc == 0x39000000 then some (.strb rd rn)
        else if sizeOpc == 0x39400000 then some (.ldrb rd rn)
        else if sizeOpc == 0x39800000 then some (.ldrsbX rd rn)
        else if sizeOpc == 0x39C00000 then some (.ldrsbW rd rn)
        else if sizeOpc == 0x79000000 then some (.strh rd rn)
        else if sizeOpc == 0x79400000 then some (.ldrh rd rn)
        else if sizeOpc == 0x79800000 then some (.ldrshX rd rn)
        else if sizeOpc == 0x79C00000 then some (.ldrshW rd rn)
        else if sizeOpc == 0xB9000000 then some (.strW rd rn)
        else if sizeOpc == 0xB9400000 then some (.ldrW rd rn)
        else if sizeOpc == 0xB9800000 then some (.ldrswX rd rn)
        else none
      else none := by
  have hsf : (w &&& 2147483648#u32 != 0#u32) = ((u32ToUInt32 w &&& 2147483648) != 0) := by
    apply Bool.eq_iff_iff.mpr; rw [u32_bne_const_iff _ 0 0#u32 rfl, u32ToUInt32_and]; rfl
  have hrd : (UScalar.cast .U8 (w &&& 31#u32)).val = (u32ToUInt32 w &&& 31).toNat := by
    rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat w 31#u32 31 rfl]
  have hrn : (UScalar.cast .U8 (i2 &&& 31#u32)).val = ((u32ToUInt32 w >>> 5) &&& 31).toNat := by
    rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i2 31#u32 31 rfl, hi2v]; rfl
  have hrm : (UScalar.cast .U8 (i4 &&& 31#u32)).val = ((u32ToUInt32 w >>> 16) &&& 31).toNat := by
    rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i4 31#u32 31 rfl, hi4v]; rfl
  dsimp only
  have hAe := u32_and_eq_const_iff w 4292934656#u32 2334146560#u32 4292934656 2334146560
  by_cases h1 : (w &&& 4292934656#u32) = 2334146560#u32
  · rw [ite_eq_left h1] at ht; rw [ite_eq_left (hAe.mp h1)]
    simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn, hrm]
  · rw [ite_eq_right h1] at ht; rw [ite_eq_right (mt hAe.mpr h1)]
    have hSh := u32_and_eq_const_iff w 2145386496#u32 448790528#u32 2145386496 448790528
    by_cases h2 : (w &&& 2145386496#u32) = 448790528#u32
    · rw [ite_eq_left h2] at ht; rw [ite_eq_left (hSh.mp h2)]
      simp only [lift, bind_ok] at ht
      rcases ok_bind_elim ht with ⟨i10, hi10, ht⟩
      have hi10v := (u32_shr_i32_eq hi10).2.2
      have h8i : ((i10 &&& 63#u32) = 8#u32) ↔ (((u32ToUInt32 w >>> 10) &&& 63) == 8) = true := by
        have := u32_and_eq_const_iff i10 63#u32 8#u32 63 8; rwa [hi10v] at this
      have h9i : ((i10 &&& 63#u32) = 9#u32) ↔ (((u32ToUInt32 w >>> 10) &&& 63) == 9) = true := by
        have := u32_and_eq_const_iff i10 63#u32 9#u32 63 9; rwa [hi10v] at this
      have h10i : ((i10 &&& 63#u32) = 10#u32) ↔ (((u32ToUInt32 w >>> 10) &&& 63) == 10) = true := by
        have := u32_and_eq_const_iff i10 63#u32 10#u32 63 10; rwa [hi10v] at this
      by_cases h8 : (i10 &&& 63#u32) = 8#u32
      · rw [ite_eq_left h8] at ht; rw [ite_eq_left (h8i.mp h8)]
        simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
      · rw [ite_eq_right h8] at ht; rw [ite_eq_right (mt h8i.mpr h8)]
        by_cases h9 : (i10 &&& 63#u32) = 9#u32
        · rw [ite_eq_left h9] at ht; rw [ite_eq_left (h9i.mp h9)]
          simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
        · rw [ite_eq_right h9] at ht; rw [ite_eq_right (mt h9i.mpr h9)]
          by_cases h10 : (i10 &&& 63#u32) = 10#u32
          · rw [ite_eq_left h10] at ht; rw [ite_eq_left (h10i.mp h10)]
            simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
          · rw [ite_eq_right h10] at ht; rw [ite_eq_right (mt h10i.mpr h10)]
            simp only [ok.injEq] at ht; subst ht; rfl
    · rw [ite_eq_right h2] at ht; rw [ite_eq_right (mt hSh.mpr h2)]
      have hCs := u32_and_eq_const_iff w 2145389568#u32 444597248#u32 2145389568 444597248
      by_cases h3 : (w &&& 2145389568#u32) = 444597248#u32
      · rw [ite_eq_left h3] at ht; rw [ite_eq_left (hCs.mp h3)]
        simp only [lift, bind_ok] at ht
        rcases ok_bind_elim ht with ⟨i11, hi11, ht⟩
        simp only [ok.injEq] at ht; subst ht
        have hcond : (UScalar.cast .U8 (i11 &&& 15#u32)).val = ((u32ToUInt32 w >>> 12) &&& 15).toNat := by
          rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i11 15#u32 15 rfl, (u32_shr_i32_eq hi11).2.2]; rfl
        simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm, hcond]
      · rw [ite_eq_right h3] at ht; rw [ite_eq_right (mt hCs.mpr h3)]
        have hLs := u32_and_eq_const_iff w 1056964608#u32 956301312#u32 1056964608 956301312
        by_cases h4 : (w &&& 1056964608#u32) = 956301312#u32
        · rw [ite_eq_left h4] at ht; rw [ite_eq_left (hLs.mp h4)]
          simp only [lift, bind_ok] at ht
          rcases ok_bind_elim ht with ⟨i12, hi12, ht⟩
          have himm : u16ToUInt16 (UScalar.cast .U16 (i12 &&& 4095#u32)) =
              ((u32ToUInt32 w >>> 10) &&& 4095).toUInt16 := by
            rw [u32_cast_u16_eq, u32ToUInt32_and, (u32_shr_i32_eq hi12).2.2]; rfl
          have himmNz : ((UScalar.cast .U16 (i12 &&& 4095#u32) != 0#u16) = true) ↔
              ((((u32ToUInt32 w >>> 10) &&& 4095).toUInt16 != 0) = true) := by
            rw [u16_bne_zero_iff, himm]
          have hS1 := u32_and_eq_const_iff w 4290772992#u32 4177526784#u32 4290772992 4177526784
          have hS2 := u32_and_eq_const_iff w 4290772992#u32 4181721088#u32 4290772992 4181721088
          have hS3 := u32_and_eq_const_iff w 4290772992#u32 956301312#u32 4290772992 956301312
          have hS4 := u32_and_eq_const_iff w 4290772992#u32 960495616#u32 4290772992 960495616
          have hS5 := u32_and_eq_const_iff w 4290772992#u32 964689920#u32 4290772992 964689920
          have hS6 := u32_and_eq_const_iff w 4290772992#u32 968884224#u32 4290772992 968884224
          have hS7 := u32_and_eq_const_iff w 4290772992#u32 2030043136#u32 4290772992 2030043136
          have hS8 := u32_and_eq_const_iff w 4290772992#u32 2034237440#u32 4290772992 2034237440
          have hS9 := u32_and_eq_const_iff w 4290772992#u32 2038431744#u32 4290772992 2038431744
          have hS10 := u32_and_eq_const_iff w 4290772992#u32 2042626048#u32 4290772992 2042626048
          have hS11 := u32_and_eq_const_iff w 4290772992#u32 3103784960#u32 4290772992 3103784960
          have hS12 := u32_and_eq_const_iff w 4290772992#u32 3107979264#u32 4290772992 3107979264
          have hS13 := u32_and_eq_const_iff w 4290772992#u32 3112173568#u32 4290772992 3112173568
          by_cases c1 : (w &&& 4290772992#u32) = 4177526784#u32
          · rw [ite_eq_left c1] at ht; rw [ite_eq_left (hS1.mp c1)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn, himm]
          · rw [ite_eq_right c1] at ht; rw [ite_eq_right (mt hS1.mpr c1)]
            by_cases c2 : (w &&& 4290772992#u32) = 4181721088#u32
            · rw [ite_eq_left c2] at ht; rw [ite_eq_left (hS2.mp c2)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn, himm]
            · rw [ite_eq_right c2] at ht; rw [ite_eq_right (mt hS2.mpr c2)]
              by_cases cnz : (UScalar.cast .U16 (i12 &&& 4095#u32) != 0#u16) = true
              · rw [ite_eq_left cnz] at ht; rw [ite_eq_left (himmNz.mp cnz)]; simp only [ok.injEq] at ht; subst ht; rfl
              · rw [ite_eq_right cnz] at ht; rw [ite_eq_right (mt himmNz.mpr cnz)]
                by_cases c3 : (w &&& 4290772992#u32) = 956301312#u32
                · rw [ite_eq_left c3] at ht; rw [ite_eq_left (hS3.mp c3)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                · rw [ite_eq_right c3] at ht; rw [ite_eq_right (mt hS3.mpr c3)]
                  by_cases c4 : (w &&& 4290772992#u32) = 960495616#u32
                  · rw [ite_eq_left c4] at ht; rw [ite_eq_left (hS4.mp c4)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                  · rw [ite_eq_right c4] at ht; rw [ite_eq_right (mt hS4.mpr c4)]
                    by_cases c5 : (w &&& 4290772992#u32) = 964689920#u32
                    · rw [ite_eq_left c5] at ht; rw [ite_eq_left (hS5.mp c5)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                    · rw [ite_eq_right c5] at ht; rw [ite_eq_right (mt hS5.mpr c5)]
                      by_cases c6 : (w &&& 4290772992#u32) = 968884224#u32
                      · rw [ite_eq_left c6] at ht; rw [ite_eq_left (hS6.mp c6)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                      · rw [ite_eq_right c6] at ht; rw [ite_eq_right (mt hS6.mpr c6)]
                        by_cases c7 : (w &&& 4290772992#u32) = 2030043136#u32
                        · rw [ite_eq_left c7] at ht; rw [ite_eq_left (hS7.mp c7)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                        · rw [ite_eq_right c7] at ht; rw [ite_eq_right (mt hS7.mpr c7)]
                          by_cases c8 : (w &&& 4290772992#u32) = 2034237440#u32
                          · rw [ite_eq_left c8] at ht; rw [ite_eq_left (hS8.mp c8)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                          · rw [ite_eq_right c8] at ht; rw [ite_eq_right (mt hS8.mpr c8)]
                            by_cases c9 : (w &&& 4290772992#u32) = 2038431744#u32
                            · rw [ite_eq_left c9] at ht; rw [ite_eq_left (hS9.mp c9)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                            · rw [ite_eq_right c9] at ht; rw [ite_eq_right (mt hS9.mpr c9)]
                              by_cases c10 : (w &&& 4290772992#u32) = 2042626048#u32
                              · rw [ite_eq_left c10] at ht; rw [ite_eq_left (hS10.mp c10)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                              · rw [ite_eq_right c10] at ht; rw [ite_eq_right (mt hS10.mpr c10)]
                                by_cases c11 : (w &&& 4290772992#u32) = 3103784960#u32
                                · rw [ite_eq_left c11] at ht; rw [ite_eq_left (hS11.mp c11)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                                · rw [ite_eq_right c11] at ht; rw [ite_eq_right (mt hS11.mpr c11)]
                                  by_cases c12 : (w &&& 4290772992#u32) = 3107979264#u32
                                  · rw [ite_eq_left c12] at ht; rw [ite_eq_left (hS12.mp c12)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                                  · rw [ite_eq_right c12] at ht; rw [ite_eq_right (mt hS12.mpr c12)]
                                    by_cases c13 : (w &&& 4290772992#u32) = 3112173568#u32
                                    · rw [ite_eq_left c13] at ht; rw [ite_eq_left (hS13.mp c13)]; simp only [ok.injEq] at ht; subst ht; simp only [Option.map_some, liftA64Instr, hrd, hrn]
                                    · rw [ite_eq_right c13] at ht; rw [ite_eq_right (mt hS13.mpr c13)]; simp only [ok.injEq] at ht; subst ht; rfl
        · rw [ite_eq_right h4] at ht; rw [ite_eq_right (mt hLs.mpr h4)]; simp only [ok.injEq] at ht; subst ht; rfl

theorem decode_a64_word_spec (w : Std.U32) {o : Option RA64Instr}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_word w = ok o) :
    o.map liftA64Instr = decodeA64Word (u32ToUInt32 w) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_word at h
  unfold decodeA64Word
  simp only [lift, bind_ok] at h
  have hRetI := u32_eq_const_iff w 0xD65F03C0 3596551104#u32 rfl
  by_cases hRet : w = 3596551104#u32
  · rw [ite_eq_left hRet] at h; rw [ite_eq_left (hRetI.mp hRet)]
    simp only [ok.injEq] at h; subst h; rfl
  · rw [ite_eq_right hRet] at h; rw [ite_eq_right (mt hRetI.mpr hRet)]
    rcases ok_bind_elim h with ⟨i2, hi2, h⟩
    rcases ok_bind_elim h with ⟨i4, hi4, h⟩
    have hi2v := (u32_shr_i32_eq hi2).2.2
    have hi4v := (u32_shr_i32_eq hi4).2.2
    have hsf : (w &&& 2147483648#u32 != 0#u32) = ((u32ToUInt32 w &&& 2147483648) != 0) := by
      apply Bool.eq_iff_iff.mpr; rw [u32_bne_const_iff _ 0 0#u32 rfl, u32ToUInt32_and]; rfl
    have hrd : (UScalar.cast .U8 (w &&& 31#u32)).val = (u32ToUInt32 w &&& 31).toNat := by
      rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat w 31#u32 31 rfl]
    have hrn : (UScalar.cast .U8 (i2 &&& 31#u32)).val = ((u32ToUInt32 w >>> 5) &&& 31).toNat := by
      rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i2 31#u32 31 rfl, hi2v]; rfl
    have hrm : (UScalar.cast .U8 (i4 &&& 31#u32)).val = ((u32ToUInt32 w >>> 16) &&& 31).toNat := by
      rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i4 31#u32 31 rfl, hi4v]; rfl
    have hB' := u32_and_eq_const_iff w 4227858432#u32 335544320#u32 4227858432 335544320
    have hBl' := u32_and_eq_const_iff w 4227858432#u32 2483027968#u32 4227858432 2483027968
    have hCbz' := u32_and_eq_const_iff w 2130706432#u32 872415232#u32 2130706432 872415232
    have hCbnz' := u32_and_eq_const_iff w 2130706432#u32 889192448#u32 2130706432 889192448
    have hMz' := u32_and_eq_const_iff w 2139095040#u32 1384120320#u32 2139095040 1384120320
    have hMk' := u32_and_eq_const_iff w 2139095040#u32 1920991232#u32 2139095040 1920991232
    have hSbfm' := u32_and_eq_const_iff w 2139095040#u32 318767104#u32 2139095040 318767104
    have hAddI' := u32_and_eq_const_iff w 2143289344#u32 285212672#u32 2143289344 285212672
    have hSubI' := u32_and_eq_const_iff w 2143289344#u32 1358954496#u32 2143289344 1358954496
    have hSrZ' := u32_and_eq_const_iff w 14744576#u32 0#u32 14744576 0
    have hO' := u32_and_eq_const_iff w 2130706432#u32 704643072#u32 2130706432 704643072
    have hA' := u32_and_eq_const_iff w 2130706432#u32 167772160#u32 2130706432 167772160
    have hE' := u32_and_eq_const_iff w 2130706432#u32 1241513984#u32 2130706432 1241513984
    have hAd' := u32_and_eq_const_iff w 2130706432#u32 184549376#u32 2130706432 184549376
    have hSu' := u32_and_eq_const_iff w 2130706432#u32 1258291200#u32 2130706432 1258291200
    have hSs' := u32_and_eq_const_iff w 2130706432#u32 1795162112#u32 2130706432 1795162112
    by_cases hB : (w &&& 4227858432#u32) = 335544320#u32
    · rw [ite_eq_left hB] at h; rw [ite_eq_left (hB'.mp hB)]
      simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, u32ToUInt32_and]; rfl
    · rw [ite_eq_right hB] at h; rw [ite_eq_right (mt hB'.mpr hB)]
      by_cases hBl : (w &&& 4227858432#u32) = 2483027968#u32
      · rw [ite_eq_left hBl] at h; rw [ite_eq_left (hBl'.mp hBl)]
        simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, u32ToUInt32_and]; rfl
      · rw [ite_eq_right hBl] at h; rw [ite_eq_right (mt hBl'.mpr hBl)]
        by_cases hCbz : (w &&& 2130706432#u32) = 872415232#u32
        · rw [ite_eq_left hCbz] at h; rw [ite_eq_left (hCbz'.mp hCbz)]
          simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, u32ToUInt32_and, hi2v]; rfl
        · rw [ite_eq_right hCbz] at h; rw [ite_eq_right (mt hCbz'.mpr hCbz)]
          by_cases hCbnz : (w &&& 2130706432#u32) = 889192448#u32
          · rw [ite_eq_left hCbnz] at h; rw [ite_eq_left (hCbnz'.mp hCbnz)]
            simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, u32ToUInt32_and, hi2v]; rfl
          · rw [ite_eq_right hCbnz] at h; rw [ite_eq_right (mt hCbnz'.mpr hCbnz)]
            have hMw : ∀ (isMovz : Bool),
                (if isMovz then (w &&& 2139095040#u32) = 1384120320#u32
                 else (w &&& 2139095040#u32) ≠ 1384120320#u32 ∧ (w &&& 2139095040#u32) = 1920991232#u32) →
                (do
                  let i6 ← w >>> 21#i32
                  let i7 ← lift (i6 &&& 3#u32)
                  let hw ← lift (UScalar.cast .U8 i7)
                  if w &&& 2147483648#u32 != 0#u32 then
                    let i8 ← lift (i2 &&& 65535#u32)
                    let imm16 ← lift (UScalar.cast .U16 i8)
                    if isMovz then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Movz (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) imm16 hw))
                    else ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Movk (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) imm16 hw))
                  else if hw ≥ 2#u8 then ok none
                  else
                    let i8 ← lift (i2 &&& 65535#u32)
                    let imm16 ← lift (UScalar.cast .U16 i8)
                    if isMovz then ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Movz (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) imm16 hw))
                    else ok (some (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Movk (w &&& 2147483648#u32 != 0#u32) (UScalar.cast .U8 (w &&& 31#u32)) imm16 hw))) = ok o →
                o.map liftA64Instr =
                  let hw := ((u32ToUInt32 w >>> 21) &&& 3).toNat
                  let sf := (u32ToUInt32 w &&& 2147483648) != 0
                  if !sf && hw ≥ 2 then none
                  else if isMovz then some (.movz sf (u32ToUInt32 w &&& 31).toNat ((u32ToUInt32 w >>> 5) &&& 65535).toUInt16 hw)
                  else some (.movk sf (u32ToUInt32 w &&& 31).toNat ((u32ToUInt32 w >>> 5) &&& 65535).toUInt16 hw) := by
              intro isMovz _ hm
              simp only [lift, bind_ok] at hm
              rcases ok_bind_elim hm with ⟨i6, hi6, hm⟩
              have hi6v := (u32_shr_i32_eq hi6).2.2
              have hhw : (UScalar.cast .U8 (i6 &&& 3#u32)).val = ((u32ToUInt32 w >>> 21) &&& 3).toNat := by
                rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i6 3#u32 3 rfl, hi6v]; rfl
              have hhwGe : (UScalar.cast .U8 (i6 &&& 3#u32) ≥ 2#u8) ↔ (((u32ToUInt32 w >>> 21) &&& 3).toNat ≥ 2) := by
                change 2 ≤ (UScalar.cast .U8 (i6 &&& 3#u32)).val ↔ _; rw [hhw]
              have himm : u16ToUInt16 (UScalar.cast .U16 (i2 &&& 65535#u32)) = ((u32ToUInt32 w >>> 5) &&& 65535).toUInt16 := by
                rw [u32_cast_u16_eq, u32ToUInt32_and, hi2v]; rfl
              dsimp only
              by_cases hsfT : (w &&& 2147483648#u32 != 0#u32) = true
              · rw [ite_eq_left hsfT] at hm
                have hsfEq : ((u32ToUInt32 w &&& 2147483648) != 0) = true := hsf.symm.trans hsfT
                rw [hsfEq]
                cases isMovz
                · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hm; subst hm
                  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    Option.map_some, liftA64Instr, hsfT, hrd, himm, hhw]
                · simp only [↓reduceIte, ok.injEq] at hm; subst hm
                  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    Option.map_some, liftA64Instr, hsfT, hrd, himm, hhw]
              · rw [ite_eq_right hsfT] at hm
                have hsfF : (w &&& 2147483648#u32 != 0#u32) = false := Bool.eq_false_iff.mpr hsfT
                have hsfEq : ((u32ToUInt32 w &&& 2147483648) != 0) = false := hsf.symm.trans hsfF
                rw [hsfEq]
                by_cases hge2 : UScalar.cast .U8 (i6 &&& 3#u32) ≥ 2#u8
                · rw [ite_eq_left hge2] at hm
                  simp only [ok.injEq] at hm; subst hm
                  have hge2' : ((u32ToUInt32 w >>> 21) &&& 3).toNat ≥ 2 := hhwGe.mp hge2
                  simp only [Option.map_none, Bool.not_false, Bool.true_and, decide_eq_true_eq, hge2', ↓reduceIte]
                · rw [ite_eq_right hge2] at hm
                  have hlt2 : ¬(((u32ToUInt32 w >>> 21) &&& 3).toNat ≥ 2) := fun x => hge2 (hhwGe.mpr x)
                  cases isMovz
                  · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hm; subst hm
                    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hlt2, ↓reduceIte,
                      Bool.false_eq_true, Option.map_some, liftA64Instr, hsfF, hrd, himm, hhw]
                  · simp only [↓reduceIte, ok.injEq] at hm; subst hm
                    simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, hlt2, ↓reduceIte,
                      Option.map_some, liftA64Instr, hsfF, hrd, himm, hhw]
            by_cases hMz : (w &&& 2139095040#u32) = 1384120320#u32
            · rw [ite_eq_left hMz] at h
              have hMzT := hMz'.mp hMz
              rw [ite_eq_left (by simp [hMzT])]
              have hr := hMw true hMz (by simp only [hMz, ↓reduceIte, lift, bind_ok] at h ⊢; exact h)
              dsimp only at hr ⊢; rw [hr]
              simp only [hMzT, ↓reduceIte]
            · rw [ite_eq_right hMz] at h
              have hMzF : ((u32ToUInt32 w &&& 2139095040) == 1384120320) = false :=
                Bool.eq_false_iff.mpr (mt hMz'.mpr hMz)
              by_cases hMk : (w &&& 2139095040#u32) = 1920991232#u32
              · rw [ite_eq_left hMk] at h
                have hMkT := hMk'.mp hMk
                rw [ite_eq_left (by simp [hMkT])]
                have hr := hMw false ⟨hMz, hMk⟩ (by simp only [hMz, ↓reduceIte, Bool.false_eq_true, lift, bind_ok] at h ⊢; exact h)
                dsimp only at hr ⊢; rw [hr]
                split
                · rfl
                · simp only [hMzF, Bool.false_eq_true, ↓reduceIte]
              · rw [ite_eq_right hMk] at h
                have hMkF : ((u32ToUInt32 w &&& 2139095040) == 1920991232) = false :=
                  Bool.eq_false_iff.mpr (mt hMk'.mpr hMk)
                rw [ite_eq_right (by simp [hMzF, hMkF])]
                by_cases hSbfm : (w &&& 2139095040#u32) = 318767104#u32
                · rw [ite_eq_left hSbfm] at h; rw [ite_eq_left (hSbfm'.mp hSbfm)]
                  rcases ok_bind_elim h with ⟨i8, hi8, h⟩
                  rcases ok_bind_elim h with ⟨i10, hi10, h⟩
                  rcases ok_bind_elim h with ⟨i12, hi12, h⟩
                  have himmr : (UScalar.cast .U8 (i4 &&& 63#u32)).val = ((u32ToUInt32 w >>> 16) &&& 63).toNat := by
                    rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i4 63#u32 63 rfl, hi4v]; rfl
                  have himms : (UScalar.cast .U8 (i8 &&& 63#u32)).val = ((u32ToUInt32 w >>> 10) &&& 63).toNat := by
                    rw [u32_cast_u8_val (u32_and_small_lt (by decide)), u32_and_const_toNat i8 63#u32 63 rfl, (u32_shr_i32_eq hi8).2.2]; rfl
                  have hnEq : ((i10 &&& 1#u32) = (i12 &&& 1#u32)) ↔
                      ((((u32ToUInt32 w >>> 31) &&& (1 : UInt32)) == ((u32ToUInt32 w >>> 22) &&& (1 : UInt32))) = true) := by
                    have h31 : (31#i32).val.toNat = 31 := rfl
                    have h22 : (22#i32).val.toNat = 22 := rfl
                    have hs10 : u32ToUInt32 i10 = u32ToUInt32 w >>> 31 := by
                      have := (u32_shr_i32_eq hi10).2.2; rwa [h31] at this
                    have hs12 : u32ToUInt32 i12 = u32ToUInt32 w >>> 22 := by
                      have := (u32_shr_i32_eq hi12).2.2; rwa [h22] at this
                    have h1u : (1 : UInt32) = u32ToUInt32 1#u32 := rfl
                    rw [beq_iff_eq, ← hs10, ← hs12, h1u, ← u32ToUInt32_and, ← u32ToUInt32_and, u32ToUInt32_inj]
                  have hsh16 : ((u32ToUInt32 w >>> 16) &&& 63).toNat = (u32ToUInt32 w).toNat >>> 16 &&& 63 := by
                    simp [UInt32.toNat_and, UInt32.toNat_shiftRight]
                  have hsh10 : ((u32ToUInt32 w >>> 10) &&& 63).toNat = (u32ToUInt32 w).toNat >>> 10 &&& 63 := by
                    simp [UInt32.toNat_and, UInt32.toNat_shiftRight]
                  by_cases hN : (i10 &&& 1#u32) = (i12 &&& 1#u32)
                  · rw [ite_eq_left hN] at h
                    rw [sbfm_valid_spec, bind_ok] at h
                    have hNT := hnEq.mp hN
                    cases hV : sbfmValid ((u32ToUInt32 w &&& 2147483648) != 0)
                        ((u32ToUInt32 w >>> 16) &&& 63).toNat
                        ((u32ToUInt32 w >>> 10) &&& 63).toNat with
                    | false =>
                        rw [hsf, himmr, himms, hV] at h
                        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
                        simp only [Option.map_none]
                        have hNT' : ((u32ToUInt32 w >>> 31) &&& (1 : UInt32)) = ((u32ToUInt32 w >>> 22) &&& (1 : UInt32)) := beq_iff_eq.mp hNT
                        rw [hsh16, hsh10] at hV
                        rw [hNT']; simp only [beq_self_eq_true, Bool.true_and]; rw [← hsh16, ← hsh10] at hV; simp only [hV, Bool.false_eq_true, ↓reduceIte]
                    | true =>
                        rw [hsf, himmr, himms, hV] at h
                        simp only [↓reduceIte, ok.injEq] at h; subst h
                        rw [hsh16, hsh10] at hV
                        have hcond : (((u32ToUInt32 w >>> 31) &&& (1 : UInt32)) = ((u32ToUInt32 w >>> 22) &&& (1 : UInt32)) ∧
                            sbfmValid (u32ToUInt32 w &&& 2147483648 != 0)
                              ((u32ToUInt32 w).toNat >>> 16 &&& 63)
                              ((u32ToUInt32 w).toNat >>> 10 &&& 63) = true) :=
                          ⟨beq_iff_eq.mp hNT, hV⟩
                        rw [hcond.1]; simp only [beq_self_eq_true, Bool.true_and, hsh16, hsh10, hcond.2, ↓reduceIte, Option.map_some, liftA64Instr, hrd, hrn, himmr, himms]
                  · rw [ite_eq_right hN] at h
                    have hNF : (((u32ToUInt32 w >>> 31) &&& (1 : UInt32)) == ((u32ToUInt32 w >>> 22) &&& (1 : UInt32))) = false :=
                      Bool.eq_false_iff.mpr (mt hnEq.mpr hN)
                    simp only [ok.injEq] at h; subst h
                    have hne : ((u32ToUInt32 w >>> 31) &&& (1 : UInt32)) ≠ ((u32ToUInt32 w >>> 22) &&& (1 : UInt32)) :=
                      fun e => hN (hnEq.mpr (beq_iff_eq.mpr e))
                    simp [hne]
                · rw [ite_eq_right hSbfm] at h; rw [ite_eq_right (mt hSbfm'.mpr hSbfm)]
                  by_cases hAddI : (w &&& 2143289344#u32) = 285212672#u32
                  · rw [ite_eq_left hAddI] at h; rw [ite_eq_left (hAddI'.mp hAddI)]
                    rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                    simp only [ok.injEq] at h; subst h
                    simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, u32_cast_u16_eq, u32ToUInt32_and, (u32_shr_i32_eq hi7).2.2]; rfl
                  · rw [ite_eq_right hAddI] at h; rw [ite_eq_right (mt hAddI'.mpr hAddI)]
                    by_cases hSubI : (w &&& 2143289344#u32) = 1358954496#u32
                    · rw [ite_eq_left hSubI] at h; rw [ite_eq_left (hSubI'.mp hSubI)]
                      rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                      simp only [ok.injEq] at h; subst h
                      simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, u32_cast_u16_eq, u32ToUInt32_and, (u32_shr_i32_eq hi7).2.2]; rfl
                    · rw [ite_eq_right hSubI] at h; rw [ite_eq_right (mt hSubI'.mpr hSubI)]
                      by_cases hSr : (w &&& 14744576#u32) = 0#u32
                      · rw [ite_eq_left hSr] at h
                        have hSrT := hSrZ'.mp hSr
                        by_cases hO : (w &&& 2130706432#u32) = 704643072#u32
                        · rw [ite_eq_left hO] at h; have t := hO'.mp hO; rw [ite_eq_left (by simp [hSrT, t]), ite_eq_left t]; simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
                        · rw [ite_eq_right hO] at h; have fO := Bool.eq_false_iff.mpr (mt hO'.mpr hO)
                          by_cases hA : (w &&& 2130706432#u32) = 167772160#u32
                          · rw [ite_eq_left hA] at h; have t := hA'.mp hA; rw [ite_eq_left (by simp [hSrT, t]), ite_eq_right (by simp [fO]), ite_eq_left t]; simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
                          · rw [ite_eq_right hA] at h; have fA := Bool.eq_false_iff.mpr (mt hA'.mpr hA)
                            by_cases hE : (w &&& 2130706432#u32) = 1241513984#u32
                            · rw [ite_eq_left hE] at h; have t := hE'.mp hE; rw [ite_eq_left (by simp [hSrT, t]), ite_eq_right (by simp [fO]), ite_eq_right (by simp [fA]), ite_eq_left t]; simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
                            · rw [ite_eq_right hE] at h; have fE := Bool.eq_false_iff.mpr (mt hE'.mpr hE)
                              by_cases hAd : (w &&& 2130706432#u32) = 184549376#u32
                              · rw [ite_eq_left hAd] at h; have t := hAd'.mp hAd; rw [ite_eq_left (by simp [hSrT, t]), ite_eq_right (by simp [fO]), ite_eq_right (by simp [fA]), ite_eq_right (by simp [fE]), ite_eq_left t]; simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
                              · rw [ite_eq_right hAd] at h; have fAd := Bool.eq_false_iff.mpr (mt hAd'.mpr hAd)
                                by_cases hSu : (w &&& 2130706432#u32) = 1258291200#u32
                                · rw [ite_eq_left hSu] at h; have t := hSu'.mp hSu; rw [ite_eq_left (by simp [hSrT, t]), ite_eq_right (by simp [fO]), ite_eq_right (by simp [fA]), ite_eq_right (by simp [fE]), ite_eq_right (by simp [fAd]), ite_eq_left t]; simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
                                · rw [ite_eq_right hSu] at h; have fSu := Bool.eq_false_iff.mpr (mt hSu'.mpr hSu)
                                  by_cases hSs : (w &&& 2130706432#u32) = 1795162112#u32
                                  · rw [ite_eq_left hSs] at h; have t := hSs'.mp hSs; rw [ite_eq_left (by simp [hSrT, t]), ite_eq_right (by simp [fO]), ite_eq_right (by simp [fA]), ite_eq_right (by simp [fE]), ite_eq_right (by simp [fAd]), ite_eq_right (by simp [fSu])]; simp only [ok.injEq] at h; subst h; simp only [Option.map_some, liftA64Instr, hsf, hrd, hrn, hrm]
                                  · rw [ite_eq_right hSs] at h; have fSs := Bool.eq_false_iff.mpr (mt hSs'.mpr hSs)
                                    rw [ite_eq_right (by simp [fO, fA, fE, fAd, fSu, fSs])]
                                    exact decode_a64_word_tail_spec w i2 i4 o hi2v hi4v (by simpa only [lift, bind_ok] using h)
                      · rw [ite_eq_right hSr] at h
                        have fSr := Bool.eq_false_iff.mpr (mt hSrZ'.mpr hSr)
                        rw [ite_eq_right (by simp [fSr])]
                        exact decode_a64_word_tail_spec w i2 i4 o hi2v hi4v (by simpa only [lift, bind_ok] using h)

theorem decode_a64_bytes_spec (bytes : Slice Std.U8) {o : Option (alloc.vec.Vec RA64Instr)}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_bytes bytes = ok o) :
    o.map (fun v => v.val.map liftA64Instr) = decodeA64Bytes (bytesToList bytes.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.decode_a64_bytes at h
  unfold decodeA64Bytes
  rw [slice_is_empty_spec, bind_ok] at h
  have hEmpty : (bytesToList bytes.val).isEmpty = bytes.val.isEmpty := by
    cases bytes.val <;> rfl
  rw [hEmpty]
  cases hb : bytes.val.isEmpty with
  | true =>
      simp only [hb, ↓reduceIte, ok.injEq] at h; subst h; rfl
  | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨rem, hrem, h⟩
      have hremv : rem.val = bytes.val.length % 4 := by
        have := (uscalar_rem_ok hrem).2; rw [slice_len_val] at this; exact this
      have h0u : (0#usize).val = 0 := rfl
      by_cases hne0 : rem != 0#usize
      · simp only [hne0, ↓reduceIte, ok.injEq] at h; subst h
        have hmodNe : (bytesToList bytes.val).length % 4 ≠ 0 := by
          have := uscalar_bne_true hne0
          simp only [bytesToList, List.length_map]
          omega
        symm
        cases hd : decodeA64BytesAux (bytesToList bytes.val) with
        | none => rfl
        | some prog =>
            have hl := decodeA64BytesAux_len (bytesToList bytes.val) prog hd
            omega
      · simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
        have hmod0 : bytes.val.length % 4 = 0 := by
          have := uscalar_bne_false hne0; omega
        rcases ok_bind_elim h with ⟨⟨out, ok1⟩, hloop, h⟩
        have hStep := decode_a64_bytes_loop_spec bytes bytes.val.length
          (alloc.vec.Vec.new RA64Instr) 0#usize true out ok1
          (by change bytes.val.length - 0 = _; omega) (by change 0 % 4 = 0; rfl) (fun ins oi ho => decode_a64_word_spec ins ho) hloop
        have hnil : (alloc.vec.Vec.new RA64Instr).val = [] := rfl
        rw [h0u, List.drop_zero, hnil] at hStep
        cases ok1 with
        | true =>
            have ho : o = some out := by
              change (if true = true then ok (some out) else ok none) = ok o at h
              rw [ite_eq_left rfl] at h; exact (ok_inj h).symm
            subst ho
            rcases hStep with ⟨tail, hTail, hEq⟩
            simp [hTail, hEq]
        | false =>
            have ho : o = none := by
              change (if false = true then ok (some out) else ok none) = ok o at h
              rw [ite_eq_right (by decide)] at h; exact (ok_inj h).symm
            subst ho
            exact hStep.symm

/-! ## 4. `aarch64_val` Symbolic 64-bit Algebra & IR Block Lowering Refinement -/

private theorem u64_ne_no_sym_of_lt {x : Std.U32} (h : x.val < 4294967295) :
    x ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM := by
  intro he; have := congrArg UScalar.val he; rw [no_sym_val] at this; omega

private theorem u32_cast_u64_toUInt64 (x : Std.U32) :
    u64ToUInt64 (UScalar.cast .U64 x) = (u32ToUInt32 x).toUInt64 :=
  u32_cast_u64_eq x

private theorem cmp_bool_spec (b : Bool) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_val.cmp_bool b = ok (if b then 1#u64 else 0#u64) := by
  cases b <;> rfl

private theorem u32_toUInt64_and_const (x m : Std.U32) (mc : UInt64)
    (hm : (u32ToUInt32 m).toUInt64 = mc) :
    (u32ToUInt32 (x &&& m)).toUInt64 = (u32ToUInt32 x).toUInt64 &&& mc := by
  rw [← hm, u32ToUInt32_and]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((x.bv &&& m.bv).setWidth 64).toNat = (x.bv.setWidth 64 &&& m.bv.setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  have hx := x.hBounds; have hmv := m.hBounds
  have h1 : (x.bv.toNat &&& m.bv.toNat) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hx
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem u32_toUInt64_or_const (x m : Std.U32) (mc : UInt64)
    (hm : (u32ToUInt32 m).toUInt64 = mc) :
    (u32ToUInt32 (x ||| m)).toUInt64 = (u32ToUInt32 x).toUInt64 ||| mc := by
  rw [← hm, u32ToUInt32_or]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((x.bv ||| m.bv).setWidth 64).toNat = (x.bv.setWidth 64 ||| m.bv.setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or]
  have hx : x.bv.toNat < 2 ^ 32 := x.hBounds
  have hmv : m.bv.toNat < 2 ^ 32 := m.hBounds
  have h1 : (x.bv.toNat ||| m.bv.toNat) < 2 ^ 32 := Nat.or_lt_two_pow hx hmv
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hmv (by decide))]

private theorem u64_and_mask_eq_self (x : Std.U32) :
    ((u32ToUInt32 x).toUInt64 &&& (0xFFFFFFFF : UInt64)) = (u32ToUInt32 x).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (x.bv.setWidth 64 &&& (4294967295 : BitVec 64)).toNat = (x.bv.setWidth 64).toNat
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have hx : x.bv.toNat < 2 ^ 32 := x.hBounds
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  change x.bv.toNat &&& (2 ^ 32 - 1) = x.bv.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem u64_toNat_eq_u32_val (x : Std.U32) : (u32ToUInt32 x).toUInt64.toNat = x.val := by
  change (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.hBounds (by decide))

private theorem u32_bne_zero_to_u64 (x : Std.U32) :
    (x != 0#u32) = ((u32ToUInt32 x).toUInt64 != 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
  constructor
  · intro h e; apply h; apply UScalar.eq_of_val_eq
    have := congrArg UInt64.toNat e; rwa [u64_toNat_eq_u32_val] at this
  · intro h e; apply h; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (u32ToUInt32 x).toUInt64.toNat = 0; rw [u64_toNat_eq_u32_val, e]; rfl

private theorem sext8_to_32_spec (a : Std.U32) {res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext8_to_32 a = ok res) :
    (u32ToUInt32 res).toUInt64 = sext8To32 (u32ToUInt32 a).toUInt64 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext8_to_32 at h
  unfold sext8To32
  simp only [lift, bind_ok] at h
  have hM := u32_toUInt64_and_const a 255#u32 0xFF rfl
  have hB := u32_toUInt64_and_const (a &&& 255#u32) 128#u32 0x80 rfl
  rw [hM] at hB
  have hC := u32_bne_zero_to_u64 ((a &&& 255#u32) &&& 128#u32)
  rw [hB] at hC
  dsimp only
  rw [← hC]
  split at h
  · rename_i ht; rw [ite_eq_left ht]; simp only [ok.injEq] at h; subst h
    rw [u32_toUInt64_or_const _ 4294967040#u32 0xFFFFFF00 rfl, hM]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((u32ToUInt32 a).toUInt64.toNat &&& 255 ||| 4294967040) =
      ((u32ToUInt32 a).toUInt64.toNat &&& 255 ||| 4294967040) &&& (2 ^ 32 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  · rename_i hf; rw [ite_eq_right hf]; simp only [ok.injEq] at h; subst h; exact hM

private theorem sext16_to_32_spec (a : Std.U32) {res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext16_to_32 a = ok res) :
    (u32ToUInt32 res).toUInt64 = sext16To32 (u32ToUInt32 a).toUInt64 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext16_to_32 at h
  unfold sext16To32
  simp only [lift, bind_ok] at h
  have hM := u32_toUInt64_and_const a 65535#u32 0xFFFF rfl
  have hB := u32_toUInt64_and_const (a &&& 65535#u32) 32768#u32 0x8000 rfl
  rw [hM] at hB
  have hC := u32_bne_zero_to_u64 ((a &&& 65535#u32) &&& 32768#u32)
  rw [hB] at hC
  dsimp only
  rw [← hC]
  split at h
  · rename_i ht; rw [ite_eq_left ht]; simp only [ok.injEq] at h; subst h
    rw [u32_toUInt64_or_const _ 4294901760#u32 0xFFFF0000 rfl, hM]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((u32ToUInt32 a).toUInt64.toNat &&& 65535 ||| 4294901760) =
      ((u32ToUInt32 a).toUInt64.toNat &&& 65535 ||| 4294901760) &&& (2 ^ 32 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  · rename_i hf; rw [ite_eq_right hf]; simp only [ok.injEq] at h; subst h; exact hM

private theorem u64_bne_zero_eq (x : Std.U64) : (x != 0#u64) = (u64ToUInt64 x != 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
  constructor
  · intro h e; apply h; exact u64ToUInt64_inj.mp e
  · intro h e; apply h; rw [e]; rfl

private theorem sext8_to_64_spec (a : Std.U64) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext8_to_64 a = ok res) :
    u64ToUInt64 res = sext8To64 (u64ToUInt64 a) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext8_to_64 at h
  unfold sext8To64
  simp only [lift, bind_ok] at h
  have hC := u64_bne_zero_eq ((a &&& 255#u64) &&& 128#u64)
  rw [u64ToUInt64_and, u64ToUInt64_and] at hC
  dsimp only
  change _ = if ((u64ToUInt64 a &&& u64ToUInt64 255#u64) &&& u64ToUInt64 128#u64 != 0) = true then _ else _
  rw [← hC]
  split at h
  · rename_i ht; rw [ite_eq_left ht]; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_or, u64ToUInt64_and]; rfl
  · rename_i hf; rw [ite_eq_right hf]; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_and]; rfl

private theorem sext16_to_64_spec (a : Std.U64) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext16_to_64 a = ok res) :
    u64ToUInt64 res = sext16To64 (u64ToUInt64 a) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext16_to_64 at h
  unfold sext16To64
  simp only [lift, bind_ok] at h
  have hC := u64_bne_zero_eq ((a &&& 65535#u64) &&& 32768#u64)
  rw [u64ToUInt64_and, u64ToUInt64_and] at hC
  dsimp only
  change _ = if ((u64ToUInt64 a &&& u64ToUInt64 65535#u64) &&& u64ToUInt64 32768#u64 != 0) = true then _ else _
  rw [← hC]
  split at h
  · rename_i ht; rw [ite_eq_left ht]; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_or, u64ToUInt64_and]; rfl
  · rename_i hf; rw [ite_eq_right hf]; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_and]; rfl

private theorem sext32_to_64_spec (a : Std.U64) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext32_to_64 (UScalar.cast .U32 a) = ok res) :
    u64ToUInt64 res = sext32To64 (u64ToUInt64 a) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext32_to_64 at h
  unfold sext32To64
  simp only [lift, bind_ok] at h
  have hM : u64ToUInt64 (UScalar.cast .U64 (UScalar.cast .U32 a)) = u64ToUInt64 a &&& 0xFFFFFFFF := by
    rw [u32_cast_u64_eq, u64_cast_u32_eq]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((a.bv.setWidth 32).setWidth 64).toNat = (a.bv &&& (2 ^ 32 - 1)).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact (Nat.and_two_pow_sub_one_eq_mod a.bv.toNat 32).symm
  have hB := u32_toUInt64_and_const (UScalar.cast .U32 a) 2147483648#u32 0x80000000 rfl
  have hM2 : (u32ToUInt32 (UScalar.cast .U32 a)).toUInt64 = u64ToUInt64 a &&& 0xFFFFFFFF := by
    rw [← u32_cast_u64_eq, hM]
  rw [hM2] at hB
  have hC := u32_bne_zero_to_u64 (UScalar.cast .U32 a &&& 2147483648#u32)
  rw [hB] at hC
  dsimp only
  rw [← hC]
  split at h
  · rename_i ht; rw [ite_eq_left ht]; simp only [ok.injEq] at h; subst h
    rw [u64ToUInt64_or, hM]; rfl
  · rename_i hf; rw [ite_eq_right hf]; simp only [ok.injEq] at h; subst h; exact hM

private theorem sra32_spec (a sh_raw : Std.U32) {res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sra32 a sh_raw = ok res) :
    (u32ToUInt32 res).toUInt64 = sra32 (u32ToUInt32 a).toUInt64 (u32ToUInt32 sh_raw).toUInt64 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sra32 at h
  unfold sra32
  simp only [lift, bind_ok] at h
  have ha : (u32ToUInt32 a).toUInt64.toUInt32 = u32ToUInt32 a := by
    apply UInt32.eq_of_toBitVec_eq; simp
  have hsh : (u32ToUInt32 sh_raw).toUInt64.toUInt32 &&& 31 = u32ToUInt32 (sh_raw &&& 31#u32) := by
    rw [u32ToUInt32_and]
    congr 1; apply UInt32.eq_of_toBitVec_eq; simp
  dsimp only
  rw [ha, hsh]
  by_cases h0 : (sh_raw &&& 31#u32) = 0#u32
  · rw [ite_eq_left h0] at h; simp only [ok.injEq] at h; subst h
    have h0' : (u32ToUInt32 (sh_raw &&& 31#u32) == 0) = true := by rw [h0]; rfl
    rw [ite_eq_left h0']
  · rw [ite_eq_right h0] at h
    have h0' : (u32ToUInt32 (sh_raw &&& 31#u32) == 0) = false :=
      Bool.eq_false_iff.mpr (fun e => h0 (u32ToUInt32_inj.mp (beq_iff_eq.mp e)))
    rw [ite_eq_right (by simp [h0'])]
    by_cases hneg : (a &&& 2147483648#u32 != 0#u32) = true
    · rw [ite_eq_left hneg] at h
      have hneg' : ((u32ToUInt32 a &&& 2147483648) != 0) = true :=
        bne_iff_ne.mpr (fun e => uscalar_bne_true hneg (by rw [u32_and_const_toNat a 2147483648#u32 2147483648 rfl, e]; rfl))
      rw [ite_eq_left hneg']
      rcases ok_bind_elim h with ⟨i1, hi1, h⟩
      rcases ok_bind_elim h with ⟨i3, hi3, h⟩
      rcases ok_bind_elim h with ⟨i4, hi4, h⟩
      simp only [ok.injEq] at h; subst h
      have h32m : u32ToUInt32 i3 = 32 - u32ToUInt32 (sh_raw &&& 31#u32) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have hs := uscalar_sub_ok hi3
        change i3.val = (32 - u32ToUInt32 (sh_raw &&& 31#u32)).toNat
        have hlt32 : (sh_raw &&& 31#u32).val < 32 := by
          rw [u32_and_const_toNat sh_raw 31#u32 31 rfl]
          change ((u32ToUInt32 sh_raw).toBitVec &&& (31 : BitVec 32)).toNat < 32
          rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        rw [hs.2]
        have h32 : (32#u32).val = 32 := rfl
        have hlt32' : (sh_raw &&& 31#u32).val < 32 := hlt32
        have hpos : (sh_raw &&& 31#u32).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        have hval : (32 - u32ToUInt32 (sh_raw &&& 31#u32)).toNat = (2 ^ 32 - (sh_raw &&& 31#u32).val + 32) % 2 ^ 32 := by
          change ((32 : BitVec UScalarTy.U32.numBits) - (sh_raw &&& 31#u32).bv).toNat = _
          rw [BitVec.toNat_sub]; rfl
        rw [hval]
        change (32#u32).val - (sh_raw &&& 31#u32).val = _
        rw [h32]; omega
      rw [u32ToUInt32_or, (u32_shr_u32_eq hi1).2, (u32_shl_u32_eq hi4).2, h32m, u32ToUInt32_complement]
      rfl
    · rw [ite_eq_right hneg] at h
      have hv : (a &&& 2147483648#u32).val = 0 := uscalar_bne_false hneg
      have hF : ((u32ToUInt32 a &&& 2147483648) != 0) = false := by
        have : (u32ToUInt32 a &&& 2147483648) = 0 :=
          UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            change (u32ToUInt32 a &&& 2147483648).toNat = 0
            rw [← u32_and_const_toNat a 2147483648#u32 2147483648 rfl, hv]))
        simp [this]
      rw [hF, ite_eq_right (by simp), (u32_shr_u32_eq h).2]

private theorem sra64_spec (a sh_raw : Std.U64) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sra64 a sh_raw = ok res) :
    u64ToUInt64 res = sra64 (u64ToUInt64 a) (u64ToUInt64 sh_raw) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sra64 at h
  unfold sra64
  simp only [lift, bind_ok] at h
  have hsh : u64ToUInt64 sh_raw &&& 63 = (u32ToUInt32 (UScalar.cast .U32 sh_raw &&& 63#u32)).toUInt64 := by
    rw [u32ToUInt32_and]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 : (u64ToUInt64 sh_raw &&& 63).toNat = sh_raw.bv.toNat &&& 63 := by
      change (sh_raw.bv &&& (63 : BitVec 64)).toNat = _
      rw [BitVec.toNat_and]; rfl
    have h2 : (((UScalar.cast .U32 sh_raw).bv &&& (63 : BitVec UScalarTy.U32.numBits)).setWidth 64).toNat =
        ((sh_raw.bv.toNat % 2 ^ 32) &&& 63) := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, UScalar.cast_bv_eq .U32]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 63 < 2 ^ 64))
    change (u64ToUInt64 sh_raw &&& 63).toNat = (((UScalar.cast .U32 sh_raw).bv &&& (63 : BitVec UScalarTy.U32.numBits)).setWidth 64).toNat
    rw [h1, h2]
    change sh_raw.bv.toNat &&& (2 ^ 6 - 1) = (sh_raw.bv.toNat % 2 ^ 32) &&& (2 ^ 6 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)]
  have hshr : ∀ (x sh32 : Std.U32) (r : Std.U64), a >>> sh32 = ok r →
      sh32.val < 64 ∧ u64ToUInt64 r = u64ToUInt64 a >>> (u32ToUInt32 sh32).toUInt64 := by
    intro _ sh32 r hr
    exact u64_shr_u32_eq hr
  dsimp only
  rw [hsh]
  by_cases h0 : (UScalar.cast .U32 sh_raw &&& 63#u32) = 0#u32
  · rw [ite_eq_left h0] at h; simp only [ok.injEq] at h; subst h
    have h0' : ((u32ToUInt32 (UScalar.cast .U32 sh_raw &&& 63#u32)).toUInt64 == 0) = true := by rw [h0]; rfl
    rw [ite_eq_left h0']
  · rw [ite_eq_right h0] at h
    have h0' : ((u32ToUInt32 (UScalar.cast .U32 sh_raw &&& 63#u32)).toUInt64 == 0) = false := by
      apply Bool.eq_false_iff.mpr; intro e; apply h0
      have hv : (UScalar.cast .U32 sh_raw &&& 63#u32).val = 0 := by
        have := congrArg UInt64.toNat (beq_iff_eq.mp e)
        rwa [u64_toNat_eq_u32_val] at this
      exact UScalar.eq_of_val_eq hv
    rw [ite_eq_right (by simp [h0'])]
    by_cases hneg : (a &&& 9223372036854775808#u64 != 0#u64) = true
    · rw [ite_eq_left hneg] at h
      have hneg' : ((u64ToUInt64 a &&& 9223372036854775808) != 0) = true :=
        bne_iff_ne.mpr (fun e => uscalar_bne_true hneg (by
          change (u64ToUInt64 a &&& 9223372036854775808).toNat = 0; rw [e]; rfl))
      rw [ite_eq_left hneg']
      rcases ok_bind_elim h with ⟨i2, hi2, h⟩
      rcases ok_bind_elim h with ⟨i4, hi4, h⟩
      rcases ok_bind_elim h with ⟨i5, hi5, h⟩
      simp only [ok.injEq] at h; subst h
      have h64m : (u32ToUInt32 i4).toUInt64 = 64 - (u32ToUInt32 (UScalar.cast .U32 sh_raw &&& 63#u32)).toUInt64 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have hs := uscalar_sub_ok hi4
        have hlt64 : (UScalar.cast .U32 sh_raw &&& 63#u32).val < 64 := by
          rw [u32_and_const_toNat _ 63#u32 63 rfl]
          change ((u32ToUInt32 _).toBitVec &&& (63 : BitVec 32)).toNat < 64
          rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have h64 : (64#u32).val = 64 := rfl
        have hsb : (UScalar.cast .U32 sh_raw &&& 63#u32).bv.toNat < 2 ^ 32 := (UScalar.cast .U32 sh_raw &&& 63#u32).hBounds
        have hlt64' : (UScalar.cast .U32 sh_raw &&& 63#u32).val < 64 := hlt64
        have hpos : (UScalar.cast .U32 sh_raw &&& 63#u32).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        change (u32ToUInt32 i4).toUInt64.toNat =
          (64 - (u32ToUInt32 (UScalar.cast .U32 sh_raw &&& 63#u32)).toUInt64).toNat
        rw [u64_toNat_eq_u32_val, hs.2]
        have hrhs : (64 - (u32ToUInt32 (UScalar.cast .U32 sh_raw &&& 63#u32)).toUInt64).toNat =
            (2 ^ 64 - (UScalar.cast .U32 sh_raw &&& 63#u32).val + 64) % 2 ^ 64 := by
          change ((64 : BitVec 64) - (UScalar.cast .U32 sh_raw &&& 63#u32).bv.setWidth 64).toNat = _
          rw [BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hsb (by decide))]; rfl
        rw [hrhs]
        change (64#u32).val - (UScalar.cast .U32 sh_raw &&& 63#u32).val = _
        rw [h64]; omega
      rw [u64ToUInt64_or, (u64_shr_u32_eq hi2).2, (u64_shl_u32_eq hi5).2, h64m, u64ToUInt64_complement]
      rfl
    · rw [ite_eq_right hneg] at h
      have hv : (a &&& 9223372036854775808#u64).val = 0 := uscalar_bne_false hneg
      have hF : ((u64ToUInt64 a &&& 9223372036854775808) != 0) = false := by
        have : (u64ToUInt64 a &&& 9223372036854775808) = 0 :=
          UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (a &&& 9223372036854775808#u64).val = 0; exact hv))
        simp [this]
      rw [hF, ite_eq_right (by simp), (u64_shr_u32_eq h).2]

private theorem eval_a64_alu_spec (op : RA64AluOp) (a b : Std.U64) {res : Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.eval_a64_alu op a b = ok res) :
    u64ToUInt64 res = evalA64Alu (liftA64AluOp op) (u64ToUInt64 a) (u64ToUInt64 b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.eval_a64_alu at h
  simp only [lift, bind_ok] at h
  have ha32 : u32ToUInt32 (UScalar.cast .U32 a) = (u64ToUInt64 a).toUInt32 := u64_cast_u32_eq a
  have hb32 : u32ToUInt32 (UScalar.cast .U32 b) = (u64ToUInt64 b).toUInt32 := u64_cast_u32_eq b
  have hsh32 : u32ToUInt32 (UScalar.cast .U32 b &&& 31#u32) = (u64ToUInt64 b).toUInt32 &&& 31 := by
    rw [u32ToUInt32_and, hb32]; rfl
  have hsh64 : (u32ToUInt32 (UScalar.cast .U32 b &&& 63#u32)).toUInt64 = u64ToUInt64 b &&& 63 := by
    rw [u32ToUInt32_and]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 : (u64ToUInt64 b &&& 63).toNat = b.bv.toNat &&& 63 := by
      change (b.bv &&& (63 : BitVec 64)).toNat = _
      rw [BitVec.toNat_and]; rfl
    have h2 : (((UScalar.cast .U32 b).bv &&& (63 : BitVec UScalarTy.U32.numBits)).setWidth 64).toNat =
        ((b.bv.toNat % 2 ^ 32) &&& 63) := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, UScalar.cast_bv_eq .U32]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 63 < 2 ^ 64))
    change (((UScalar.cast .U32 b).bv &&& (63 : BitVec UScalarTy.U32.numBits)).setWidth 64).toNat = (u64ToUInt64 b &&& 63).toNat
    rw [h1, h2]
    change (b.bv.toNat % 2 ^ 32) &&& (2 ^ 6 - 1) = b.bv.toNat &&& (2 ^ 6 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)]
  have hxor64 : ∀ (x : Std.U64), u64ToUInt64 (x ^^^ 9223372036854775808#u64) = u64ToUInt64 x ^^^ 0x8000000000000000 :=
    fun x => by rw [u64ToUInt64_xor]; rfl
  have hx32 : ∀ (x : Std.U32), ((u32ToUInt32 x).toUInt64 &&& 0xFFFFFFFF) ^^^ 0x80000000 =
      (u32ToUInt32 (x ^^^ 2147483648#u32)).toUInt64 := by
    intro x; rw [u64_and_mask_eq_self, u32ToUInt32_xor]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (x.bv.setWidth 64 ^^^ (2147483648 : BitVec 64)).toNat = ((x.bv ^^^ (2147483648 : BitVec 32)).setWidth 64).toNat
    simp only [BitVec.toNat_xor, BitVec.toNat_setWidth]
    have hxb : x.bv.toNat < 2 ^ 32 := x.hBounds
    have hxy : (x.bv.toNat ^^^ 2147483648) < 2 ^ 32 := Nat.xor_lt_two_pow hxb (by decide)
    have h2147 : (2147483648 : BitVec 32).toNat = 2147483648 := rfl
    have h2147' : (2147483648 : BitVec 64).toNat = 2147483648 := rfl
    rw [h2147, h2147', Nat.mod_eq_of_lt (Nat.lt_trans hxb (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hxy (by decide))]
  have hx64 : ∀ (x : Std.U64), (u64ToUInt64 x &&& 0xFFFFFFFF) ^^^ 0x80000000 =
      (u32ToUInt32 (UScalar.cast .U32 x ^^^ 2147483648#u32)).toUInt64 := by
    intro x
    have hm : u64ToUInt64 x &&& 0xFFFFFFFF = (u32ToUInt32 (UScalar.cast .U32 x)).toUInt64 := by
      rw [u64_cast_u32_eq]; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (x.bv &&& (4294967295 : BitVec 64)).toNat = ((x.bv.setWidth 32).setWidth 64).toNat
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
      have hff : (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
      rw [hff, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide : 2 ^ 32 < 2 ^ 64))]
    rw [hm, ← u64_and_mask_eq_self (UScalar.cast .U32 x), hx32]
  cases op <;> dsimp only at h
  all_goals simp only [evalA64Alu, liftA64AluOp]
  · simp only [ok.injEq] at h; subst h; exact u64ToUInt64_wrapping_add a b
  · simp only [ok.injEq] at h; subst h; exact u64ToUInt64_wrapping_sub a b
  · simp only [ok.injEq] at h; subst h; exact u64ToUInt64_and a b
  · simp only [ok.injEq] at h; subst h; exact u64ToUInt64_or a b
  · simp only [ok.injEq] at h; subst h; exact u64ToUInt64_xor a b
  · rw [(u64_shl_u32_eq h).2, hsh64]
  · rw [(u64_shr_u32_eq h).2, hsh64]
  · exact sra64_spec a b h
  · simp only [ok.injEq] at h; subst h; rw [u32_cast_u64_eq, u32ToUInt32_wrapping_add, ha32, hb32]
  · simp only [ok.injEq] at h; subst h; rw [u32_cast_u64_eq, u32ToUInt32_wrapping_sub, ha32, hb32]
  · simp only [ok.injEq] at h; subst h; rw [u32_cast_u64_eq, u32ToUInt32_and, ha32, hb32]
  · simp only [ok.injEq] at h; subst h; rw [u32_cast_u64_eq, u32ToUInt32_or, ha32, hb32]
  · simp only [ok.injEq] at h; subst h; rw [u32_cast_u64_eq, u32ToUInt32_xor, ha32, hb32]
  · rcases ok_bind_elim h with ⟨i1, hi1, h⟩; simp only [ok.injEq] at h; subst h
    rw [u32_cast_u64_eq, (u32_shl_u32_eq hi1).2, ha32, hsh32]
  · rcases ok_bind_elim h with ⟨i1, hi1, h⟩; simp only [ok.injEq] at h; subst h
    rw [u32_cast_u64_eq, (u32_shr_u32_eq hi1).2, ha32, hsh32]
  · rcases ok_bind_elim h with ⟨i1, hi1, h⟩; simp only [ok.injEq] at h; subst h
    rw [u32_cast_u64_eq, sra32_spec _ _ hi1, ha32, hb32]
    unfold sra32
    have hta : (u64ToUInt64 a).toUInt32.toUInt64.toUInt32 = (u64ToUInt64 a).toUInt32 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((((u64ToUInt64 a).toBitVec.setWidth 32).setWidth 64).setWidth 32).toNat =
        ((u64ToUInt64 a).toBitVec.setWidth 32).toNat
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide : 2 ^ 32 < 2 ^ 64)), Nat.mod_mod]
    have htb : (u64ToUInt64 b).toUInt32.toUInt64.toUInt32 = (u64ToUInt64 b).toUInt32 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((((u64ToUInt64 b).toBitVec.setWidth 32).setWidth 64).setWidth 32).toNat =
        ((u64ToUInt64 b).toBitVec.setWidth 32).toNat
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide : 2 ^ 32 < 2 ^ 64)), Nat.mod_mod]
    rw [hta, htb]
  · simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_wrapping_add, u32_cast_u64_eq, hb32]
  · rcases ok_bind_elim h with ⟨i1, hi1, h⟩; simp only [ok.injEq] at h; subst h
    rw [u32_cast_u64_eq, sext8_to_32_spec _ hi1, ha32]
    have hmask : (u64ToUInt64 a).toUInt32.toUInt64 &&& 255 = u64ToUInt64 a &&& 255 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (((u64ToUInt64 a).toNat % 2 ^ 32) &&& (2 ^ 8 - 1)) = (u64ToUInt64 a).toNat &&& (2 ^ 8 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]
    unfold sext8To32; rw [hmask]
  · rcases ok_bind_elim h with ⟨i1, hi1, h⟩; simp only [ok.injEq] at h; subst h
    rw [u32_cast_u64_eq, sext16_to_32_spec _ hi1, ha32]
    have hmask : (u64ToUInt64 a).toUInt32.toUInt64 &&& 65535 = u64ToUInt64 a &&& 65535 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (((u64ToUInt64 a).toNat % 2 ^ 32) &&& (2 ^ 16 - 1)) = (u64ToUInt64 a).toNat &&& (2 ^ 16 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32)]
    unfold sext16To32; rw [hmask]
  · exact sext8_to_64_spec a h
  · exact sext16_to_64_spec a h
  · exact sext32_to_64_spec a h
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : UScalar.cast .U32 a = UScalar.cast .U32 b <;>
      simp [hc, cmpBool, ← ha32, ← hb32, u32ToUInt32_inj] <;> rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : UScalar.cast .U32 a = UScalar.cast .U32 b <;>
      simp [hc, cmpBool, ← ha32, ← hb32, u32ToUInt32_inj] <;> rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    have hlt : ∀ {x y : Std.U32}, x < y → (u32ToUInt32 x < u32ToUInt32 y) :=
      fun hx => (u32ToUInt32_lt _ _).mpr ((uscalar_lt_iff _ _).mp hx)
    by_cases hc : UScalar.cast .U32 a < UScalar.cast .U32 b
    · have h' : (u64ToUInt64 a).toUInt32 < (u64ToUInt64 b).toUInt32 := by rw [← ha32, ← hb32]; exact hlt hc
      simp [hc, h', cmpBool] ; rfl
    · have h' : ¬((u64ToUInt64 a).toUInt32 < (u64ToUInt64 b).toUInt32) := by
        rw [← ha32, ← hb32, (u32ToUInt32_lt _ _)]; exact mt (uscalar_lt_iff _ _).mpr hc
      simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : UScalar.cast .U32 a ≤ UScalar.cast .U32 b
    · have h' : (u64ToUInt64 a).toUInt32 ≤ (u64ToUInt64 b).toUInt32 := by
        rw [← ha32, ← hb32, (u32ToUInt32_le _ _)]; exact (uscalar_le_iff _ _).mp hc
      simp [hc, h', cmpBool] ; rfl
    · have h' : ¬((u64ToUInt64 a).toUInt32 ≤ (u64ToUInt64 b).toUInt32) := by
        rw [← ha32, ← hb32, (u32ToUInt32_le _ _)]; exact mt (uscalar_le_iff _ _).mpr hc
      simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : UScalar.cast .U32 a > UScalar.cast .U32 b
    · have h' : (u64ToUInt64 b).toUInt32 < (u64ToUInt64 a).toUInt32 := by
        rw [← ha32, ← hb32, (u32ToUInt32_lt _ _)]; exact (uscalar_lt_iff _ _).mp hc
      simp [hc, h', cmpBool] ; rfl
    · have h' : ¬((u64ToUInt64 b).toUInt32 < (u64ToUInt64 a).toUInt32) := by
        rw [← ha32, ← hb32, (u32ToUInt32_lt _ _)]; exact mt (uscalar_lt_iff _ _).mpr hc
      simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : UScalar.cast .U32 a ≥ UScalar.cast .U32 b
    · have h' : (u64ToUInt64 b).toUInt32 ≤ (u64ToUInt64 a).toUInt32 := by
        rw [← ha32, ← hb32, (u32ToUInt32_le _ _)]; exact (uscalar_le_iff _ _).mp hc
      simp [hc, h', cmpBool] ; rfl
    · have h' : ¬((u64ToUInt64 b).toUInt32 ≤ (u64ToUInt64 a).toUInt32) := by
        rw [← ha32, ← hb32, (u32ToUInt32_le _ _)]; exact mt (uscalar_le_iff _ _).mpr hc
      simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt32, cmpBool, hx64]
    by_cases hc : (UScalar.cast .U32 a ^^^ 2147483648#u32) < (UScalar.cast .U32 b ^^^ 2147483648#u32)
    · have h' : (u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; exact (uscalar_lt_iff _ _).mp hc
      simp [hc, h'] ; rfl
    · have h' : ¬(u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; exact mt (uscalar_lt_iff _ _).mpr hc
      simp [hc, h'] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt32, cmpBool, hx64]
    by_cases hc : (UScalar.cast .U32 a ^^^ 2147483648#u32) ≤ (UScalar.cast .U32 b ^^^ 2147483648#u32)
    · have h' : ¬(u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; have := (uscalar_le_iff _ _).mp hc; omega
      simp [hc, h'] ; rfl
    · have h' : (u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; have : ¬(UScalar.cast .U32 a ^^^ 2147483648#u32).val ≤ _ := mt (uscalar_le_iff _ _).mpr hc; omega
      simp [hc, h'] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt32, cmpBool, hx64]
    by_cases hc : (UScalar.cast .U32 a ^^^ 2147483648#u32) > (UScalar.cast .U32 b ^^^ 2147483648#u32)
    · have h' : (u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; exact (uscalar_lt_iff _ _).mp hc
      simp [hc, h'] ; rfl
    · have h' : ¬(u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; exact mt (uscalar_lt_iff _ _).mpr hc
      simp [hc, h'] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt32, cmpBool, hx64]
    by_cases hc : (UScalar.cast .U32 a ^^^ 2147483648#u32) ≥ (UScalar.cast .U32 b ^^^ 2147483648#u32)
    · have h' : ¬(u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; have := (uscalar_le_iff _ _).mp hc; omega
      simp [hc, h'] ; rfl
    · have h' : (u32ToUInt32 (UScalar.cast .U32 a ^^^ 2147483648#u32)).toUInt64 < (u32ToUInt32 (UScalar.cast .U32 b ^^^ 2147483648#u32)).toUInt64 := by
        rw [UInt64.lt_iff_toNat_lt, u64_toNat_eq_u32_val, u64_toNat_eq_u32_val]; have : ¬(UScalar.cast .U32 b ^^^ 2147483648#u32).val ≤ _ := mt (uscalar_le_iff _ _).mpr hc; omega
      simp [hc, h'] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : a = b <;> simp [hc, cmpBool, u64ToUInt64_inj] <;> rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : a = b <;> simp [hc, cmpBool, u64ToUInt64_inj] <;> rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : a < b
    · have h' := (u64ToUInt64_lt _ _).mpr ((uscalar_lt_iff _ _).mp hc); simp [hc, h', cmpBool] ; rfl
    · have h' : ¬(u64ToUInt64 a < u64ToUInt64 b) := mt (u64ToUInt64_lt _ _).mp (mt (uscalar_lt_iff _ _).mpr hc); simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : a ≤ b
    · have h' := (u64ToUInt64_le _ _).mpr ((uscalar_le_iff _ _).mp hc); simp [hc, h', cmpBool] ; rfl
    · have h' : ¬(u64ToUInt64 a ≤ u64ToUInt64 b) := mt (u64ToUInt64_le _ _).mp (mt (uscalar_le_iff _ _).mpr hc); simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : a > b
    · have h' := (u64ToUInt64_lt _ _).mpr ((uscalar_lt_iff _ _).mp hc); simp [hc, h', cmpBool] ; rfl
    · have h' : ¬(u64ToUInt64 b < u64ToUInt64 a) := mt (u64ToUInt64_lt _ _).mp (mt (uscalar_lt_iff _ _).mpr hc); simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    by_cases hc : a ≥ b
    · have h' := (u64ToUInt64_le _ _).mpr ((uscalar_le_iff _ _).mp hc); simp [hc, h', cmpBool] ; rfl
    · have h' : ¬(u64ToUInt64 b ≤ u64ToUInt64 a) := mt (u64ToUInt64_le _ _).mp (mt (uscalar_le_iff _ _).mpr hc); simp [hc, h', cmpBool] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt64, cmpBool, ← hxor64]
    by_cases hc : (a ^^^ 9223372036854775808#u64) < (b ^^^ 9223372036854775808#u64)
    · have h' := (u64ToUInt64_lt _ _).mpr ((uscalar_lt_iff _ _).mp hc); simp [hc, h'] ; rfl
    · have h' : ¬(u64ToUInt64 (a ^^^ 9223372036854775808#u64) < u64ToUInt64 (b ^^^ 9223372036854775808#u64)) := mt (u64ToUInt64_lt _ _).mp (mt (uscalar_lt_iff _ _).mpr hc); simp [hc, h'] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt64, cmpBool, ← hxor64]
    by_cases hc : (a ^^^ 9223372036854775808#u64) ≤ (b ^^^ 9223372036854775808#u64)
    · have h' : ¬(b ^^^ 9223372036854775808#u64).val < (a ^^^ 9223372036854775808#u64).val := by have := (uscalar_le_iff _ _).mp hc; omega
      simp only [hc, ↓reduceIte, u64ToUInt64_lt, h', decide_false, Bool.not_false]; rfl
    · have h' : (b ^^^ 9223372036854775808#u64).val < (a ^^^ 9223372036854775808#u64).val := by have : ¬(a ^^^ 9223372036854775808#u64).val ≤ _ := mt (uscalar_le_iff _ _).mpr hc; omega
      simp only [hc, u64ToUInt64_lt, h', decide_true, Bool.not_true]; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt64, cmpBool, ← hxor64]
    by_cases hc : (a ^^^ 9223372036854775808#u64) > (b ^^^ 9223372036854775808#u64)
    · have h' := (u64ToUInt64_lt _ _).mpr ((uscalar_lt_iff _ _).mp hc); simp [hc, h'] ; rfl
    · have h' : ¬(u64ToUInt64 (b ^^^ 9223372036854775808#u64) < u64ToUInt64 (a ^^^ 9223372036854775808#u64)) := mt (u64ToUInt64_lt _ _).mp (mt (uscalar_lt_iff _ _).mpr hc); simp [hc, h'] ; rfl
  · rw [cmp_bool_spec] at h; simp only [ok.injEq] at h; subst h
    simp only [slt64, cmpBool, ← hxor64]
    by_cases hc : (a ^^^ 9223372036854775808#u64) ≥ (b ^^^ 9223372036854775808#u64)
    · have h' : ¬(a ^^^ 9223372036854775808#u64).val < (b ^^^ 9223372036854775808#u64).val := by have := (uscalar_le_iff _ _).mp hc; omega
      simp only [hc, ↓reduceIte, u64ToUInt64_lt, h', decide_false, Bool.not_false]; rfl
    · have h' : (a ^^^ 9223372036854775808#u64).val < (b ^^^ 9223372036854775808#u64).val := by have : ¬(b ^^^ 9223372036854775808#u64).val ≤ _ := mt (uscalar_le_iff _ _).mpr hc; omega
      simp only [hc, u64ToUInt64_lt, h', decide_true, Bool.not_true]; rfl

private def a64AluOpTag : RA64AluOp → Nat
  | .Add64 => 0 | .Sub64 => 1 | .And64 => 2 | .Or64 => 3 | .Xor64 => 4
  | .Shl64 => 5 | .ShrU64 => 6 | .ShrS64 => 7
  | .Add32 => 8 | .Sub32 => 9 | .And32 => 10 | .Or32 => 11 | .Xor32 => 12
  | .Shl32 => 13 | .ShrU32 => 14 | .ShrS32 => 15
  | .AddExtUxtw => 16
  | .Sxtb32 => 17 | .Sxth32 => 18 | .Sxtb64 => 19 | .Sxth64 => 20 | .Sxtw64 => 21
  | .Eq32 => 22 | .Ne32 => 23 | .LtU32 => 24 | .LeU32 => 25 | .GtU32 => 26 | .GeU32 => 27
  | .LtS32 => 28 | .LeS32 => 29 | .GtS32 => 30 | .GeS32 => 31
  | .Eq64 => 32 | .Ne64 => 33 | .LtU64 => 34 | .LeU64 => 35 | .GtU64 => 36 | .GeU64 => 37
  | .LtS64 => 38 | .LeS64 => 39 | .GtS64 => 40 | .GeS64 => 41

private def a64AluOpTag' : A64AluOp → Nat
  | .add64 => 0 | .sub64 => 1 | .and64 => 2 | .or64 => 3 | .xor64 => 4
  | .shl64 => 5 | .shrU64 => 6 | .shrS64 => 7
  | .add32 => 8 | .sub32 => 9 | .and32 => 10 | .or32 => 11 | .xor32 => 12
  | .shl32 => 13 | .shrU32 => 14 | .shrS32 => 15
  | .addExtUxtw => 16
  | .sxtb32 => 17 | .sxth32 => 18 | .sxtb64 => 19 | .sxth64 => 20 | .sxtw64 => 21
  | .eq32 => 22 | .ne32 => 23 | .ltU32 => 24 | .leU32 => 25 | .gtU32 => 26 | .geU32 => 27
  | .ltS32 => 28 | .leS32 => 29 | .gtS32 => 30 | .geS32 => 31
  | .eq64 => 32 | .ne64 => 33 | .ltU64 => 34 | .leU64 => 35 | .gtU64 => 36 | .geU64 => 37
  | .ltS64 => 38 | .leS64 => 39 | .gtS64 => 40 | .geS64 => 41

private theorem a64AluOp_disc_val (a : RA64AluOp) :
    (a.read_discriminant).val = Int.ofNat (a64AluOpTag a) := by
  cases a <;> simp [magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.read_discriminant, a64AluOpTag]

private theorem a64AluOp_tag_lift (a : RA64AluOp) :
    a64AluOpTag' (liftA64AluOp a) = a64AluOpTag a := by
  cases a <;> rfl

private theorem a64AluOp_tag'_inj {x y : A64AluOp} (h : a64AluOpTag' x = a64AluOpTag' y) : x = y := by
  cases x <;> cases y <;> first | rfl | (simp [a64AluOpTag'] at h)

private theorem a64AluOp_eq_spec (a b : RA64AluOp) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.Insts.CoreCmpPartialEqA64AluOp.eq a b =
      ok (liftA64AluOp a == liftA64AluOp b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.Insts.CoreCmpPartialEqA64AluOp.eq
  simp only [ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro he
    have hv := congrArg IScalar.val he
    rw [a64AluOp_disc_val, a64AluOp_disc_val] at hv
    have hv' : a64AluOpTag a = a64AluOpTag b := Int.ofNat.inj hv
    rw [← a64AluOp_tag_lift, ← a64AluOp_tag_lift] at hv'
    exact a64AluOp_tag'_inj hv'
  · intro he
    have hv : a64AluOpTag a = a64AluOpTag b := by
      rw [← a64AluOp_tag_lift, ← a64AluOp_tag_lift, he]
    exact IScalar.eq_of_val_eq (by rw [a64AluOp_disc_val, a64AluOp_disc_val, hv])

private theorem sym64_disc_val (s : RSym64) :
    (s.read_discriminant).val = match s with
      | .Const _ => 0 | .Param _ => 1 | .Eff _ => 2 | .MemBase => 3 | .Op _ _ _ => 4 := by
  cases s <;> simp [magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.read_discriminant]

private theorem sym64_eq_spec (a b : RSym64) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.Insts.CoreCmpPartialEqSym64.eq a b =
      ok (liftSym64 a == liftSym64 b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.Insts.CoreCmpPartialEqSym64.eq
  have hdisc : (a.read_discriminant = b.read_discriminant) ↔ (a.read_discriminant).val = (b.read_discriminant).val :=
    ⟨congrArg IScalar.val, IScalar.eq_of_val_eq⟩
  by_cases hd : a.read_discriminant = b.read_discriminant
  · rw [ite_eq_left hd]
    have hdv := hdisc.mp hd
    cases a <;> cases b <;> simp only [sym64_disc_val] at hdv
    all_goals try omega
    · rename_i x y
      simp only [core.cmp.impls.PartialEqU64.eq, lift, ok.injEq, liftSym64]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, show ((Sym64.const (u64ToUInt64 x) == Sym64.const (u64ToUInt64 y)) = true) ↔
        (u64ToUInt64 x = u64ToUInt64 y) from by
          constructor
          · intro h; injection (beq_iff_eq.mp h)
          · intro h; rw [h]; exact beq_iff_eq.mpr rfl]
      exact u64ToUInt64_inj.symm
    · rename_i x y
      simp only [core.cmp.impls.PartialEqU32.eq, lift, ok.injEq, liftSym64]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, show ((Sym64.param x.val == Sym64.param y.val) = true) ↔ (x.val = y.val) from by
        constructor
        · intro h; injection (beq_iff_eq.mp h)
        · intro h; rw [h]; exact beq_iff_eq.mpr rfl]
      exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    · rename_i x y
      simp only [core.cmp.impls.PartialEqU32.eq, lift, ok.injEq, liftSym64]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, show ((Sym64.eff x.val == Sym64.eff y.val) = true) ↔ (x.val = y.val) from by
        constructor
        · intro h; injection (beq_iff_eq.mp h)
        · intro h; rw [h]; exact beq_iff_eq.mpr rfl]
      exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    · rfl
    · rename_i op1 l1 r1 op2 l2 r2
      simp only [core.cmp.impls.PartialEqU32.eq, lift, bind_ok, liftSym64]
      by_cases h1 : l1 = l2
      · subst h1
        by_cases h2 : r1 = r2
        · subst h2
          simp only [decide_true, ↓reduceIte, a64AluOp_eq_spec, ok.injEq]
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, show ((Sym64.op (liftA64AluOp op1) l1.val r1.val == Sym64.op (liftA64AluOp op2) l1.val r1.val) = true) ↔
            (liftA64AluOp op1 = liftA64AluOp op2) from by
              constructor
              · intro h; injection (beq_iff_eq.mp h)
              · intro h; rw [h]; exact beq_iff_eq.mpr rfl]
        · have hne : r1.val ≠ r2.val := fun e => h2 (UScalar.eq_of_val_eq e)
          simp only [decide_true, ↓reduceIte, decide_eq_false h2, Bool.false_eq_true, ok.injEq]
          symm; apply Bool.eq_false_iff.mpr
          intro e; apply hne; injection (beq_iff_eq.mp e)
      · have hne : l1.val ≠ l2.val := fun e => h1 (UScalar.eq_of_val_eq e)
        simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, ok.injEq]
        symm; apply Bool.eq_false_iff.mpr
        intro e; apply hne; injection (beq_iff_eq.mp e)
  · rw [ite_eq_right hd]
    have hdv : (a.read_discriminant).val ≠ (b.read_discriminant).val := mt hdisc.mpr hd
    cases a <;> cases b <;> simp only [sym64_disc_val] at hdv
    all_goals first | (exact absurd rfl hdv) | rfl

private theorem find_sym64_loop_spec (nodes : Slice RSym64) (target : RSym64)
    (hBnd : nodes.val.length < 4294967296) :
    ∀ (n : Nat) (found : Option Std.U32) (i : Std.Usize) (res : Option Std.U32),
      nodes.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64_loop nodes target found i = ok res →
      (match found with
       | some x => res = some x
       | none => res.map (·.val) = findSym64Aux (liftSym64 target) ((nodes.val.map liftSym64).drop i.val) i.val) := by
  intro n
  induction n with
  | zero =>
      intro found i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64_loop.body at hcf
      cases found with
      | some x =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; simp only [ok.injEq] at hloop; exact hloop.symm
      | none =>
          have hge : ¬(i < Slice.len nodes) := by
            show ¬(i.val < (Slice.len nodes).val); rw [slice_len_val]; omega
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hge, ok.injEq] at hcf
          rw [← hcf] at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp; omega)]; rfl
  | succ k ih =>
      intro found i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64_loop.body at hcf
      cases found with
      | some x =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; simp only [ok.injEq] at hloop; exact hloop.symm
      | none =>
          have hlt : i < Slice.len nodes := by
            show i.val < (Slice.len nodes).val; rw [slice_len_val]; omega
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨s, hs, hcf⟩
          rw [sym64_eq_spec, bind_ok] at hcf
          have ⟨hiLt, hgs⟩ := slice_index_ok hs
          have hdrop : (nodes.val.map liftSym64).drop i.val =
              liftSym64 s :: (nodes.val.map liftSym64).drop (i.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hgs]; rfl
          rw [hdrop, findSym64Aux]
          by_cases heq : (liftSym64 s == liftSym64 target) = true
          · rw [ite_eq_left heq] at hcf ⊢
            simp only [lift, bind_ok] at hcf
            rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
            simp only [ok.injEq] at hcf
            rw [← hcf] at hloop; dsimp only at hloop
            rw [loop] at hloop
            rcases ok_bind_elim hloop with ⟨cf2, hcf2, hloop2⟩
            unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64_loop.body at hcf2
            simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf2
            rw [← hcf2] at hloop2; simp only [ok.injEq] at hloop2; subst hloop2
            simp only [Option.map_some, Option.some.injEq]
            exact usize_cast_u32_val (Nat.lt_trans hiLt hBnd)
          · rw [ite_eq_right heq] at hcf ⊢
            rcases ok_bind_elim hcf with ⟨found1, hfd, hcf⟩
            have hfd' : found1 = none := (ok_inj hfd).symm
            subst hfd'
            rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
            have hcf' : cf = .cont (none, i2) := (ok_inj hcf).symm
            rw [hcf'] at hloop; dsimp only at hloop
            have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
            have hstep := ih none i2 res (by omega) hloop
            rwa [hi2v] at hstep

private theorem find_sym64_spec (nodes : Slice RSym64) (target : RSym64)
    (hBnd : nodes.val.length < 4294967296) {res : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64 nodes target = ok res) :
    res.map (·.val) = findSym64 (nodes.val.map liftSym64) (liftSym64 target) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_sym64 at h
  have h1 := find_sym64_loop_spec nodes target hBnd nodes.val.length none 0#usize res
    (by change nodes.val.length - 0 = _; omega) h
  simpa [findSym64] using h1

private theorem intern64_mono {a a1 : RSym64Arena} {nd : RSym64} {id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 a nd = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 at h
  rcases ok_bind_elim h with ⟨o, _, h⟩
  cases o with
  | some idx => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | none =>
      simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨a1', ha1', h⟩
      simp only [ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp only [vec_push_ok ha1', List.length_append, List.length_singleton]; omega

private theorem intern64_spec {a a1 : RSym64Arena} {nd : RSym64} {id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 a nd = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = intern64 (liftSym64Arena a) (liftSym64 nd) := by
  have hMono := intern64_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 at h
  unfold intern64
  rw [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  have hFind := find_sym64_spec a.nodes.slice nd (by simp [vec_slice_val]; omega) ho
  simp only [vec_slice_val] at hFind
  rw [← show liftSym64Arena a = a.nodes.val.map liftSym64 from rfl] at hFind
  rw [← hFind]
  cases o with
  | some idx =>
      simp only [ok.injEq, Prod.mk.injEq, Option.map_some] at h ⊢
      exact ⟨by rw [← h.2], by rw [← h.1]⟩
  | none =>
      simp only [lift, bind_ok, Option.map_none] at h ⊢
      rcases ok_bind_elim h with ⟨n1, hn1, h⟩
      simp only [ok.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      have hn1v := vec_push_ok hn1
      refine Prod.ext ?_ ?_
      · simp [liftSym64Arena, hn1v, List.map_append]
      · simp only []
        rw [usize_cast_u32_val (Nat.lt_of_le_of_lt hMono hBnd)]
        simp [liftSym64Arena]

private theorem c64_mono {a a1 : RSym64Arena} {v : Std.U64} {id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 a v = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length :=
  intern64_mono h

private theorem c64_spec {a a1 : RSym64Arena} {v : Std.U64} {id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 a v = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = c64 (liftSym64Arena a) (u64ToUInt64 v) :=
  intern64_spec hBnd h

/-! ### Section 4B: `mk_op64`, Symbolic Lowering & `lower_ir_block_sym_a64` -/

private theorem get_sym64_spec (nodes : Slice RSym64) (id : Std.U32) {res : Option RSym64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.get_sym64 nodes id = ok res) :
    res.map liftSym64 = (nodes.val.map liftSym64)[id.val]? := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.get_sym64 at h
  simp only [lift, bind_ok] at h
  have hidv : (UScalar.cast .Usize id).val = id.val := u32_cast_usize_val id
  by_cases hlt : UScalar.cast .Usize id < Slice.len nodes
  · simp only [hlt, ↓reduceIte] at h
    rcases ok_bind_elim h with ⟨s, hs, h⟩
    simp only [ok.injEq] at h; subst h
    have ⟨_, hgs⟩ := slice_index_ok hs
    rw [hidv] at hgs
    simp [List.getElem?_map, hgs]
  · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
    have hge : nodes.val.length ≤ id.val := by
      have : ¬((UScalar.cast .Usize id).val < (Slice.len nodes).val) := hlt
      rw [hidv, slice_len_val] at this; omega
    simp [List.getElem?_map, List.getElem?_eq_none hge]

private theorem is_const_sym64_spec (o : Option RSym64) {res : Option Std.U64}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.is_const_sym64 o = ok res) :
    res.map u64ToUInt64 = isConstSym64 (o.map liftSym64) := by
  cases o with
  | none =>
      simp only [magnetite_ir_v2.magnetite_v2_validator.aarch64_val.is_const_sym64, ok.injEq] at h
      subst h; rfl
  | some s =>
      cases s <;>
        simp only [magnetite_ir_v2.magnetite_v2_validator.aarch64_val.is_const_sym64, ok.injEq] at h <;>
        subst h <;> rfl

private theorem u64_eq_zero_iff (x : Std.U64) : (u64ToUInt64 x == 0) = true ↔ x = 0#u64 := by
  rw [beq_iff_eq]; exact ⟨fun e => u64ToUInt64_inj.mp e, fun e => by rw [e]; rfl⟩

private theorem u64_eq_max_iff (x : Std.U64) :
    (u64ToUInt64 x == 0xFFFFFFFFFFFFFFFF) = true ↔ x = 18446744073709551615#u64 := by
  rw [beq_iff_eq]; exact ⟨fun e => u64ToUInt64_inj.mp e, fun e => by rw [e]; rfl⟩

private theorem mk_op64_mono {a a1 : RSym64Arena} {op : RA64AluOp} {l r id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 a op l r = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 at h
  rcases ok_bind_elim h with ⟨ln, _, h⟩
  rcases ok_bind_elim h with ⟨rn, _, h⟩
  rcases ok_bind_elim h with ⟨o, _, h⟩
  rcases ok_bind_elim h with ⟨o1, _, h⟩
  cases o <;> cases o1
  case some.some av bv =>
    dsimp only at h
    rcases ok_bind_elim h with ⟨ev, _, h⟩
    exact c64_mono h
  all_goals (
    cases op <;> dsimp only at h
    all_goals first
      | exact intern64_mono h
      | (repeat (first
          | exact intern64_mono h
          | (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2])
          | split at h)))

private theorem mk_op64_spec {a a1 : RSym64Arena} {op : RA64AluOp} {l r id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 a op l r = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = mkOp64 (liftSym64Arena a) (liftA64AluOp op) l.val r.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 at h
  unfold mkOp64
  rw [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨ln, hln, h⟩
  rcases ok_bind_elim h with ⟨rn, hrn, h⟩
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩
  have hln' := get_sym64_spec a.nodes.slice l hln
  have hrn' := get_sym64_spec a.nodes.slice r hrn
  simp only [vec_slice_val] at hln' hrn'
  have ho' := is_const_sym64_spec ln ho
  have ho1' := is_const_sym64_spec rn ho1
  rw [hln'] at ho'; rw [hrn'] at ho1'
  change _ = match isConstSym64 ((a.nodes.val.map liftSym64)[l.val]?),
                    isConstSym64 ((a.nodes.val.map liftSym64)[r.val]?) with
    | some av, some bv => c64 (liftSym64Arena a) (evalA64Alu (liftA64AluOp op) av bv)
    | lc, rc => _
  rw [← ho', ← ho1']
  have hlv : (l.val == r.val) = decide (l = r) := by
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => UScalar.eq_of_val_eq e, fun e => congrArg UScalar.val e⟩
  have hZero : ∀ (x : Std.U64), (some (u64ToUInt64 x) == some 0) = decide (x = 0#u64) := fun x =>
    Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun e => u64ToUInt64_inj.mp (Option.some.inj e), fun e => by rw [e]; rfl⟩)
  have hMax : ∀ (x : Std.U64), (some (u64ToUInt64 x) == some 0xFFFFFFFFFFFFFFFF) = decide (x = 18446744073709551615#u64) := fun x =>
    Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun e => u64ToUInt64_inj.mp (Option.some.inj e), fun e => by rw [e]; rfl⟩)
  cases o with
  | some av =>
      cases o1 with
      | some bv =>
          dsimp only [Option.map_some] at h ⊢
          rcases ok_bind_elim h with ⟨ev, hev, h⟩
          have he := eval_a64_alu_spec op av bv hev
          have h1 := c64_spec hBnd h
          rw [he] at h1; exact h1
      | none =>
          dsimp only [Option.map_some, Option.map_none] at h ⊢
          have hRZero : ((none : Option UInt64) == some 0) = false := rfl
          have hRMax : ((none : Option UInt64) == some 0xFFFFFFFFFFFFFFFF) = false := rfl
          cases op <;> dsimp only [liftA64AluOp] at h ⊢
          all_goals try exact intern64_spec hBnd h
          · by_cases hz : av = 0#u64
            · subst hz; simp only [hZero, decide_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hZero, decide_eq_false hz, hRZero, ite_eq_right (by decide), ite_eq_right (by decide)]
              split at h
              · contradiction
              · exact intern64_spec hBnd h
          · by_cases heq : l = r
            · subst heq; simp only [hlv, decide_true, ↓reduceIte] at h ⊢
              exact c64_spec hBnd h
            · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
              exact intern64_spec hBnd h
          · by_cases hmx : av = 18446744073709551615#u64
            · subst hmx; simp only [hMax, decide_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · by_cases hz : av = 0#u64
              · subst hz
                simp only [hMax, hZero, hRMax, hRZero, decide_true, Bool.false_eq_true, Bool.true_or, ↓reduceIte]
                split at h
                · contradiction
                · split at h
                  · exact c64_spec hBnd h
                  · contradiction
              · simp only [hMax, hZero, hRMax, hRZero, hmx, hz, decide_false, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
                split at h
                · contradiction
                · split at h
                  · contradiction
                  · by_cases heq : l = r
                    · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                      have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
                    · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                      exact intern64_spec hBnd h
          · by_cases hz : av = 0#u64
            · subst hz; simp only [hZero, decide_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hZero, decide_eq_false hz, hRZero, ite_eq_right (by decide), ite_eq_right (by decide)]
              split at h
              · contradiction
              · by_cases heq : l = r
                · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                  have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
                · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                  exact intern64_spec hBnd h
          · by_cases hz : av = 0#u64
            · subst hz; simp only [hZero, decide_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hZero, decide_eq_false hz, hRZero, ite_eq_right (by decide), ite_eq_right (by decide)]
              split at h
              · contradiction
              · by_cases heq : l = r
                · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                  exact c64_spec hBnd h
                · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                  exact intern64_spec hBnd h
  | none =>
      cases o1 with
      | none =>
          dsimp only [Option.map_none] at h ⊢
          have hRZero : ((none : Option UInt64) == some 0) = false := rfl
          have hRMax : ((none : Option UInt64) == some 0xFFFFFFFFFFFFFFFF) = false := rfl
          cases op <;> dsimp only [liftA64AluOp] at h ⊢
          all_goals try exact intern64_spec hBnd h
          · simp only [hRZero, Bool.false_eq_true, ↓reduceIte]
            by_cases heq : l = r
            · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
              exact c64_spec hBnd h
            · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
              exact intern64_spec hBnd h
          · simp only [hRMax, hRZero, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            by_cases heq : l = r
            · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
              have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
            · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
              exact intern64_spec hBnd h
          · simp only [hRZero, Bool.false_eq_true, ↓reduceIte]
            by_cases heq : l = r
            · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
              have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
            · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
              exact intern64_spec hBnd h
          · simp only [hRZero, Bool.false_eq_true, ↓reduceIte]
            by_cases heq : l = r
            · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
              exact c64_spec hBnd h
            · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
              exact intern64_spec hBnd h
      | some bv =>
          dsimp only [Option.map_none, Option.map_some] at h ⊢
          have hLZero : ((none : Option UInt64) == some 0) = false := rfl
          have hLMax : ((none : Option UInt64) == some 0xFFFFFFFFFFFFFFFF) = false := rfl
          cases op <;> dsimp only [liftA64AluOp] at h ⊢
          all_goals try exact intern64_spec hBnd h
          · by_cases hz : bv = 0#u64
            · subst hz; simp only [hLZero, hZero, decide_true, Bool.false_eq_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hLZero, hZero, decide_eq_false hz, ite_eq_right (by decide), ite_eq_right (by decide)]
              split at h
              · contradiction
              · exact intern64_spec hBnd h
          · by_cases hz : bv = 0#u64
            · subst hz; simp only [hZero, decide_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hZero, decide_eq_false hz, ite_eq_right (by decide)]
              split at h
              · contradiction
              · by_cases heq : l = r
                · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                  exact c64_spec hBnd h
                · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                  exact intern64_spec hBnd h
          · by_cases hmx : bv = 18446744073709551615#u64
            · subst hmx; simp only [hLMax, hMax, decide_true, Bool.false_eq_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · by_cases hz : bv = 0#u64
              · subst hz
                simp only [hLMax, hLZero, hMax, hZero, decide_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
                split at h
                · contradiction
                · split at h
                  · exact c64_spec hBnd h
                  · contradiction
              · simp only [hLMax, hLZero, hMax, hZero, hmx, hz, decide_false, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
                split at h
                · contradiction
                · split at h
                  · contradiction
                  · by_cases heq : l = r
                    · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                      have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
                    · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                      exact intern64_spec hBnd h
          · by_cases hz : bv = 0#u64
            · subst hz; simp only [hLZero, hZero, decide_true, Bool.false_eq_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hLZero, hZero, decide_eq_false hz, ite_eq_right (by decide), ite_eq_right (by decide)]
              split at h
              · contradiction
              · by_cases heq : l = r
                · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                  have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
                · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                  exact intern64_spec hBnd h
          · by_cases hz : bv = 0#u64
            · subst hz; simp only [hLZero, hZero, decide_true, Bool.false_eq_true, ↓reduceIte]
              split at h
              · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
              · contradiction
            · rw [hLZero, hZero, decide_eq_false hz, ite_eq_right (by decide), ite_eq_right (by decide)]
              split at h
              · contradiction
              · by_cases heq : l = r
                · rw [ite_eq_left heq] at h; rw [hlv, decide_eq_true heq, ite_eq_left rfl]
                  exact c64_spec hBnd h
                · rw [ite_eq_right heq] at h; rw [hlv, decide_eq_false heq, ite_eq_right (by decide)]
                  exact intern64_spec hBnd h

private theorem mask_sym64_mono {a a1 : RSym64Arena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mask_sym64 a ty x = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mask_sym64 at h
  cases ty <;> dsimp only at h
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  all_goals (have hp := Prod.mk.inj (ok_inj (by simpa only using h)); rw [← hp.2])

private theorem mask_sym64_spec {a a1 : RSym64Arena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mask_sym64 a ty x = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = maskSym64 (liftSym64Arena a) (liftIntTy ty) x.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mask_sym64 at h
  cases ty <;> dsimp only [maskSym64, liftIntTy] at h ⊢
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 255 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 255 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 65535 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  · rcases ok_bind_elim h with ⟨⟨m, am⟩, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 x m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 65535 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  all_goals (have hp := Prod.mk.inj (ok_inj (by simpa only using h)); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm))

private theorem sext_sym64_mono {a a1 : RSym64Arena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext_sym64 a ty x = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext_sym64 at h
  rcases ok_bind_pair_elim h with ⟨z, az, hz, h⟩
  cases ty
  · exact Nat.le_trans (c64_mono hz) (mk_op64_mono h)
  · exact Nat.le_trans (c64_mono hz) (mk_op64_mono h)
  · exact Nat.le_trans (c64_mono hz) (mk_op64_mono h)
  · exact Nat.le_trans (c64_mono hz) (mk_op64_mono h)
  all_goals (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact c64_mono hz)

private theorem sext_sym64_spec {a a1 : RSym64Arena} {ty : magnetite_ir_v2.IntTy} {x id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext_sym64 a ty x = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = sextSym64 (liftSym64Arena a) (liftIntTy ty) x.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sext_sym64 at h
  unfold sextSym64
  rcases ok_bind_pair_elim h with ⟨z, az, hz, h⟩
  have hTail : az.nodes.val.length ≤ a1.nodes.val.length := by
    cases ty
    · exact mk_op64_mono h
    · exact mk_op64_mono h
    · exact mk_op64_mono h
    · exact mk_op64_mono h
    all_goals (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2])
  have h1 : (liftSym64Arena az, z.val) = c64 (liftSym64Arena a) 0 := c64_spec (Nat.lt_of_le_of_lt hTail hBnd) hz
  rw [← h1]
  cases ty <;> dsimp only [liftIntTy] at ⊢
  · exact mk_op64_spec hBnd h
  · exact mk_op64_spec hBnd h
  · exact mk_op64_spec hBnd h
  · exact mk_op64_spec hBnd h
  all_goals (have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm))

private theorem shift_mask_sym64_mono {a a1 : RSym64Arena} {ty : magnetite_ir_v2.IntTy} {b id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.shift_mask_sym64 a ty b = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.shift_mask_sym64 at h
  cases ty <;> dsimp only at h
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    exact Nat.le_trans (c64_mono hm) (mk_op64_mono h)
  all_goals (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2])

private theorem shift_mask_sym64_spec {a a1 : RSym64Arena} {ty : magnetite_ir_v2.IntTy} {b id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.shift_mask_sym64 a ty b = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = shiftMaskSym64 (liftSym64Arena a) (liftIntTy ty) b.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.shift_mask_sym64 at h
  cases ty <;> dsimp only [shiftMaskSym64, liftIntTy] at h ⊢
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 7 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 7 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 15 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
    change magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 am
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64AluOp.And32 b m = ok (id, a1) at h
    have h1 : (liftSym64Arena am, m.val) = c64 (liftSym64Arena a) 15 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
    have h2 := mk_op64_spec hBnd h
    rw [h2]; rw [← h1]; rfl
  all_goals (have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm))

private theorem lower_binop_sym_a64_mono {a a1 : RSym64Arena} {op : magnetite_ir_v2.BinOpV2}
    {opTy : magnetite_ir_v2.IntTy} {x y id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_binop_sym_a64 a op opTy x y = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_binop_sym_a64 at h
  rw [intTy_is_64_spec, bind_ok] at h
  cases h64 : (liftIntTy opTy).is64 <;> simp only [h64] at h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases op
    all_goals first
      | exact mk_op64_mono h
      | (rcases ok_bind_pair_elim h with ⟨s, a_s, hs, h⟩;          first
         | exact Nat.le_trans (mk_op64_mono hs) (mask_sym64_mono h)
         | exact Nat.le_trans (shift_mask_sym64_mono hs) (mk_op64_mono h)
         | (rcases ok_bind_pair_elim h with ⟨t, at_, ht, h⟩;             first
            | exact Nat.le_trans (sext_sym64_mono hs) (Nat.le_trans (sext_sym64_mono ht) (mk_op64_mono h))
            | exact Nat.le_trans (shift_mask_sym64_mono hs) (Nat.le_trans (mk_op64_mono ht) (mask_sym64_mono h))
            | (rcases ok_bind_pair_elim h with ⟨u, au, hu, h⟩
               exact Nat.le_trans (sext_sym64_mono hs) (Nat.le_trans (shift_mask_sym64_mono ht) (Nat.le_trans (mk_op64_mono hu) (mask_sym64_mono h))))))
  · simp only [↓reduceIte] at h
    cases op <;> exact mk_op64_mono h

private theorem lower_binop_sym_a64_spec {a a1 : RSym64Arena} {op : magnetite_ir_v2.BinOpV2}
    {opTy : magnetite_ir_v2.IntTy} {x y id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_binop_sym_a64 a op opTy x y = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = lowerBinOpSymA64 (liftSym64Arena a) (liftBinOpV2 op) (liftIntTy opTy) x.val y.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_binop_sym_a64 at h
  unfold lowerBinOpSymA64
  rw [intTy_is_64_spec, bind_ok] at h
  cases h64 : (liftIntTy opTy).is64 <;> simp only [h64] at h ⊢
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases op <;> dsimp only [liftBinOpV2]
    all_goals first
      | exact mk_op64_spec hBnd h
      | (rcases ok_bind_pair_elim h with ⟨s, a_s, hs, h⟩
         first
         | (have h1 := mk_op64_spec (Nat.lt_of_le_of_lt (mask_sym64_mono h) hBnd) hs
            have h2 := mask_sym64_spec hBnd h
            dsimp only [liftA64AluOp] at h1; rw [← h1]; dsimp only; exact h2)
         | (have h1 := shift_mask_sym64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hs
            have h2 := mk_op64_spec hBnd h
            rw [← h1]; dsimp only; exact h2)
         | (rcases ok_bind_pair_elim h with ⟨t, at_, ht, h⟩
            first
            | (have h1 := sext_sym64_spec (Nat.lt_of_le_of_lt (Nat.le_trans (sext_sym64_mono ht) (mk_op64_mono h)) hBnd) hs
               have h2 := sext_sym64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) ht
               have h3 := mk_op64_spec hBnd h
               simp only [liftA64AluOp] at h1 h2 h3 ⊢; rw [← h1]; dsimp only; rw [← h2]; dsimp only; exact h3)
            | (have h1 := shift_mask_sym64_spec (Nat.lt_of_le_of_lt (Nat.le_trans (mk_op64_mono ht) (mask_sym64_mono h)) hBnd) hs
               have h2 := mk_op64_spec (Nat.lt_of_le_of_lt (mask_sym64_mono h) hBnd) ht
               have h3 := mask_sym64_spec hBnd h
               simp only [liftA64AluOp] at h1 h2 h3 ⊢; rw [← h1]; dsimp only; rw [← h2]; dsimp only; exact h3)
            | (rcases ok_bind_pair_elim h with ⟨u, au, hu, h⟩
               have h1 := sext_sym64_spec (Nat.lt_of_le_of_lt (Nat.le_trans (shift_mask_sym64_mono ht) (Nat.le_trans (mk_op64_mono hu) (mask_sym64_mono h))) hBnd) hs
               have h2 := shift_mask_sym64_spec (Nat.lt_of_le_of_lt (Nat.le_trans (mk_op64_mono hu) (mask_sym64_mono h)) hBnd) ht
               have h3 := mk_op64_spec (Nat.lt_of_le_of_lt (mask_sym64_mono h) hBnd) hu
               have h4 := mask_sym64_spec hBnd h
               simp only [liftA64AluOp] at h1 h2 h3 h4 ⊢; rw [← h1]; dsimp only; rw [← h2]; dsimp only; rw [← h3]; dsimp only; exact h4)))
  · simp only [↓reduceIte] at h ⊢
    cases op <;> exact mk_op64_spec hBnd h

private theorem lower_cast_sym_a64_mono {a a1 : RSym64Arena} {op : magnetite_ir_v2.CastOp}
    {srcTy dstTy : magnetite_ir_v2.IntTy} {s id : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_cast_sym_a64 a op srcTy dstTy s = ok (id, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_cast_sym_a64 at h
  rcases ok_bind_pair_elim h with ⟨z, az, hz, h⟩
  have hcz := c64_mono hz
  cases op
  · have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact hcz
  · rcases ok_bind_elim h with ⟨b, hb, h⟩
    rw [intTy_is_64_spec] at hb; have hb' := ok_inj hb; subst hb'
    cases h64 : (liftIntTy dstTy).is64 <;> rw [h64] at h <;> simp only [↓reduceIte, Bool.false_eq_true] at h
    · rcases ok_bind_pair_elim h with ⟨s32, a32, hs32, h⟩
      exact Nat.le_trans hcz (Nat.le_trans (sext_sym64_mono hs32) (mask_sym64_mono h))
    · cases srcTy
      all_goals first
        | exact Nat.le_trans hcz (mk_op64_mono h)
        | (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact hcz)
  · cases dstTy
    all_goals first
      | (rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩; exact Nat.le_trans hcz (Nat.le_trans (c64_mono hm) (mk_op64_mono h)))
      | exact Nat.le_trans hcz (mk_op64_mono h)
      | (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact hcz)
  · have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact hcz

private theorem lower_cast_sym_a64_spec {a a1 : RSym64Arena} {op : magnetite_ir_v2.CastOp}
    {srcTy dstTy : magnetite_ir_v2.IntTy} {s id : Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_cast_sym_a64 a op srcTy dstTy s = ok (id, a1)) :
    (liftSym64Arena a1, id.val) = lowerCastSymA64 (liftSym64Arena a) (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy) s.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_cast_sym_a64 at h
  unfold lowerCastSymA64
  rcases ok_bind_pair_elim h with ⟨z, az, hz, h⟩
  have hTailMono : az.nodes.val.length ≤ a1.nodes.val.length := by
    cases op
    · have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]
    · rcases ok_bind_elim h with ⟨b, hb, h⟩
      rw [intTy_is_64_spec] at hb; have hb' := ok_inj hb; subst hb'
      cases h64 : (liftIntTy dstTy).is64 <;> rw [h64] at h <;> simp only [↓reduceIte, Bool.false_eq_true] at h
      · rcases ok_bind_pair_elim h with ⟨s32, a32, hs32, h⟩
        exact Nat.le_trans (sext_sym64_mono hs32) (mask_sym64_mono h)
      · cases srcTy
        all_goals first
          | exact mk_op64_mono h
          | (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2])
    · cases dstTy
      all_goals first
        | (rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩; exact Nat.le_trans (c64_mono hm) (mk_op64_mono h))
        | exact mk_op64_mono h
        | (have hp := Prod.mk.inj (ok_inj h); rw [← hp.2])
    · have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]
  have h0 : (liftSym64Arena az, z.val) = c64 (liftSym64Arena a) 0 := c64_spec (Nat.lt_of_le_of_lt hTailMono hBnd) hz
  rw [← h0]
  cases op <;> dsimp only [liftCastOp] at h ⊢
  · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
  · rcases ok_bind_elim h with ⟨b, hb, h⟩
    rw [intTy_is_64_spec] at hb; have hb' := ok_inj hb; subst hb'
    cases h64 : (liftIntTy dstTy).is64 <;> simp only [h64, ↓reduceIte, Bool.false_eq_true] at h ⊢
    · rcases ok_bind_pair_elim h with ⟨s32, a32, hs32, h⟩
      have h1 := sext_sym64_spec (Nat.lt_of_le_of_lt (mask_sym64_mono h) hBnd) hs32
      have h2 := mask_sym64_spec hBnd h
      rw [← h1]; exact h2
    · cases srcTy <;> dsimp only [liftIntTy] at h ⊢
      all_goals first
        | exact mk_op64_spec hBnd h
        | (have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm))
  · cases dstTy <;> dsimp only [liftIntTy] at h ⊢
    · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
      have h1 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
      have h2 := mk_op64_spec hBnd h
      have hff : u64ToUInt64 255#u64 = 255 := rfl; rw [hff] at h1
      rw [← h1]; dsimp only; exact h2
    · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
      have h1 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
      have h2 := mk_op64_spec hBnd h
      have hff : u64ToUInt64 255#u64 = 255 := rfl; rw [hff] at h1
      rw [← h1]; dsimp only; exact h2
    · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
      have h1 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
      have h2 := mk_op64_spec hBnd h
      have hff : u64ToUInt64 65535#u64 = 65535 := rfl; rw [hff] at h1
      rw [← h1]; dsimp only; exact h2
    · rcases ok_bind_pair_elim h with ⟨m, am, hm, h⟩
      have h1 := c64_spec (Nat.lt_of_le_of_lt (mk_op64_mono h) hBnd) hm
      have h2 := mk_op64_spec hBnd h
      have hff : u64ToUInt64 65535#u64 = 65535 := rfl; rw [hff] at h1
      rw [← h1]; dsimp only; exact h2
    · exact mk_op64_spec hBnd h
    · exact mk_op64_spec hBnd h
    · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
    · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)
  · have hp := Prod.mk.inj (ok_inj h); exact Prod.ext (congrArg liftSym64Arena hp.2.symm) (congrArg UScalar.val hp.1.symm)

private theorem ir_lower_load_a64_mono {a a1 : RSym64Arena} {w : magnetite_ir_v2.MemWidth}
    {signed : Bool} {dstTy : magnetite_ir_v2.IntTy} {addrSym id : Std.U32}
    {effs effs1 : alloc.vec.Vec RA64MachEffect}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_load_a64 a w signed dstTy addrSym effs = ok (id, a1, effs1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ effs.val.length ≤ effs1.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_load_a64 at h
  rcases ok_bind_elim h with ⟨k, _, h⟩
  cases w
  · cases signed
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
      rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
      rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      by_cases h8 : bw > 8#u32
      · rw [ite_eq_left h8] at h
        rcases ok_bind_elim h with ⟨is64, _, h⟩
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        by_cases h16 : bw = 16#u32
        · simp only [h16, ↓reduceIte] at h
          rcases ok_bind_pair_elim h with ⟨r2, a2', hr2, h⟩
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
          rw [← h2, ← h3]; exact ⟨Nat.le_trans (intern64_mono hr1) (mask_sym64_mono hr2), by rw [vec_push_ok he1]; simp⟩
        · simp only [h16, ↓reduceIte] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
          rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
      · rw [ite_eq_right h8] at h
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
        rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
  · cases signed
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
      rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
      rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      by_cases h16 : bw > 16#u32
      · rw [ite_eq_left h16] at h
        rcases ok_bind_elim h with ⟨is64, _, h⟩
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
        rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
      · rw [ite_eq_right h16] at h
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
        rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
  · rcases ok_bind_elim h with ⟨se, _, h⟩
    rcases ok_bind_elim h with ⟨e1, he1, h⟩
    rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
    rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩
  · rcases ok_bind_elim h with ⟨e1, he1, h⟩
    rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩
    rw [← h2, ← h3]; exact ⟨intern64_mono hr1, by rw [vec_push_ok he1]; simp⟩

private theorem ir_lower_load_a64_spec {a a1 : RSym64Arena} {w : magnetite_ir_v2.MemWidth}
    {signed : Bool} {dstTy : magnetite_ir_v2.IntTy} {addrSym id : Std.U32}
    {effs effs1 : alloc.vec.Vec RA64MachEffect}
    (hBnd : a1.nodes.val.length < 4294967296) (hEff : effs1.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_load_a64 a w signed dstTy addrSym effs = ok (id, a1, effs1)) :
    (liftSym64Arena a1, effs1.val.map liftA64MachEffect, id.val) =
      irLowerLoadA64 (liftSym64Arena a) (liftMemWidth w) signed (liftIntTy dstTy) addrSym.val (effs.val.map liftA64MachEffect) := by
  have hMono := ir_lower_load_a64_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_load_a64 at h
  unfold irLowerLoadA64
  rcases ok_bind_elim h with ⟨k, hk, h⟩
  have hkv : k.val = effs.val.length := by
    have hk' : k = UScalar.cast .U32 (alloc.vec.Vec.len effs) := (ok_inj hk).symm
    rw [hk']; exact usize_cast_u32_val (Nat.lt_of_le_of_lt hMono.2 hEff)
  cases w <;> simp only [liftMemWidth] at h ⊢
  · cases signed <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.true_and] at h ⊢
    · rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
      rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
      have hi := intern64_spec hBnd hr1
      simp only [liftSym64, hkv] at hi
      simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
      rw [← hi]
    · rcases intTy_bit_width_spec dstTy with ⟨bw, hbw, hbwv⟩
      rw [hbw, bind_ok] at h
      by_cases h8 : bw > 8#u32
      · have h8' : (liftIntTy dstTy).bitWidth > 8 := by rw [← hbwv]; exact (uscalar_lt_iff _ _).mp h8
        simp only [h8, h8', ↓reduceIte, decide_true] at h ⊢
        rw [intTy_is_64_spec, bind_ok] at h
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        by_cases h16 : bw = 16#u32
        · have h16' : ((liftIntTy dstTy).bitWidth == 16) = true := beq_iff_eq.mpr (by rw [← hbwv, h16]; rfl)
          simp only [h16, h16', ↓reduceIte] at h ⊢
          rcases ok_bind_pair_elim h with ⟨r2, a2', hr2, h⟩
          rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
          have hi := intern64_spec (Nat.lt_of_le_of_lt (mask_sym64_mono hr2) hBnd) hr1
          have hm := mask_sym64_spec hBnd hr2
          simp only [liftSym64, hkv] at hi
          simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
          rw [show liftSym64Arena a1' = (intern64 (liftSym64Arena a) (Sym64.eff effs.val.length)).1 from congrArg Prod.fst hi, show r1.val = (intern64 (liftSym64Arena a) (Sym64.eff effs.val.length)).2 from congrArg Prod.snd hi] at hm; rw [← hm]
        · have h16' : ((liftIntTy dstTy).bitWidth == 16) = false :=
            Bool.eq_false_iff.mpr (fun e => h16 (UScalar.eq_of_val_eq (by rw [hbwv]; exact beq_iff_eq.mp e)))
          simp only [h16, h16', Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
          have hi := intern64_spec hBnd hr1
          simp only [liftSym64, hkv] at hi
          simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
          rw [← hi]
      · have h8' : ¬((liftIntTy dstTy).bitWidth > 8) := fun e => h8 ((uscalar_lt_iff _ _).mpr (by rw [hbwv]; exact e))
        simp only [h8, h8', ↓reduceIte, decide_false, Bool.false_eq_true] at h ⊢
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
        have hi := intern64_spec hBnd hr1
        simp only [liftSym64, hkv] at hi
        simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
        rw [← hi]
  · cases signed <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.true_and] at h ⊢
    · rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
      rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
      have hi := intern64_spec hBnd hr1
      simp only [liftSym64, hkv] at hi
      simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
      rw [← hi]
    · rcases intTy_bit_width_spec dstTy with ⟨bw, hbw, hbwv⟩
      rw [hbw, bind_ok] at h
      by_cases h16 : bw > 16#u32
      · have h16' : (liftIntTy dstTy).bitWidth > 16 := by rw [← hbwv]; exact (uscalar_lt_iff _ _).mp h16
        simp only [h16, h16', ↓reduceIte, decide_true] at h ⊢
        rw [intTy_is_64_spec, bind_ok] at h
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
        have hi := intern64_spec hBnd hr1
        simp only [liftSym64, hkv] at hi
        simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
        rw [← hi]
      · have h16' : ¬((liftIntTy dstTy).bitWidth > 16) := fun e => h16 ((uscalar_lt_iff _ _).mpr (by rw [hbwv]; exact e))
        simp only [h16, h16', ↓reduceIte, decide_false, Bool.false_eq_true] at h ⊢
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
        rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
        have hi := intern64_spec hBnd hr1
        simp only [liftSym64, hkv] at hi
        simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
        rw [← hi]
  · have hse : (if signed then magnetite_ir_v2.IntTy.is_64 dstTy else ok false) = ok (signed && (liftIntTy dstTy).is64) := by
      cases signed <;> simp [intTy_is_64_spec]
    rw [hse, bind_ok] at h
    rcases ok_bind_elim h with ⟨e1, he1, h⟩
    rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
    rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
    have hi := intern64_spec hBnd hr1
    simp only [liftSym64, hkv] at hi
    simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
    rw [← hi]
  · rcases ok_bind_elim h with ⟨e1, he1, h⟩
    rcases ok_bind_pair_elim h with ⟨r1, a1', hr1, h⟩
    rcases Prod.mk.inj (ok_inj h) with ⟨h1, hp2⟩; rcases Prod.mk.inj hp2 with ⟨h2, h3⟩; subst h1 h2 h3
    have hi := intern64_spec hBnd hr1
    simp only [liftSym64, hkv] at hi
    simp only [vec_push_ok he1, List.map_append, List.map_cons, List.map_nil, liftA64MachEffect, liftMemWidth, List.length_map]
    rw [← hi]

private theorem gather_syms_loop_spec (valSym : Slice Std.U32) (valDef : Slice Bool)
    (args : Slice Std.U32) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U32) (ok1 : Bool) (i : Std.Usize)
      (outF : alloc.vec.Vec Std.U32) (okF : Bool),
      args.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms_loop valSym valDef args out ok1 i = ok (outF, okF) →
      (if ok1 then
         if okF then
           ∃ tail, gatherSyms (valSym.val.map (·.val)) valDef.val ((args.val.map (·.val)).drop i.val) = some tail ∧
             outF.val.map (·.val) = out.val.map (·.val) ++ tail
         else
           gatherSyms (valSym.val.map (·.val)) valDef.val ((args.val.map (·.val)).drop i.val) = none
       else okF = false) := by
  intro n
  induction n with
  | zero =>
      intro out ok1 i outF okF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.2.symm
      | true =>
          have hge : ¬(i < Slice.len args) := by
            show ¬(i.val < (Slice.len args).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf
          rw [← hcf] at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop
          rw [← hloop.1, ← hloop.2, List.drop_of_length_le (by simp; omega)]
          exact ⟨[], rfl, by simp⟩
  | succ k ih =>
      intro out ok1 i outF okF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.2.symm
      | true =>
          have hlt : i < Slice.len args := by
            show i.val < (Slice.len args).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨arg, harg, hcf⟩
          simp only [lift, bind_ok] at hcf
          have ⟨_, hga⟩ := slice_index_ok harg
          have hdrop : (args.val.map (·.val)).drop i.val = arg.val :: (args.val.map (·.val)).drop (i.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hga]; rfl
          have hav : (UScalar.cast .Usize arg).val = arg.val := u32_cast_usize_val arg
          rw [hdrop, gatherSyms]
          by_cases hge1 : UScalar.cast .Usize arg ≥ Slice.len valSym
          · simp only [hge1, ↓reduceIte] at hcf
            rcases ok_bind_pair_elim hcf with ⟨out1, ok2, ho1, hcf⟩
            rcases ok_bind_elim hcf with ⟨i4, hi4, hcf⟩
            simp only [ok.injEq, Prod.mk.injEq] at ho1
            rw [← ho1.1, ← ho1.2] at hcf
            rw [← ok_inj hcf] at hloop; dsimp only at hloop
            have hge1' : valSym.val.length ≤ arg.val := by
              have : (Slice.len valSym).val ≤ (UScalar.cast .Usize arg).val := hge1
              rw [slice_len_val, hav] at this; exact this
            have hStep := ih out false i4 outF okF (by have := uscalar_add_ok ‹i + 1#usize = ok i4›; have h1u : (1#usize).val = 1 := rfl; omega) hloop
            simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
            rw [hStep, List.getElem?_map, List.getElem?_eq_none hge1']; rfl
          · simp only [hge1, ↓reduceIte] at hcf
            by_cases hge2 : UScalar.cast .Usize arg ≥ Slice.len valDef
            · simp only [hge2, ↓reduceIte] at hcf
              rcases ok_bind_pair_elim hcf with ⟨out1, ok2, ho1, hcf⟩
              rcases ok_bind_elim hcf with ⟨i4, hi4, hcf⟩
              simp only [ok.injEq, Prod.mk.injEq] at ho1
              rw [← ho1.1, ← ho1.2] at hcf
              rw [← ok_inj hcf] at hloop; dsimp only at hloop
              have hge2' : valDef.val.length ≤ arg.val := by
                have : (Slice.len valDef).val ≤ (UScalar.cast .Usize arg).val := hge2
                rw [slice_len_val, hav] at this; exact this
              have hStep := ih out false i4 outF okF (by have := uscalar_add_ok ‹i + 1#usize = ok i4›; have h1u : (1#usize).val = 1 := rfl; omega) hloop
              simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
              rw [hStep, List.getElem?_eq_none hge2']
              cases (valSym.val.map (·.val))[arg.val]? <;> rfl
            · simp only [hge2, ↓reduceIte] at hcf
              rcases ok_bind_pair_elim hcf with ⟨out1, ok2, ho1, hcf⟩
              rcases ok_bind_elim hcf with ⟨i4, hi4, hcf⟩
              simp only [ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop
              rcases ok_bind_elim ho1 with ⟨b, hb, ho1⟩
              have ⟨_, hgd⟩ := slice_index_ok hb
              rw [hav] at hgd
              cases b with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ho1
                  rw [← ho1.1, ← ho1.2] at hloop
                  have hStep := ih out false i4 outF okF (by have := uscalar_add_ok hi4; have h1u : (1#usize).val = 1 := rfl; omega) hloop
                  simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
                  rw [hStep, hgd]; cases (valSym.val.map (·.val))[arg.val]? <;> rfl
              | true =>
                  simp only [↓reduceIte] at ho1
                  rcases ok_bind_elim ho1 with ⟨sv, hsv, ho1⟩
                  rcases ok_bind_elim ho1 with ⟨out2, hout2, ho1⟩
                  simp only [ok.injEq, Prod.mk.injEq] at ho1
                  rw [← ho1.1, ← ho1.2] at hloop
                  have ⟨_, hgs⟩ := slice_index_ok hsv
                  rw [hav] at hgs
                  have hi4v := uscalar_add_ok hi4
                  have hStep := ih out2 true i4 outF okF (by have h1u : (1#usize).val = 1 := rfl; omega) hloop
                  rw [hi4v] at hStep; simp only [↓reduceIte] at hStep ⊢
                  rw [List.getElem?_map, hgs, hgd]
                  cases okF with
                  | true =>
                      rcases hStep with ⟨tail, hTail, hEq⟩
                      have h1u : (1#usize).val = 1 := rfl; rw [h1u] at hTail
                      exact ⟨sv.val :: tail, by simp [hTail], by simp [hEq, vec_push_ok hout2, List.append_assoc]⟩
                  | false =>
                      have h1u : (1#usize).val = 1 := rfl
                      rw [h1u] at hStep; rw [hStep]; simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]

private theorem gather_syms_spec (valSym : Slice Std.U32) (valDef : Slice Bool)
    (args : Slice Std.U32) {o : Option (alloc.vec.Vec Std.U32)}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms valSym valDef args = ok o) :
    o.map (fun v => v.val.map (·.val)) =
      gatherSyms (valSym.val.map (·.val)) valDef.val (args.val.map (·.val)) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.gather_syms at h
  rcases ok_bind_pair_elim h with ⟨out, ok1, hloop, h⟩
  have hStep := gather_syms_loop_spec valSym valDef args args.val.length
    (alloc.vec.Vec.new Std.U32) true 0#usize out ok1
    (by change args.val.length - 0 = _; omega) hloop
  have hnil : (alloc.vec.Vec.new Std.U32).val = [] := rfl
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero, hnil] at hStep
  cases ok1 with
  | true =>
      have ho : o = some out := by
        change (if true = true then ok (some out) else ok none) = ok o at h
        rw [ite_eq_left rfl] at h; exact (ok_inj h).symm
      subst ho; rcases hStep with ⟨tail, hTail, hEq⟩
      simp [hTail, hEq]
  | false =>
      have ho : o = none := by
        change (if false = true then ok (some out) else ok none) = ok o at h
        rw [ite_eq_right (by decide)] at h; exact (ok_inj h).symm
      subst ho; exact hStep.symm

private theorem bind_ir_block_params_a64_at_mono {a a1 : RSym64Arena} {n : Std.Usize}
    {params : Slice Std.U32} {pi : Std.Usize} {st st1 : RIrLowerStateA64} {okB : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bind_ir_block_params_a64_at a n params pi st = ok (okB, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st.effects.val.length = st1.effects.val.length := by
  induction hk : params.val.length - pi.val generalizing a pi st with
  | zero =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bind_ir_block_params_a64_at at h
      have hge : pi ≥ Slice.len params := by
        show (Slice.len params).val ≤ pi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | succ k ih =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bind_ir_block_params_a64_at at h
      have hlt : ¬(pi ≥ Slice.len params) := by
        show ¬((Slice.len params).val ≤ pi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨pv, _, h⟩
      simp only [lift, bind_ok] at h
      by_cases h1 : UScalar.cast .Usize pv ≥ n
      · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : UScalar.cast .Usize pv ≥ alloc.vec.Vec.len st.val_sym
        · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : UScalar.cast .Usize pv ≥ alloc.vec.Vec.len st.val_def
          · simp only [h3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
          · simp only [h3, ↓reduceIte] at h
            rcases ok_bind_pair_elim h with ⟨id, am, hm, h⟩
            rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
            rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
            rcases ok_bind_elim h with ⟨pi1, hpi1, h⟩
            have hSub := ih (a := am) (pi := pi1) (st := _) h (by have := uscalar_add_ok hpi1; have h1u : (1#usize).val = 1 := rfl; omega)
            exact ⟨Nat.le_trans (intern64_mono hm) hSub.1, hSub.2⟩

private theorem bind_ir_block_params_a64_at_spec {a a1 : RSym64Arena} {n : Std.Usize}
    {params : Slice Std.U32} {pi : Std.Usize} {st st1 : RIrLowerStateA64}
    (hBnd : a1.nodes.val.length < 4294967296) (hPBnd : params.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bind_ir_block_params_a64_at a n params pi st = ok (true, a1, st1)) :
    bindIrBlockParamsA64 n.val (liftSym64Arena a) ((params.val.map (·.val)).drop pi.val) pi.val (liftIrLowerStateA64 st) =
      some (liftSym64Arena a1, liftIrLowerStateA64 st1) := by
  induction k : params.val.length - pi.val generalizing a pi st with
  | zero =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bind_ir_block_params_a64_at at h
      have hge : pi ≥ Slice.len params := by
        show (Slice.len params).val ≤ pi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, ← h.2.2, List.drop_of_length_le (by simp; omega)]; rfl
  | succ k ih =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bind_ir_block_params_a64_at at h
      have hlt : ¬(pi ≥ Slice.len params) := by
        show ¬((Slice.len params).val ≤ pi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨pv, hpv, h⟩
      simp only [lift, bind_ok] at h
      have ⟨hpiLt, hgp⟩ := slice_index_ok hpv
      have hdrop : (params.val.map (·.val)).drop pi.val = pv.val :: (params.val.map (·.val)).drop (pi.val + 1) := by
        apply list_drop_cons; rw [List.getElem?_map, hgp]; rfl
      have hpvv : (UScalar.cast .Usize pv).val = pv.val := u32_cast_usize_val pv
      by_cases h1 : UScalar.cast .Usize pv ≥ n
      · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : UScalar.cast .Usize pv ≥ alloc.vec.Vec.len st.val_sym
        · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : UScalar.cast .Usize pv ≥ alloc.vec.Vec.len st.val_def
          · simp only [h3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          · simp only [h3, ↓reduceIte] at h
            rcases ok_bind_pair_elim h with ⟨id, am, hm, h⟩
            rcases ok_bind_pair_elim h with ⟨_, backS, hbmS, h⟩
            rcases ok_bind_pair_elim h with ⟨_, backD, hbmD, h⟩
            rcases ok_bind_elim h with ⟨pi1, hpi1, h⟩
            have hSubMono := bind_ir_block_params_a64_at_mono h
            have hpi32v : (UScalar.cast .U32 pi).val = pi.val :=
              usize_cast_u32_val (Nat.lt_trans hpiLt hPBnd)
            have hi := intern64_spec (Nat.lt_of_le_of_lt hSubMono.1 hBnd) hm
            simp only [liftSym64, hpi32v] at hi
            have hcond : (pv.val < n.val ∧ pv.val < st.val_sym.val.length) ∧ pv.val < st.val_def.val.length := by
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · have : ¬(n.val ≤ (UScalar.cast .Usize pv).val) := h1; omega
              · have : ¬((alloc.vec.Vec.len st.val_sym).val ≤ (UScalar.cast .Usize pv).val) := h2; rw [vec_len_val] at this; omega
              · have : ¬((alloc.vec.Vec.len st.val_def).val ≤ (UScalar.cast .Usize pv).val) := h3; rw [vec_len_val] at this; omega
            rw [hdrop, bindIrBlockParamsA64]
            simp only [liftIrLowerStateA64, hcond, decide_true]
            rw [← hi]; dsimp only
            have hpi1v := uscalar_add_ok hpi1
            have hS := (vec_index_mut_ok hbmS).2.2 id
            have hD := (vec_index_mut_ok hbmD).2.2 true
            have hRec := ih (a := am) (pi := pi1) (st := _) h (by have h1u : (1#usize).val = 1 := rfl; omega)
            have h1u : (1#usize).val = 1 := rfl
            rw [hpi1v, h1u] at hRec
            have hlen : pv.val < (u32sToNatList st.val_sym.val).length := by
              rw [u32sToNatList, List.length_map]; exact hcond.1.2
            simp only [liftIrLowerStateA64, hS, hD, hpvv, u32sToNatList, List.map_set, List.length_map,
              hcond, decide_true, Bool.and_self, ↓reduceIte] at hRec ⊢
            exact hRec


private theorem if_ok_false_elim {α : Type} {c : Prop} [Decidable c] {a b : α}
    {t : Result (Bool × α)} (h : (if c then ok (false, a) else t) = ok (true, b)) :
    ¬c ∧ t = ok (true, b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem if_ok_mono_elim {α β : Type} {c : Prop} [Decidable c] {a a1 : α} {s s1 : β}
    {okB : Bool} {t : Result (Bool × α × β)}
    (h : (if c then ok (false, a, s) else t) = ok (okB, a1, s1)) :
    (a = a1 ∧ s = s1) ∨ (¬c ∧ t = ok (okB, a1, s1)) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1, h.2.2⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

local macro "split_ifs_mono " h:ident : tactic =>
  `(tactic| repeat (first
    | (rcases if_ok_mono_elim $h:ident with ⟨ha, hs⟩ | ⟨_, $h:ident⟩;
       · rw [← ha, ← hs]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)))

local macro "split_ifs_false " h:ident : tactic =>
  `(tactic| repeat (rcases if_ok_false_elim $h:ident with ⟨_, $h:ident⟩))

private theorem ir_lower_one_instr_a64_mono {a a1 : RSym64Arena} {m : RModuleV2} {n : Std.Usize}
    {instr : RInstrV2} {st st1 : RIrLowerStateA64} {okB : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_one_instr_a64 a m n instr st = ok (okB, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st.effects.val.length ≤ st1.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_one_instr_a64 at h
  cases instr <;> simp only [lift, bind_ok] at h
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨_, _, h⟩
    rcases ok_bind_pair_elim h with ⟨_, am, hm, h⟩
    rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
    rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
    have h' := Prod.mk.inj (ok_inj h); have h'' := Prod.mk.inj h'.2; rw [← h''.1, ← h''.2]
    exact ⟨c64_mono hm, Nat.le_refl _⟩
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨bd, _, h⟩
    cases bd
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨_, _, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      have h' := Prod.mk.inj (ok_inj h); have h'' := Prod.mk.inj h'.2; rw [← h''.1, ← h''.2]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨bl, _, h⟩
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨br, _, h⟩
      cases br
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [↓reduceIte] at h
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_pair_elim h with ⟨_, am, hm, h⟩
        rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
        rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
        have h' := Prod.mk.inj (ok_inj h); have h'' := Prod.mk.inj h'.2; rw [← h''.1, ← h''.2]
        exact ⟨lower_binop_sym_a64_mono hm, Nat.le_refl _⟩
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨bs, _, h⟩
    cases bs
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨_, _, h⟩
      rcases ok_bind_pair_elim h with ⟨_, am, hm, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      have h' := Prod.mk.inj (ok_inj h); have h'' := Prod.mk.inj h'.2; rw [← h''.1, ← h''.2]
      exact ⟨lower_cast_sym_a64_mono hm, Nat.le_refl _⟩
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨ba, _, h⟩
    cases ba
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨_, _, h⟩
      rcases ok_bind_triple_elim h with ⟨_, am, e1, hld, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      have h' := Prod.mk.inj (ok_inj h); have h'' := Prod.mk.inj h'.2; rw [← h''.1, ← h''.2]
      exact ir_lower_load_a64_mono hld
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨ba, _, h⟩
    cases ba
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bv, _, h⟩
      cases bv
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [↓reduceIte] at h
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
        exact ⟨Nat.le_refl _, by rw [vec_push_ok he1]; simp⟩
  · split_ifs_mono h
    rcases ok_bind_elim h with ⟨o, _, h⟩
    cases o
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_pair_elim h with ⟨_, am, hm, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
      have h' := Prod.mk.inj (ok_inj h); have h'' := Prod.mk.inj h'.2; rw [← h''.1, ← h''.2]
      exact ⟨intern64_mono hm, by rw [vec_push_ok he1]; simp⟩

private theorem ir_lower_one_instr_a64_spec {a a1 : RSym64Arena} {m : RModuleV2} {n : Std.Usize}
    {instr : RInstrV2} {st st1 : RIrLowerStateA64}
    (hBnd : a1.nodes.val.length < 4294967296) (hEff : st1.effects.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_one_instr_a64 a m n instr st = ok (true, a1, st1)) :
    irLowerOneInstrA64 (liftModuleV2 m) n.val (liftSym64Arena a) (liftInstrV2 instr) (liftIrLowerStateA64 st) =
      some (liftSym64Arena a1, liftIrLowerStateA64 st1) := by
  have hMono := ir_lower_one_instr_a64_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_one_instr_a64 at h
  unfold irLowerOneInstrA64
  cases instr <;> simp only [lift, bind_ok, liftInstrV2] at h ⊢
  · rename_i dst ty val
    have hdv := u32_cast_usize_val dst
    by_cases h1 : UScalar.cast .Usize dst ≥ n
    · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : UScalar.cast .Usize dst ≥ alloc.vec.Vec.len st.val_sym
      · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : UScalar.cast .Usize dst ≥ alloc.vec.Vec.len st.val_def
        · simp only [h3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
        · simp only [h3, ↓reduceIte] at h
          rcases mask_val_spec ty val with ⟨mv, hmv, hmveq⟩
          rw [hmv, bind_ok] at h
          rcases ok_bind_pair_elim h with ⟨id, am, hm, h⟩
          rcases ok_bind_pair_elim h with ⟨_, bS, hbS, h⟩
          rcases ok_bind_pair_elim h with ⟨_, bD, hbD, h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h
          have hi := c64_spec (by rw [h.2.1]; exact hBnd) hm
          rw [hmveq] at hi
          rw [← h.2.1, ← h.2.2]
          have hcond : (dst.val < n.val ∧ dst.val < st.val_sym.val.length) ∧ dst.val < st.val_def.val.length := by
            have h1' : (UScalar.cast .Usize dst).val < n.val := Nat.lt_of_not_ge h1
            have h2' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h2
            have h3' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h3
            rw [vec_len_val] at h2' h3'; omega
          simp only [liftIrLowerStateA64, List.length_map, hcond, decide_true, Bool.and_self, ↓reduceIte, u32sToNatList]
          have h1s := congrArg Prod.fst hi; have h2s := congrArg Prod.snd hi
          rw [← h1s, ← h2s, (vec_index_mut_ok hbS).2.2 id, (vec_index_mut_ok hbD).2.2 true, hdv, List.map_set]
  · rename_i dst src
    have hdv := u32_cast_usize_val dst; have hsv := u32_cast_usize_val src
    by_cases h1 : UScalar.cast .Usize dst ≥ n
    · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : UScalar.cast .Usize src ≥ n
      · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : UScalar.cast .Usize dst ≥ alloc.vec.Vec.len st.val_sym
        · simp only [h3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : UScalar.cast .Usize src ≥ alloc.vec.Vec.len st.val_sym
          · simp only [h4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : UScalar.cast .Usize dst ≥ alloc.vec.Vec.len st.val_def
            · simp only [h5, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : UScalar.cast .Usize src ≥ alloc.vec.Vec.len st.val_def
              · simp only [h6, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
              · simp only [h6, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨bd, hbd, h⟩
                cases bd with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                | true =>
                    simp only [↓reduceIte] at h
                    rcases ok_bind_elim h with ⟨sv, hvs, h⟩
                    rcases ok_bind_pair_elim h with ⟨_, bS, hbS, h⟩
                    rcases ok_bind_pair_elim h with ⟨_, bD, hbD, h⟩
                    simp only [ok.injEq, Prod.mk.injEq] at h
                    rw [← h.2.1, ← h.2.2]
                    have hcond : ((((dst.val < n.val ∧ src.val < n.val) ∧ dst.val < st.val_sym.val.length) ∧
                        src.val < st.val_sym.val.length) ∧ dst.val < st.val_def.val.length) ∧
                        src.val < st.val_def.val.length := by
                      have h1' : (UScalar.cast .Usize dst).val < n.val := Nat.lt_of_not_ge h1
                      have h2' : (UScalar.cast .Usize src).val < n.val := Nat.lt_of_not_ge h2
                      have h3' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h3
                      have h4' : (UScalar.cast .Usize src).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h4
                      have h5' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h5
                      have h6' : (UScalar.cast .Usize src).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h6
                      rw [vec_len_val] at h3' h4' h5' h6'; omega
                    simp only [liftIrLowerStateA64, List.length_map, hcond, decide_true, Bool.and_self, ↓reduceIte, u32sToNatList]
                    have hgd := (vec_index_ok hbd).2; have hgs := (vec_index_ok hvs).2
                    rw [hsv] at hgd hgs
                    simp only [List.getElem?_map, hgd, hgs, (vec_index_mut_ok hbS).2.2 sv, (vec_index_mut_ok hbD).2.2 true, hdv, List.map_set, Option.map_some]
  · rename_i dst op opTy lhs rhs
    have hdv := u32_cast_usize_val dst; have hlv := u32_cast_usize_val lhs; have hrv := u32_cast_usize_val rhs
    rcases if_ok_false_elim h with ⟨h1, h⟩; rcases if_ok_false_elim h with ⟨h2, h⟩
    rcases if_ok_false_elim h with ⟨h3, h⟩; rcases if_ok_false_elim h with ⟨h4, h⟩
    rcases if_ok_false_elim h with ⟨h5, h⟩; rcases if_ok_false_elim h with ⟨h6, h⟩
    rcases if_ok_false_elim h with ⟨h7, h⟩; rcases if_ok_false_elim h with ⟨h8, h⟩
    rcases if_ok_false_elim h with ⟨h9, h⟩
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
            rcases ok_bind_elim h with ⟨lv, hlv', h⟩
            rcases ok_bind_elim h with ⟨rv, hrv', h⟩
            rcases ok_bind_pair_elim h with ⟨id, am, hm, h⟩
            rcases ok_bind_pair_elim h with ⟨_, bS, hbS, h⟩
            rcases ok_bind_pair_elim h with ⟨_, bD, hbD, h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h
            have hb := lower_binop_sym_a64_spec (by rw [h.2.1]; exact hBnd) hm
            have h1' : (UScalar.cast .Usize dst).val < n.val := Nat.lt_of_not_ge h1
            have h2' : (UScalar.cast .Usize lhs).val < n.val := Nat.lt_of_not_ge h2
            have h3' : (UScalar.cast .Usize rhs).val < n.val := Nat.lt_of_not_ge h3
            have h4' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h4
            have h5' : (UScalar.cast .Usize lhs).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h5
            have h6' : (UScalar.cast .Usize rhs).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h6
            have h7' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h7
            have h8' : (UScalar.cast .Usize lhs).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h8
            have h9' : (UScalar.cast .Usize rhs).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h9
            rw [vec_len_val] at h4' h5' h6' h7' h8' h9'
            have hgl := (vec_index_ok hbl).2; have hgr := (vec_index_ok hbr).2
            have hglv := (vec_index_ok hlv').2; have hgrv := (vec_index_ok hrv').2
            rw [hlv] at hgl hglv; rw [hrv] at hgr hgrv
            have hcond : dst.val < n.val ∧ lhs.val < n.val ∧ rhs.val < n.val ∧
                dst.val < st.val_sym.val.length ∧ lhs.val < st.val_sym.val.length ∧ rhs.val < st.val_sym.val.length ∧
                dst.val < st.val_def.val.length ∧ lhs.val < st.val_def.val.length ∧ rhs.val < st.val_def.val.length := by
              omega
            rw [← h.2.1, ← h.2.2]
            simp only [liftIrLowerStateA64, u32sToNatList, List.length_map, hcond, decide_true, Bool.and_self, ↓reduceIte,
              List.getElem?_map, hgl, hgr, hglv, hgrv, Option.map_some, ← hb,
              (vec_index_mut_ok hbS).2.2 id, (vec_index_mut_ok hbD).2.2 true, hdv, List.map_set]
  · rename_i dst op srcTy dstTy src
    have hdv := u32_cast_usize_val dst; have hsv := u32_cast_usize_val src
    rcases if_ok_false_elim h with ⟨h1, h⟩; rcases if_ok_false_elim h with ⟨h2, h⟩
    rcases if_ok_false_elim h with ⟨h3, h⟩; rcases if_ok_false_elim h with ⟨h4, h⟩
    rcases if_ok_false_elim h with ⟨h5, h⟩; rcases if_ok_false_elim h with ⟨h6, h⟩
    rcases ok_bind_elim h with ⟨bs, hbs, h⟩
    cases bs with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
    | true =>
        simp only [↓reduceIte] at h
        rcases ok_bind_elim h with ⟨sv, hsv', h⟩
        rcases ok_bind_pair_elim h with ⟨id, am, hm, h⟩
        rcases ok_bind_pair_elim h with ⟨_, bS, hbS, h⟩
        rcases ok_bind_pair_elim h with ⟨_, bD, hbD, h⟩
        simp only [ok.injEq, Prod.mk.injEq] at h
        have hc := lower_cast_sym_a64_spec (by rw [h.2.1]; exact hBnd) hm
        have h1' : (UScalar.cast .Usize dst).val < n.val := Nat.lt_of_not_ge h1
        have h2' : (UScalar.cast .Usize src).val < n.val := Nat.lt_of_not_ge h2
        have h3' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h3
        have h4' : (UScalar.cast .Usize src).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h4
        have h5' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h5
        have h6' : (UScalar.cast .Usize src).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h6
        rw [vec_len_val] at h3' h4' h5' h6'
        have hgs := (vec_index_ok hbs).2; have hgsv := (vec_index_ok hsv').2
        rw [hsv] at hgs hgsv
        have hcond : dst.val < n.val ∧ src.val < n.val ∧ dst.val < st.val_sym.val.length ∧
            src.val < st.val_sym.val.length ∧ dst.val < st.val_def.val.length ∧ src.val < st.val_def.val.length := by
          omega
        rw [← h.2.1, ← h.2.2]
        simp only [liftIrLowerStateA64, u32sToNatList, List.length_map, hcond, decide_true, Bool.and_self, ↓reduceIte,
          List.getElem?_map, hgs, hgsv, Option.map_some, ← hc,
          (vec_index_mut_ok hbS).2.2 id, (vec_index_mut_ok hbD).2.2 true, hdv, List.map_set]
  · rename_i dst width signed dstTy addr
    have hdv := u32_cast_usize_val dst; have hav := u32_cast_usize_val addr
    rcases if_ok_false_elim h with ⟨h1, h⟩; rcases if_ok_false_elim h with ⟨h2, h⟩
    rcases if_ok_false_elim h with ⟨h3, h⟩; rcases if_ok_false_elim h with ⟨h4, h⟩
    rcases if_ok_false_elim h with ⟨h5, h⟩; rcases if_ok_false_elim h with ⟨h6, h⟩
    rcases ok_bind_elim h with ⟨ba, hba, h⟩
    cases ba with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
    | true =>
        simp only [↓reduceIte] at h
        rcases ok_bind_elim h with ⟨av, hav', h⟩
        rcases ok_bind_triple_elim h with ⟨id, am, e1, hld, h⟩
        rcases ok_bind_pair_elim h with ⟨_, bS, hbS, h⟩
        rcases ok_bind_pair_elim h with ⟨_, bD, hbD, h⟩
        simp only [ok.injEq, Prod.mk.injEq] at h
        have hl := ir_lower_load_a64_spec (by rw [h.2.1]; exact hBnd) (by rw [← h.2.2] at hEff; exact hEff) hld
        have h1' : (UScalar.cast .Usize dst).val < n.val := Nat.lt_of_not_ge h1
        have h2' : (UScalar.cast .Usize addr).val < n.val := Nat.lt_of_not_ge h2
        have h3' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h3
        have h4' : (UScalar.cast .Usize addr).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h4
        have h5' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h5
        have h6' : (UScalar.cast .Usize addr).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h6
        rw [vec_len_val] at h3' h4' h5' h6'
        have hga := (vec_index_ok hba).2; have hgav := (vec_index_ok hav').2
        rw [hav] at hga hgav
        have hcond : dst.val < n.val ∧ addr.val < n.val ∧ dst.val < st.val_sym.val.length ∧
            addr.val < st.val_sym.val.length ∧ dst.val < st.val_def.val.length ∧ addr.val < st.val_def.val.length := by
          omega
        rw [← h.2.1, ← h.2.2]
        simp only [liftIrLowerStateA64, u32sToNatList, List.length_map, hcond, decide_true, Bool.and_self, ↓reduceIte,
          List.getElem?_map, hga, hgav, Option.map_some, ← hl,
          (vec_index_mut_ok hbS).2.2 id, (vec_index_mut_ok hbD).2.2 true, hdv, List.map_set]
  · rename_i width addr val
    have hav := u32_cast_usize_val addr; have hvv := u32_cast_usize_val val
    rcases if_ok_false_elim h with ⟨h1, h⟩; rcases if_ok_false_elim h with ⟨h2, h⟩
    rcases if_ok_false_elim h with ⟨h3, h⟩; rcases if_ok_false_elim h with ⟨h4, h⟩
    rcases if_ok_false_elim h with ⟨h5, h⟩; rcases if_ok_false_elim h with ⟨h6, h⟩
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
            rcases ok_bind_elim h with ⟨av, hav', h⟩
            rcases ok_bind_elim h with ⟨vv, hvv', h⟩
            rcases ok_bind_elim h with ⟨e1, he1, h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h
            rw [← h.2.1, ← h.2.2]
            have h1' : (UScalar.cast .Usize addr).val < n.val := Nat.lt_of_not_ge h1
            have h2' : (UScalar.cast .Usize val).val < n.val := Nat.lt_of_not_ge h2
            have h3' : (UScalar.cast .Usize addr).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h3
            have h4' : (UScalar.cast .Usize val).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h4
            have h5' : (UScalar.cast .Usize addr).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h5
            have h6' : (UScalar.cast .Usize val).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h6
            rw [vec_len_val] at h3' h4' h5' h6'
            have hga := (vec_index_ok hba).2; have hgb := (vec_index_ok hbv).2
            have hgav := (vec_index_ok hav').2; have hgvv := (vec_index_ok hvv').2
            rw [hav] at hga hgav; rw [hvv] at hgb hgvv
            have hcond : (((addr.val < n.val ∧ val.val < n.val) ∧ addr.val < st.val_sym.val.length) ∧
                val.val < st.val_sym.val.length) ∧ addr.val < st.val_def.val.length ∧ val.val < st.val_def.val.length := by
              refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, by omega⟩
            simp only [liftIrLowerStateA64, u32sToNatList, List.length_map, hcond, decide_true, Bool.and_self, ↓reduceIte,
              List.getElem?_map, hga, hgb, hgav, hgvv, Option.map_some, vec_push_ok he1, liftA64MachEffect,
              List.map_append, List.map_cons, List.map_nil]
  · rename_i dst callee args
    have hdv := u32_cast_usize_val dst; have hcv := u32_cast_usize_val callee
    rcases if_ok_false_elim h with ⟨h1, h⟩; rcases if_ok_false_elim h with ⟨h2, h⟩
    rcases if_ok_false_elim h with ⟨h3, h⟩; rcases if_ok_false_elim h with ⟨h4, h⟩
    simp only [vec_deref_eq] at h
    rcases ok_bind_elim h with ⟨o, ho, h⟩
    cases o with
    | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
    | some cargs =>
        rcases ok_bind_elim h with ⟨e1, he1, h⟩
        rcases ok_bind_pair_elim h with ⟨id, am, hm, h⟩
        rcases ok_bind_pair_elim h with ⟨_, bS, hbS, h⟩
        rcases ok_bind_pair_elim h with ⟨_, bD, hbD, h⟩
        simp only [ok.injEq, Prod.mk.injEq] at h
        rw [← h.2.1, ← h.2.2]
        simp only [] at *
        have hg := gather_syms_spec st.val_sym.slice st.val_def.slice args.slice ho
        simp only [vec_slice_val] at hg
        have hkv : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length :=
          usize_cast_u32_val (Nat.lt_of_le_of_lt hMono.2 hEff)
        have hi := intern64_spec (by rw [h.2.1]; exact hBnd) hm
        have h1' : (UScalar.cast .Usize dst).val < n.val := Nat.lt_of_not_ge h1
        have h2' : (UScalar.cast .Usize callee).val < (alloc.vec.Vec.len m.functions).val := Nat.lt_of_not_ge h2
        have h3' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_sym).val := Nat.lt_of_not_ge h3
        have h4' : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len st.val_def).val := Nat.lt_of_not_ge h4
        rw [vec_len_val] at h2' h3' h4'
        have hcond : dst.val < n.val ∧ callee.val < m.functions.val.length ∧
            dst.val < st.val_sym.val.length ∧ dst.val < st.val_def.val.length := by
          omega
        simp only [liftSym64, hkv] at hi
        simp [liftModuleV2, liftIrLowerStateA64, u32sToNatList, hcond, ← hg, ← hi, vec_push_ok he1, liftA64MachEffect,
          (vec_index_mut_ok hbS).2.2 id, (vec_index_mut_ok hbD).2.2 true, hdv, List.map_set]

private theorem ir_lower_instrs_a64_at_mono {a a1 : RSym64Arena} {m : RModuleV2} {n : Std.Usize}
    {instrs : Slice RInstrV2} {ii : Std.Usize} {st st1 : RIrLowerStateA64} {okB : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_instrs_a64_at a m n instrs ii st = ok (okB, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st.effects.val.length ≤ st1.effects.val.length := by
  induction k : instrs.val.length - ii.val generalizing a ii st with
  | zero =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_instrs_a64_at at h
      have hge : ii ≥ Slice.len instrs := by
        show (Slice.len instrs).val ≤ ii.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_instrs_a64_at at h
      have hlt : ¬(ii ≥ Slice.len instrs) := by
        show ¬((Slice.len instrs).val ≤ ii.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨iv, _, h⟩
      rcases ok_bind_triple_elim h with ⟨b, am, stm, hb, h⟩;       have hm := ir_lower_one_instr_a64_mono hb
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rw [← h.2.1, ← h.2.2]; exact hm
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨ii1, hii1, h⟩
          have hr := ih (a := am) (ii := ii1) (st := stm) h (by have := uscalar_add_ok hii1; have h1u : (1#usize).val = 1 := rfl; omega)
          exact ⟨Nat.le_trans hm.1 hr.1, Nat.le_trans hm.2 hr.2⟩

private theorem ir_lower_instrs_a64_at_spec {a a1 : RSym64Arena} {m : RModuleV2} {n : Std.Usize}
    {instrs : Slice RInstrV2} {ii : Std.Usize} {st st1 : RIrLowerStateA64}
    (hBnd : a1.nodes.val.length < 4294967296) (hEff : st1.effects.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_instrs_a64_at a m n instrs ii st = ok (true, a1, st1)) :
    irLowerInstrsA64 (liftModuleV2 m) n.val (liftSym64Arena a) ((instrs.val.map liftInstrV2).drop ii.val) (liftIrLowerStateA64 st) =
      some (liftSym64Arena a1, liftIrLowerStateA64 st1) := by
  induction k : instrs.val.length - ii.val generalizing a ii st with
  | zero =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_instrs_a64_at at h
      have hge : ii ≥ Slice.len instrs := by
        show (Slice.len instrs).val ≤ ii.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, ← h.2.2, List.drop_of_length_le (by simp; omega)]; rfl
  | succ k ih =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.ir_lower_instrs_a64_at at h
      have hlt : ¬(ii ≥ Slice.len instrs) := by
        show ¬((Slice.len instrs).val ≤ ii.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨iv, hiv, h⟩
      rcases ok_bind_triple_elim h with ⟨b, am, stm, hb, h⟩;       cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨ii1, hii1, h⟩
          have hrMono := ir_lower_instrs_a64_at_mono h
          have h1 := ir_lower_one_instr_a64_spec (Nat.lt_of_le_of_lt hrMono.1 hBnd) (Nat.lt_of_le_of_lt hrMono.2 hEff) hb
          have ⟨_, hgi⟩ := slice_index_ok hiv
          have hdrop : (instrs.val.map liftInstrV2).drop ii.val =
              liftInstrV2 iv :: (instrs.val.map liftInstrV2).drop (ii.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hgi]; rfl
          rw [hdrop, irLowerInstrsA64, h1]
          have h2 := ih (a := am) (ii := ii1) (st := stm) h (by have := uscalar_add_ok hii1; have h1u : (1#usize).val = 1 := rfl; omega)
          rwa [uscalar_add_ok hii1] at h2

private theorem lower_ir_block_sym_a64_mono {a a1 : RSym64Arena} {m : RModuleV2}
    {f : RFunctionV2} {block : RBlockV2} {o : Option RIrBlockSym}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_ir_block_sym_a64 a m f block = ok (o, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_ir_block_sym_a64 at h
  rcases ok_bind_elim h with ⟨v0, _, h⟩
  rcases ok_bind_elim h with ⟨v1, _, h⟩
  rcases ok_bind_triple_elim h with ⟨b, am, stm, hb, h⟩;   have hm1 := (bind_ir_block_params_a64_at_mono hb).1
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hm1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_triple_elim h with ⟨b1, am2, stm2, hb1, h⟩;       have hm2 := (ir_lower_instrs_a64_at_mono hb1).1
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact Nat.le_trans hm1 hm2
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_pair_elim h with ⟨z, az, hz, h⟩
          have hm3 := c64_mono hz
          cases block.term
          all_goals repeat (first
            | (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact Nat.le_trans hm1 (Nat.le_trans hm2 hm3))
            | split at h
            | (rcases ok_bind_elim h with ⟨_, _, h⟩))

private theorem lower_ir_block_sym_a64_spec {a a1 : RSym64Arena} {m : RModuleV2}
    {f : RFunctionV2} {block : RBlockV2} {irSym : RIrBlockSym}
    (hBnd : a1.nodes.val.length < 4294967296) (hPBnd : block.params.val.length < 4294967296)
    (hEff : irSym.effects.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_ir_block_sym_a64 a m f block = ok (some irSym, a1)) :
    lowerIrBlockSymA64 (liftSym64Arena a) (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 block) =
      some (liftSym64Arena a1, liftIrBlockSym irSym) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.lower_ir_block_sym_a64 at h
  unfold lowerIrBlockSymA64
  rcases ok_bind_elim h with ⟨v0, hv0, h⟩
  rcases ok_bind_elim h with ⟨v1, hv1, h⟩
  rw [vec_deref_eq] at h
  rcases ok_bind_triple_elim h with ⟨b, am, stm, hb, h⟩;   cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      rw [vec_deref_eq] at h
      rcases ok_bind_triple_elim h with ⟨b1, am2, stm2, hb1, h⟩;       cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_pair_elim h with ⟨z, az, hz, h⟩
          have hTailEff : stm2.effects.val.length = irSym.effects.val.length := by
            cases block.term
            all_goals repeat (first
              | (simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rw [← h.1])
              | (simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
              | split at h
              | (rcases ok_bind_elim h with ⟨_, _, h⟩))
          have hTailMono : az.nodes.val.length = a1.nodes.val.length := by
            cases block.term
            all_goals repeat (first
              | (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2])
              | split at h
              | (rcases ok_bind_elim h with ⟨_, _, h⟩))
          have h3 := c64_spec (by omega) hz
          have h2 := ir_lower_instrs_a64_at_spec
            (Nat.lt_of_le_of_lt (c64_mono hz) (by omega)) (by omega) hb1
          have h1 := bind_ir_block_params_a64_at_spec
            (Nat.lt_of_le_of_lt (Nat.le_trans (ir_lower_instrs_a64_at_mono hb1).1 (c64_mono hz)) (by omega))
            hPBnd hb
          have h0u : (0#usize).val = 0 := rfl
          simp only [vec_slice_val, h0u, List.drop_zero] at h1 h2
          simp only [liftFunctionV2, liftBlockV2, List.length_map]
          have hst0 : liftIrLowerStateA64 { val_sym := v0, val_def := v1, effects := alloc.vec.Vec.new RA64MachEffect } =
              { valSym := List.replicate f.value_types.val.length 0, valDef := List.replicate f.value_types.val.length false, effects := [] } := by
            simp only [liftIrLowerStateA64, u32sToNatList, vec_from_elem_ok rfl hv0, vec_from_elem_ok rfl hv1, vec_len_val, List.map_replicate]; rfl
          rw [hst0] at h1
          have hn : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := vec_len_val _
          rw [hn] at h1 h2
          unfold liftSym64Arena at h1 h2 h3 ⊢
          unfold u32sToNatList
          rw [h1]; dsimp only; rw [h2]; dsimp only
          have h3' : (az.nodes.val.map liftSym64, z.val) = c64 (am2.nodes.val.map liftSym64) 0 := h3
          rw [← h3']; dsimp only
          cases hterm : block.term <;> simp only [hterm, liftTermV2] at h ⊢
          · rename_i target args
            simp only [vec_deref_eq] at h
            rcases ok_bind_elim h with ⟨o, ho, h⟩
            cases o with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            | some v2 =>
                simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                have hg := gather_syms_spec stm2.val_sym.slice stm2.val_def.slice args.slice ho
                simp only [vec_slice_val] at hg
                rw [← h.1, ← h.2]; simp only [liftIrLowerStateA64, u32sToNatList, ← hg, liftIrBlockSym]; rfl
          · rename_i cond thenT thenA elseT elseA
            simp only [lift, bind_ok] at h
            have hcv := u32_cast_usize_val cond
            by_cases hge : UScalar.cast .Usize cond ≥ alloc.vec.Vec.len f.value_types
            · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
            · simp only [hge, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨b2, hb2, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
              | true =>
                  simp only [↓reduceIte, vec_deref_eq] at h
                  rcases ok_bind_elim h with ⟨o1, ho1, h⟩
                  cases o1 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                  | some v2 =>
                      rcases ok_bind_elim h with ⟨o2, ho2, h⟩
                      cases o2 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                      | some v3 =>
                          rcases ok_bind_elim h with ⟨cv, hcv', h⟩
                          simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                          rw [← h.1, ← h.2]
                          have hclt : cond.val < f.value_types.val.length := by
                            have hge' : (UScalar.cast .Usize cond).val < (alloc.vec.Vec.len f.value_types).val := Nat.lt_of_not_ge hge
                            rw [vec_len_val, hcv] at hge'; exact hge'
                          have hgd := (vec_index_ok hb2).2; have hgs := (vec_index_ok hcv').2
                          rw [hcv] at hgd hgs
                          have hg1 := gather_syms_spec stm2.val_sym.slice stm2.val_def.slice thenA.slice ho1
                          have hg2 := gather_syms_spec stm2.val_sym.slice stm2.val_def.slice elseA.slice ho2
                          simp only [vec_slice_val] at hg1 hg2
                          simp [liftIrLowerStateA64, u32sToNatList, hclt, List.getElem?_map, hgd, hgs, ← hg1, ← hg2, liftIrBlockSym]
          · rename_i val
            simp only [lift, bind_ok] at h
            have hvv := u32_cast_usize_val val
            by_cases hge : UScalar.cast .Usize val ≥ alloc.vec.Vec.len f.value_types
            · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
            · simp only [hge, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨b2, hb2, h⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨rv, hrv', h⟩
                  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                  rw [← h.1, ← h.2]
                  have hvlt : val.val < f.value_types.val.length := by
                    have hge' : (UScalar.cast .Usize val).val < (alloc.vec.Vec.len f.value_types).val := Nat.lt_of_not_ge hge
                    rw [vec_len_val, hvv] at hge'; exact hge'
                  have hgd := (vec_index_ok hb2).2; have hgs := (vec_index_ok hrv').2
                  rw [hvv] at hgd hgs
                  simp [liftIrLowerStateA64, u32sToNatList, hvlt, List.getElem?_map, hgd, hgs, liftIrBlockSym]
          · simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
            rw [← h.1, ← h.2]; simp [liftIrLowerStateA64, u32sToNatList, liftIrBlockSym]

/-! ## 5. `aarch64_val` Symbolic Machine State, Block Validator, and Pipeline Refinement -/

private theorem reg_zr_val : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR.val = regZr := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR; rfl
private theorem reg_x18_val : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18.val = regX18 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18; rfl
private theorem reg_fp_val : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_FP.val = regFp := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_FP; rfl
private theorem reg_lr_val : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_LR.val = regLr := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_LR; rfl
private theorem reg_x28_val : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X28.val = regX28 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X28; rfl
private theorem reg_sp_val : magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP.val = regSp := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP; rfl
private theorem uscalar_eq_iff' {ty : UScalarTy} (a b : UScalar ty) : (a = b) ↔ (a.val = b.val) :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem reg_in_list_eq_contains (xs : List Nat) (r : Nat) :
    regInList xs r = xs.contains r := by
  induction xs with
  | nil => rfl
  | cons x rest _ => simp only [regInList, List.contains_cons]

private theorem reg_in_list_loop_spec (list : Slice Std.U8) (r : Std.U8) :
    ∀ (n : Nat) (found : Bool) (i : Std.Usize) (res : Bool),
      list.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list_loop list r found i = ok res →
      res = (found || regInList ((u8sToRegList list.val).drop i.val) r.val) := by
  intro n
  induction n with
  | zero =>
      intro found i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list_loop.body at hcf
      cases found with
      | true =>
          simp only [↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | false =>
          have hge : ¬(i < Slice.len list) := by show ¬(i.val < (Slice.len list).val); rw [slice_len_val]; omega
          simp only [Bool.false_eq_true, ↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp [u8sToRegList]; omega)]; rfl
  | succ k ih =>
      intro found i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list_loop.body at hcf
      cases found with
      | true =>
          simp only [↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | false =>
          have hlt : i < Slice.len list := by show i.val < (Slice.len list).val; rw [slice_len_val]; omega
          simp only [Bool.false_eq_true, ↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨x, hx, hcf⟩
          rcases ok_bind_elim hcf with ⟨found1, hf1, hcf⟩
          rcases ok_bind_elim hcf with ⟨i3, hi3, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have ⟨_, hg⟩ := slice_index_ok hx
          have hdrop : (u8sToRegList list.val).drop i.val = x.val :: (u8sToRegList list.val).drop (i.val + 1) := by
            apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, hg]; rfl
          have hi3v := uscalar_add_ok hi3
          have h1u : (1#usize).val = 1 := rfl
          have hStep := ih found1 i3 res (by omega) hloop
          rw [hi3v, h1u] at hStep
          rw [hdrop, regInList, hStep]
          by_cases he : x = r
          · simp only [he, ↓reduceIte, ok.injEq] at hf1; subst hf1
            rw [reg_in_list_eq_contains, List.contains_cons]
            exact Bool.eq_iff_iff.mpr (by simp [he])
          · have hne : (r.val == x.val) = false := Bool.eq_false_iff.mpr (fun e => he (UScalar.eq_of_val_eq (beq_iff_eq.mp e).symm))
            simp only [he, ↓reduceIte, ok.injEq] at hf1; subst hf1; simp only [Bool.false_or] at hStep ⊢
            rw [reg_in_list_eq_contains, List.contains_cons, hne, Bool.false_or]

private theorem reg_in_list_spec (list : Slice Std.U8) (r : Std.U8) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list list r = ok res) :
    res = regInList (u8sToRegList list.val) r.val := by
  have hStep := reg_in_list_loop_spec list r list.val.length false 0#usize res
    (by change list.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero, Bool.false_or] at hStep; exact hStep

private theorem check_saved_regs_valid_inner_spec (saved : Slice Std.U8) (r : Std.U8) :
    ∀ (n : Nat) (ok1 : Bool) (j : Std.Usize) (res : Bool),
      saved.val.length - j.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0_loop0 saved ok1 r j = ok res →
      res = (ok1 && !((u8sToRegList saved.val).drop j.val).contains r.val) := by
  intro n
  induction n with
  | zero =>
      intro ok1 j res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0_loop0 at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0_loop0.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hge : ¬(j < Slice.len saved) := by show ¬(j.val < (Slice.len saved).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp [u8sToRegList]; omega)]; rfl
  | succ k ih =>
      intro ok1 j res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0_loop0 at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0_loop0.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hlt : j < Slice.len saved := by show j.val < (Slice.len saved).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨x, hx, hcf⟩
          rcases ok_bind_elim hcf with ⟨ok2, hok2, hcf⟩
          rcases ok_bind_elim hcf with ⟨j1, hj1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have ⟨_, hg⟩ := slice_index_ok hx
          have hdrop : (u8sToRegList saved.val).drop j.val = x.val :: (u8sToRegList saved.val).drop (j.val + 1) := by
            apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, hg]; rfl
          have hj1v := uscalar_add_ok hj1; have h1u : (1#usize).val = 1 := rfl
          have hStep := ih ok2 j1 res (by omega) hloop
          rw [hj1v, h1u] at hStep
          rw [hdrop, List.contains_cons, hStep]
          by_cases he : x = r
          · simp only [he, ↓reduceIte, ok.injEq] at hok2; subst hok2; simp [he]
          · have hne : (r.val == x.val) = false := Bool.eq_false_iff.mpr (fun e => he (UScalar.eq_of_val_eq (beq_iff_eq.mp e).symm))
            simp only [he, ↓reduceIte, ok.injEq] at hok2; subst hok2; simp [hne]

private theorem check_saved_regs_valid_loop_spec (saved : Slice Std.U8) :
    ∀ (n : Nat) (ok1 : Bool) (i : Std.Usize) (res : Bool),
      saved.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0 saved ok1 i = ok res →
      res = (ok1 && checkSavedRegsValid ((u8sToRegList saved.val).drop i.val)) := by
  intro n
  induction n with
  | zero =>
      intro ok1 i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0 at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hge : ¬(i < Slice.len saved) := by show ¬(i.val < (Slice.len saved).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp [u8sToRegList]; omega)]; rfl
  | succ k ih =>
      intro ok1 i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0 at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid_loop0.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hlt : i < Slice.len saved := by show i.val < (Slice.len saved).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨r, hr, hcf⟩
          rw [is_callee_saved_reg_a64_spec, bind_ok] at hcf
          have ⟨_, hg⟩ := slice_index_ok hr
          have hdrop : (u8sToRegList saved.val).drop i.val = r.val :: (u8sToRegList saved.val).drop (i.val + 1) := by
            apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, hg]; rfl
          have h1u : (1#usize).val = 1 := rfl
          cases hcs : isCalleeSavedRegA64 r.val with
          | false =>
              simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hcf
              rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
              rw [← ok_inj hcf] at hloop; dsimp only at hloop
              have hi2v := uscalar_add_ok hi2
              have hStep := ih false i2 res (by omega) hloop
              rw [hdrop, checkSavedRegsValid, hcs, hStep]; simp
          | true =>
              simp only [hcs, ↓reduceIte] at hcf
              rcases ok_bind_elim hcf with ⟨j, hj, hcf⟩
              rcases ok_bind_elim hcf with ⟨ok2, hok2, hcf⟩
              rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
              rw [← ok_inj hcf] at hloop; dsimp only at hloop
              have hjv := uscalar_add_ok hj; have hi2v := uscalar_add_ok hi2
              have hInner := check_saved_regs_valid_inner_spec saved r (saved.val.length - j.val) true j ok2 rfl hok2
              rw [hjv, h1u, Bool.true_and] at hInner
              have hStep := ih ok2 i2 res (by omega) hloop
              rw [hi2v, h1u] at hStep
              rw [hdrop, checkSavedRegsValid, hcs, hStep, hInner]; simp

private theorem check_saved_regs_valid_spec (saved : Slice Std.U8) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_saved_regs_valid saved = ok res) :
    res = checkSavedRegsValid (u8sToRegList saved.val) := by
  have hStep := check_saved_regs_valid_loop_spec saved saved.val.length true 0#usize res
    (by change saved.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero, Bool.true_and] at hStep; exact hStep

private theorem reg_writable_spec (rd : Std.U8) (saved : Slice Std.U8) (hasMem allowX28 : Bool) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_writable rd saved hasMem allowX28 = ok res) :
    res = regWritable rd.val (u8sToRegList saved.val) hasMem allowX28 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_writable at h
  unfold regWritable
  have hzr : (rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR) ↔ rd.val = regZr := by
    constructor
    · intro e; subst e; exact reg_zr_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_zr_val.symm)
  have h18 : (rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18) ↔ rd.val = regX18 := by
    constructor
    · intro e; subst e; exact reg_x18_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_x18_val.symm)
  have hfp : (rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_FP) ↔ rd.val = regFp := by
    constructor
    · intro e; subst e; exact reg_fp_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_fp_val.symm)
  have hlr : (rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_LR) ↔ rd.val = regLr := by
    constructor
    · intro e; subst e; exact reg_lr_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_lr_val.symm)
  have h28 : (rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X28) ↔ rd.val = regX28 := by
    constructor
    · intro e; subst e; exact reg_x28_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_x28_val.symm)
  have h32 : (rd ≥ 32#u8) ↔ rd.val ≥ 32 := uscalar_le_iff 32#u8 rd
  by_cases c1 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
  · simp only [c1, reg_zr_val, beq_self_eq_true, ↓reduceIte, ok.injEq] at h ⊢; exact h.symm
  · have h1z : rd.val ≠ regZr := mt hzr.mpr c1
    simp only [c1, h1z, ↓reduceIte, beq_iff_eq] at h ⊢
    by_cases c2 : rd ≥ 32#u8
    · simp only [c2, h32.mp c2, decide_true, Bool.true_or, ↓reduceIte, ok.injEq] at h ⊢; exact h.symm
    · have c2' : ¬(rd.val ≥ 32) := mt h32.mpr c2
      simp only [c2, c2', decide_false, Bool.false_or, ↓reduceIte] at h ⊢
      by_cases c3 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18
      · simp only [c3, reg_x18_val, beq_self_eq_true, Bool.true_or, ↓reduceIte, ok.injEq] at h ⊢; exact h.symm
      · have h18' : (rd.val == regX18) = false := beq_eq_false_iff_ne.mpr (mt h18.mpr c3)
        simp only [c3, h18', Bool.false_or, ↓reduceIte] at h ⊢
        by_cases c4 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_FP
        · simp only [c4, reg_fp_val, beq_self_eq_true, Bool.true_or, ↓reduceIte, ok.injEq] at h ⊢; exact h.symm
        · have hfp' : (rd.val == regFp) = false := beq_eq_false_iff_ne.mpr (mt hfp.mpr c4)
          simp only [c4, hfp', Bool.false_or, ↓reduceIte] at h ⊢
          by_cases c5 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_LR
          · simp only [c5, reg_lr_val, beq_self_eq_true, ↓reduceIte, ok.injEq] at h ⊢; exact h.symm
          · have hlr' : (rd.val == regLr) = false := beq_eq_false_iff_ne.mpr (mt hlr.mpr c5)
            simp only [c5, hlr', Bool.false_eq_true, ↓reduceIte] at h ⊢
            have htail : ((do let b ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.is_callee_saved_reg_a64 rd; if b then magnetite_ir_v2.magnetite_v2_validator.aarch64_val.reg_in_list saved rd else ok true) = ok res) →
                res = (if isCalleeSavedRegA64 rd.val then regInList (u8sToRegList saved.val) rd.val else true) := by
              intro ht; rw [is_callee_saved_reg_a64_spec, bind_ok] at ht
              cases hcs : isCalleeSavedRegA64 rd.val
              · simp only [hcs, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht ⊢; exact ht.symm
              · simp only [hcs, ↓reduceIte] at ht; exact reg_in_list_spec saved rd ht
            cases hasMem with
            | false =>
                simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte] at h ⊢
                exact htail h
            | true =>
                simp only [Bool.true_and, ↓reduceIte] at h ⊢
                by_cases c6 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X28
                · have h28t : (rd.val == regX28) = true := beq_iff_eq.mpr (h28.mp c6)
                  simp only [h28t, Bool.true_and] at ⊢
                  cases allowX28 with
                  | false =>
                      simp only [c6, ↓reduceIte, Bool.false_eq_true, ok.injEq] at h
                      simp only [Bool.not_false, ↓reduceIte]; exact h.symm
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ⊢
                      rw [ite_eq_left c6] at h
                      rw [ite_eq_left rfl] at h
                      exact htail h
                · have h28' : (rd.val == regX28) = false := beq_eq_false_iff_ne.mpr (mt h28.mpr c6)
                  simp only [c6, h28', Bool.false_and, ↓reduceIte] at h ⊢
                  exact htail h

private theorem read_sym_reg_mono {a a1 : RSym64Arena} {st : RA64SymMach} {r : Std.U8} {o : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st r = ok (o, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg at h
  by_cases c1 : r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
  · simp only [c1, ↓reduceIte] at h
    rcases ok_bind_pair_elim h with ⟨i, a', hi, h⟩
    have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact c64_mono hi
  · simp only [c1, ↓reduceIte] at h
    by_cases c2 : r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18
    · simp only [c2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · simp only [c2, ↓reduceIte, lift, bind_ok] at h
      by_cases c3 : UScalar.cast .Usize r ≥ alloc.vec.Vec.len st.regs
      · simp only [c3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
      · simp only [c3, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨v, _, h⟩
        by_cases c4 : v = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
        · simp only [c4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · simp only [c4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem read_sym_reg_spec {a a1 : RSym64Arena} {st : RA64SymMach} {r : Std.U8} {o : Option Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st r = ok (o, a1)) :
    o.map (fun id => (liftSym64Arena a1, id.val)) = readSymReg (liftSym64Arena a) (liftSymMachState st) r.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg at h
  unfold readSymReg
  have hzr : (r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR) ↔ r.val = regZr := by
    constructor
    · intro e; subst e; exact reg_zr_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_zr_val.symm)
  have h18 : (r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18) ↔ r.val = regX18 := by
    constructor
    · intro e; subst e; exact reg_x18_val
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; exact reg_x18_val.symm)
  by_cases c1 : r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
  · simp only [c1, reg_zr_val, beq_self_eq_true, ↓reduceIte] at h ⊢
    rcases ok_bind_pair_elim h with ⟨id, a', hi, h⟩
    have hp := Prod.mk.inj (ok_inj h); rw [← hp.1, ← hp.2]
    exact congrArg some (c64_spec (by rw [hp.2]; exact hBnd) hi)
  · have h1z : r.val ≠ regZr := mt hzr.mpr c1
    simp only [c1, h1z, ↓reduceIte, beq_iff_eq] at h ⊢
    by_cases c2 : r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18
    · simp only [c2, reg_x18_val, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
      rw [← h.1]; rfl
    · have h18' : r.val ≠ regX18 := mt h18.mpr c2
      simp only [c2, ↓reduceIte, lift, bind_ok] at h
      rw [ite_eq_right h18'] at ⊢
      have hrv := u8_cast_usize_val r
      by_cases c3 : UScalar.cast .Usize r ≥ alloc.vec.Vec.len st.regs
      · simp only [c3, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        have hge : st.regs.val.length ≤ r.val := by
          have : (alloc.vec.Vec.len st.regs).val ≤ (UScalar.cast .Usize r).val := c3
          rw [vec_len_val, hrv] at this; exact this
        rw [← h.1]; simp [liftSymMachState, u32sToNatList, List.getElem?_eq_none hge]
      · simp only [c3, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨v, hv, h⟩
        have ⟨_, hgv⟩ := vec_index_ok hv; rw [hrv] at hgv
        by_cases c4 : v = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
        · simp only [c4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]; simp [liftSymMachState, u32sToNatList, hgv, c4, no_sym_val, noSym_eq]
        · have c4' : (v.val == noSym) = false :=
            Bool.eq_false_iff.mpr (fun e => c4 (UScalar.eq_of_val_eq (by rw [no_sym_val, ← noSym_eq]; exact beq_iff_eq.mp e)))
          simp only [c4, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
          rw [← h.1, ← h.2]; simp only [liftSymMachState, u32sToNatList, List.getElem?_map, hgv, Option.map_some]
          exact (ite_eq_right (fun e => c4 (UScalar.eq_of_val_eq (by rw [e, no_sym_val, ← noSym_eq])))).symm

private theorem write_sym_reg_spec {st st1 : RA64SymMach} {rd : Std.U8} {v : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v = ok st1) :
    liftSymMachState st1 = writeSymReg (liftSymMachState st) rd.val v.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg at h
  unfold writeSymReg
  have hzr : (rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR) ↔ rd.val ≠ regZr := by
    constructor
    · intro e h'; exact e (UScalar.eq_of_val_eq (by rw [h', reg_zr_val]))
    · intro e h'; exact e (by rw [h', reg_zr_val])
  by_cases c1 : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
  · simp only [c1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, lift, bind_ok] at h
    have c1' : rd.val ≠ regZr := hzr.mp c1
    have hrv := u8_cast_usize_val rd
    by_cases c2 : UScalar.cast .Usize rd < alloc.vec.Vec.len st.regs
    · simp only [c2, ↓reduceIte] at h
      rcases ok_bind_pair_elim h with ⟨_, back, hbm, h⟩
      simp only [ok.injEq] at h; subst h
      have hlt : rd.val < st.regs.val.length := by
        have : (UScalar.cast .Usize rd).val < (alloc.vec.Vec.len st.regs).val := c2
        rwa [vec_len_val, hrv] at this
      simp only [liftSymMachState, u32sToNatList, List.length_map, hlt, decide_true,         Bool.and_self, ↓reduceIte, (vec_index_mut_ok hbm).2.2 v, hrv, List.map_set,
        show (rd.val != regZr) = true from bne_iff_ne.mpr c1']
    · simp only [c2, ↓reduceIte, ok.injEq] at h; subst h
      have hge : ¬(rd.val < st.regs.val.length) := by
        intro hlt; apply c2
        show (UScalar.cast .Usize rd).val < (alloc.vec.Vec.len st.regs).val
        rwa [vec_len_val, hrv]
      simp [liftSymMachState, u32sToNatList, hge]
  · push Not at c1; subst c1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    simp [liftSymMachState, reg_zr_val]

private theorem clobber_caller_saved_loop_spec :
    ∀ (n : Nat) (regs : Slice Std.U32) (r : Std.Usize) (res : Slice Std.U32),
      regs.val.length ≤ 32 →
      regs.val.length - r.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved_loop regs r = ok res →
      u32sToNatList res.val =
        (u32sToNatList regs.val).take r.val ++ clobberCallerSavedAux ((u32sToNatList regs.val).drop r.val) r.val := by
  intro n
  induction n with
  | zero =>
      intro regs r res _ hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved_loop.body at hcf
      have hge : ¬(r < Slice.len regs) := by show ¬(r.val < (Slice.len regs).val); rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop
      simp only [ok.injEq] at hloop; subst hloop
      rw [List.drop_of_length_le (by simp [u32sToNatList]; omega),
          List.take_of_length_le (by simp [u32sToNatList]; omega)]
      simp [clobberCallerSavedAux]
  | succ k ih =>
      intro regs r res hLen hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved_loop.body at hcf
      have hlt : r < Slice.len regs := by show r.val < (Slice.len regs).val; rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at hcf
      rw [is_caller_saved_reg_a64_spec, bind_ok] at hcf
      have hrLt : r.val < regs.val.length := by change r.val < (Slice.len regs).val at hlt; rw [slice_len_val] at hlt; exact hlt
      have hrv : (UScalar.cast .U8 r).val = r.val := by
        change (UScalar.cast .U8 r).bv.toNat = r.bv.toNat
        rw [UScalar.cast_bv_eq .U8, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (show r.bv.toNat < 2 ^ UScalarTy.U8.numBits by change r.val < 256; omega)
      rcases ok_bind_elim hcf with ⟨regs1, hregs1, hcf⟩
      rcases ok_bind_elim hcf with ⟨r1, hr1, hcf⟩
      rw [← ok_inj hcf] at hloop; dsimp only at hloop
      have hr1v := uscalar_add_ok hr1; have h1u : (1#usize).val = 1 := rfl
      have hUpd : u32sToNatList regs1.val =
          if isCallerSavedRegA64 r.val then (u32sToNatList regs.val).set r.val noSym else u32sToNatList regs.val := by
        rw [hrv] at hregs1
        by_cases hc : isCallerSavedRegA64 r.val
        · simp only [hc, ↓reduceIte] at hregs1 ⊢
          have hs := Slice.update_spec regs r magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
            (by rw [show regs.length = regs.val.length from rfl]; exact hrLt)
          rw [hregs1, WP.spec_ok] at hs
          simp [u32sToNatList, List.map_set, no_sym_val, noSym_eq, hs]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hregs1 ⊢; rw [← hregs1]
      have hLen1 : regs1.val.length = regs.val.length := by
        have := congrArg List.length hUpd
        simp only [u32sToNatList, List.length_map] at this
        split at this <;> simp_all
      have hStep := ih regs1 r1 res (by omega) (by omega) hloop
      rw [hr1v, h1u] at hStep
      have hdrop : (u32sToNatList regs.val).drop r.val =
          (regs.val[r.val]'hrLt).val :: (u32sToNatList regs.val).drop (r.val + 1) := by
        apply list_drop_cons; unfold u32sToNatList; rw [List.getElem?_map, List.getElem?_eq_getElem hrLt]; rfl
      rw [hdrop, clobberCallerSavedAux, hStep, hUpd]
      by_cases hc : isCallerSavedRegA64 r.val
      · simp only [hc, ↓reduceIte]
        rw [List.drop_set_of_lt (by omega), List.take_add_one, List.take_set_of_le (Nat.le_refl r.val)]
        simp [u32sToNatList, List.length_map, hrLt, List.append_assoc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [List.take_add_one]
        simp [u32sToNatList, List.getElem?_eq_getElem hrLt, List.append_assoc]

private theorem clobber_caller_saved_spec {regs res : Slice Std.U32} (hLen : regs.val.length ≤ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved regs = ok res) :
    u32sToNatList res.val = clobberCallerSaved (u32sToNatList regs.val) := by
  have hStep := clobber_caller_saved_loop_spec regs.val.length regs 0#usize res hLen
    (by change regs.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.take_zero, List.drop_zero, List.nil_append] at hStep; exact hStep

private theorem cond_to_cmp_op_spec (sf : Bool) (cond : Std.U8) {o : Option RA64AluOp}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.cond_to_cmp_op sf cond = ok o) :
    o.map liftA64AluOp = condToCmpOp sf cond.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.cond_to_cmp_op at h
  unfold condToCmpOp
  have h1 := (show cond.val = 1 → cond = 1#u8 from fun e => UScalar.eq_of_val_eq e)
  cases sf
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases e1 : cond.val = 1; · have : cond = 1#u8 := UScalar.eq_of_val_eq e1; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e0 : cond.val = 0; · have : cond = 0#u8 := UScalar.eq_of_val_eq e0; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e2 : cond.val = 2; · have : cond = 2#u8 := UScalar.eq_of_val_eq e2; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e8 : cond.val = 8; · have : cond = 8#u8 := UScalar.eq_of_val_eq e8; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e9 : cond.val = 9; · have : cond = 9#u8 := UScalar.eq_of_val_eq e9; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e3 : cond.val = 3; · have : cond = 3#u8 := UScalar.eq_of_val_eq e3; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e10 : cond.val = 10; · have : cond = 10#u8 := UScalar.eq_of_val_eq e10; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e12 : cond.val = 12; · have : cond = 12#u8 := UScalar.eq_of_val_eq e12; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e13 : cond.val = 13; · have : cond = 13#u8 := UScalar.eq_of_val_eq e13; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e11 : cond.val = 11; · have : cond = 11#u8 := UScalar.eq_of_val_eq e11; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    have : o = none := by
      split at h <;> first | (exact (ok_inj h).symm) | (exfalso; simp_all [UScalar.val])
    subst this; simp [e1,e0,e2,e8,e9,e3,e10,e12,e13,e11, condNe, condEq, condHs, condHi, condLs, condLo, condGe, condGt, condLe, condLt]
  · simp only [↓reduceIte] at h ⊢
    by_cases e1 : cond.val = 1; · have : cond = 1#u8 := UScalar.eq_of_val_eq e1; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e0 : cond.val = 0; · have : cond = 0#u8 := UScalar.eq_of_val_eq e0; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e2 : cond.val = 2; · have : cond = 2#u8 := UScalar.eq_of_val_eq e2; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e8 : cond.val = 8; · have : cond = 8#u8 := UScalar.eq_of_val_eq e8; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e9 : cond.val = 9; · have : cond = 9#u8 := UScalar.eq_of_val_eq e9; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e3 : cond.val = 3; · have : cond = 3#u8 := UScalar.eq_of_val_eq e3; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e10 : cond.val = 10; · have : cond = 10#u8 := UScalar.eq_of_val_eq e10; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e12 : cond.val = 12; · have : cond = 12#u8 := UScalar.eq_of_val_eq e12; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e13 : cond.val = 13; · have : cond = 13#u8 := UScalar.eq_of_val_eq e13; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    by_cases e11 : cond.val = 11; · have : cond = 11#u8 := UScalar.eq_of_val_eq e11; subst this; exact congrArg (Option.map liftA64AluOp) (ok_inj h).symm
    have : o = none := by
      split at h <;> first | (exact (ok_inj h).symm) | (exfalso; simp_all [UScalar.val])
    subst this; simp [e1,e0,e2,e8,e9,e3,e10,e12,e13,e11, condNe, condEq, condHs, condHi, condLs, condLo, condGe, condGt, condLe, condLt]

private theorem extract_a64_mem_offset_mono {a a1 : RSym64Arena} {addrSym : Std.U32} {o : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.extract_a64_mem_offset a addrSym = ok (o, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.extract_a64_mem_offset at h
  rcases ok_bind_elim h with ⟨s1, _, h⟩
  cases s1 with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | some n1 =>
      cases n1 with
      | MemBase =>
          rcases ok_bind_pair_elim h with ⟨i, a', hi, h⟩
          have hp := Prod.mk.inj (ok_inj h); rw [← hp.2]; exact c64_mono hi
      | Op op lhs rhs =>
          cases op <;> try (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2])
          rcases ok_bind_elim h with ⟨s2, _, h⟩
          cases s2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          | some n2 => cases n2 <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2])
      | _ => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem extract_a64_mem_offset_spec {a a1 : RSym64Arena} {addrSym : Std.U32} {o : Option Std.U32}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.extract_a64_mem_offset a addrSym = ok (o, a1)) :
    o.map (fun id => (liftSym64Arena a1, id.val)) = extractA64MemOffset (liftSym64Arena a) addrSym.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.extract_a64_mem_offset at h
  unfold extractA64MemOffset
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨s1, hs1, h⟩
  have hg1 := get_sym64_spec a.nodes.slice addrSym hs1
  simp only [vec_slice_val] at hg1
  rw [show (liftSym64Arena a)[addrSym.val]? = s1.map liftSym64 from by
    unfold liftSym64Arena; simp only [List.getElem?_map, hg1]]
  cases s1 with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | some n1 =>
      cases n1 with
      | MemBase =>
          rcases ok_bind_pair_elim h with ⟨id, a', hi, h⟩
          have hp := Prod.mk.inj (ok_inj h); rw [← hp.1, ← hp.2]
          exact congrArg some (c64_spec (by rw [hp.2]; exact hBnd) hi)
      | Op op lhs rhs =>
          cases op <;> try (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl)
          simp only at h
          rcases ok_bind_elim h with ⟨s2, hs2, h⟩
          have hg2 := get_sym64_spec a.nodes.slice lhs hs2
          simp only [vec_slice_val] at hg2
          simp only [Option.map_some, liftSym64, liftA64AluOp]
          unfold liftSym64Arena
          rw [hg2.symm]
          cases s2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
          | some n2 =>
              cases n2 <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; try rfl)
              rw [← h.2]; rfl
      | _ => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl

private theorem find_callee_by_entry_loop_spec (funcs : Slice RA64FuncPlan) (target : Std.U32)
    (hLen : funcs.val.length < 4294967296) :
    ∀ (n : Nat) (found : Option Std.U32) (i : Std.Usize) (res : Option Std.U32),
      funcs.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_callee_by_entry_loop funcs target found i = ok res →
      res.map (·.val) = (match found with
        | some x => some x.val
        | none => findCalleeByEntryAux target.val ((funcs.val.map liftAArch64FuncPlan).drop i.val) i.val) := by
  intro n
  induction n with
  | zero =>
      intro found i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_callee_by_entry_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_callee_by_entry_loop.body at hcf
      cases found with
      | some x =>
          simp only [core.option.Option.is_none] at hcf
          rw [← ok_inj hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop; rfl
      | none =>
          have hge : ¬(i < Slice.len funcs) := by show ¬(i.val < (Slice.len funcs).val); rw [slice_len_val]; omega
          simp only [core.option.Option.is_none, ↓reduceIte, hge] at hcf
          rw [← ok_inj hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp; omega)]; rfl
  | succ k ih =>
      intro found i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_callee_by_entry_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_callee_by_entry_loop.body at hcf
      cases found with
      | some x =>
          simp only [core.option.Option.is_none] at hcf
          rw [← ok_inj hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop; rfl
      | none =>
          have hlt : i < Slice.len funcs := by show i.val < (Slice.len funcs).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨afp, hafp, hcf⟩
          rcases ok_bind_elim hcf with ⟨found1, hf1, hcf⟩
          rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have ⟨hiLt, hg⟩ := slice_index_ok hafp
          have hdrop : (funcs.val.map liftAArch64FuncPlan).drop i.val =
              liftAArch64FuncPlan afp :: (funcs.val.map liftAArch64FuncPlan).drop (i.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hg]; rfl
          have hi2v := uscalar_add_ok hi2; have h1u : (1#usize).val = 1 := rfl
          have hStep := ih found1 i2 res (by omega) hloop
          rw [hi2v, h1u] at hStep
          rw [hdrop, findCalleeByEntryAux, hStep]
          by_cases he : afp.entry_idx = target
          · simp only [he, ↓reduceIte, lift, bind_ok, ok.injEq] at hf1; subst hf1
            simp only [liftAArch64FuncPlan, he, beq_self_eq_true, ↓reduceIte]
            exact congrArg some (usize_cast_u32_val (Nat.lt_trans hiLt hLen))
          · have hne : (afp.entry_idx.val == target.val) = false :=
              Bool.eq_false_iff.mpr (fun e => he (UScalar.eq_of_val_eq (beq_iff_eq.mp e)))
            simp only [he, ↓reduceIte, ok.injEq] at hf1; subst hf1
            simp only [liftAArch64FuncPlan, hne, Bool.false_eq_true, ↓reduceIte]

private theorem find_callee_by_entry_spec {funcs : Slice RA64FuncPlan} {target : Std.U32} {res : Option Std.U32}
    (hLen : funcs.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.find_callee_by_entry funcs target = ok res) :
    res.map (·.val) = findCalleeByEntry (funcs.val.map liftAArch64FuncPlan) target.val := by
  have hStep := find_callee_by_entry_loop_spec funcs target hLen funcs.val.length none 0#usize res
    (by change funcs.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero] at hStep; exact hStep

private theorem read_abi_call_args_loop_mono (st : RA64SymMach) (startReg : Std.U8) (count : Std.Usize) :
    ∀ (n : Nat) (a : RSym64Arena) (out : alloc.vec.Vec Std.U32) (ok1 : Bool) (k : Std.Usize)
      (a1 : RSym64Arena) (outF : alloc.vec.Vec Std.U32) (okF : Bool),
      count.val - k.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop a st startReg count out ok1 k = ok (a1, outF, okF) →
      a.nodes.val.length ≤ a1.nodes.val.length := by
  intro n
  induction n with
  | zero =>
      intro a out ok1 k a1 outF okF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop
          simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.1]
      | true =>
          have hge : ¬(k < count) := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop
          simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.1]
  | succ m ih =>
      intro a out ok1 k a1 outF okF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop
          simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.1]
      | true =>
          have hlt : k < count := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hlt, lift, bind_ok] at hcf
          rcases ok_bind_elim hcf with ⟨reg, _, hcf⟩
          rcases ok_bind_pair_elim hcf with ⟨o, am, ho, hcf⟩
          rcases ok_bind_pair_elim hcf with ⟨out1, ok2, _, hcf⟩
          rcases ok_bind_elim hcf with ⟨k1, hk1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have h1u : (1#usize).val = 1 := rfl
          have hStep := ih am out1 ok2 k1 a1 outF okF (by have := uscalar_add_ok hk1; omega) hloop
          exact Nat.le_trans (read_sym_reg_mono ho) hStep

private theorem read_abi_call_args_mono {a a1 : RSym64Arena} {st : RA64SymMach}
    {startReg : Std.U8} {count : Std.Usize} {o : Option (alloc.vec.Vec Std.U32)}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args a st startReg count = ok (o, a1)) :
    a.nodes.val.length ≤ a1.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args at h
  rcases ok_bind_triple_elim h with ⟨am, out, ok1, hl, h⟩
  have hm := read_abi_call_args_loop_mono st startReg count count.val a (alloc.vec.Vec.new Std.U32) true 0#usize am out ok1
    (by change count.val - 0 = _; omega) hl
  cases ok1 <;> (simp only [↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hm)

private theorem read_abi_call_args_loop_spec (st : RA64SymMach) (startReg : Std.U8) (count : Std.Usize)
    (hNoOv : startReg.val + count.val < 256) :
    ∀ (n : Nat) (a : RSym64Arena) (out : alloc.vec.Vec Std.U32) (ok1 : Bool) (k : Std.Usize)
      (a1 : RSym64Arena) (outF : alloc.vec.Vec Std.U32) (okF : Bool),
      a1.nodes.val.length < 4294967296 →
      count.val - k.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop a st startReg count out ok1 k = ok (a1, outF, okF) →
      (if ok1 then
         if okF then
           ∃ tail, readAbiCallArgs (liftSym64Arena a) (liftSymMachState st) (startReg.val + k.val) n =
               some (liftSym64Arena a1, tail) ∧
             u32sToNatList outF.val = u32sToNatList out.val ++ tail
         else
           readAbiCallArgs (liftSym64Arena a) (liftSymMachState st) (startReg.val + k.val) n = none
       else okF = false) := by
  intro n
  induction n with
  | zero =>
      intro a out ok1 k a1 outF okF _ hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop
          simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.2.2.symm
      | true =>
          have hge : ¬(k < count) := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop
          simp only [ok.injEq, Prod.mk.injEq] at hloop
          rw [← hloop.1, ← hloop.2.1, ← hloop.2.2]; exact ⟨[], rfl, by simp⟩
  | succ m ih =>
      intro a out ok1 k a1 outF okF hBnd hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop
          simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.2.2.symm
      | true =>
          have hlt : k < count := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hlt, lift, bind_ok] at hcf
          rcases ok_bind_elim hcf with ⟨reg, hreg, hcf⟩
          rcases ok_bind_pair_elim hcf with ⟨o, am, ho, hcf⟩
          rcases ok_bind_pair_elim hcf with ⟨out1, ok2, ho1, hcf⟩
          rcases ok_bind_elim hcf with ⟨k1, hk1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hk1v := uscalar_add_ok hk1; have h1u : (1#usize).val = 1 := rfl
          have hkv : (UScalar.cast .U8 k).val = k.val := by
            change (UScalar.cast .U8 k).bv.toNat = k.bv.toNat
            rw [UScalar.cast_bv_eq .U8, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (show k.bv.toNat < 2 ^ UScalarTy.U8.numBits by change k.val < 256; omega)
          have hregv : reg.val = startReg.val + k.val := by
            have := uscalar_add_ok hreg; rwa [hkv] at this
          have hStep := ih am out1 ok2 k1 a1 outF okF hBnd (by omega) hloop
          have hr := read_sym_reg_spec (Nat.lt_of_le_of_lt (read_abi_call_args_loop_mono st startReg count m am out1 ok2 k1 a1 outF okF (by omega) hloop) hBnd) ho
          rw [hregv] at hr
          rw [readAbiCallArgs]
          cases o with
          | none =>
              simp only [ok.injEq, Prod.mk.injEq] at ho1
              rw [← ho1.2] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
              rw [hStep, ← hr]; rfl
          | some sym =>
              rcases ok_bind_elim ho1 with ⟨out2, hout2, ho1⟩
              simp only [ok.injEq, Prod.mk.injEq] at ho1
              rw [← ho1.1, ← ho1.2] at hStep
              rw [hk1v, h1u, show startReg.val + (k.val + 1) = startReg.val + k.val + 1 by omega] at hStep
              simp only [↓reduceIte] at hStep ⊢
              rw [← hr]
              cases okF with
              | true =>
                  rcases hStep with ⟨tail, hTail, hEq⟩
                  refine ⟨sym.val :: tail, by simp [hTail], ?_⟩
                  rw [hEq, u32sToNatList, u32sToNatList, vec_push_ok hout2]
                  simp [List.append_assoc]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
                  simp [hStep]

private theorem read_abi_call_args_spec {a a1 : RSym64Arena} {st : RA64SymMach}
    {startReg : Std.U8} {count : Std.Usize} {o : Option (alloc.vec.Vec Std.U32)}
    (hBnd : a1.nodes.val.length < 4294967296) (hNoOv : startReg.val + count.val < 256)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args a st startReg count = ok (o, a1)) :
    o.map (fun v => (liftSym64Arena a1, u32sToNatList v.val)) =
      readAbiCallArgs (liftSym64Arena a) (liftSymMachState st) startReg.val count.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args at h
  rcases ok_bind_triple_elim h with ⟨am, out, ok1, hl, h⟩
  have hStep := read_abi_call_args_loop_spec st startReg count hNoOv count.val a
    (alloc.vec.Vec.new Std.U32) true 0#usize am out ok1
    (by cases ok1 <;> (simp only [↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h; rw [h.2]; exact hBnd))
    (by change count.val - 0 = _; omega) hl
  have h0u : (0#usize).val = 0 := rfl
  have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
  rw [h0u, Nat.add_zero, hnil] at hStep
  cases ok1 with
  | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]; rcases hStep with ⟨tail, hTail, hEq⟩
      simp [hTail, hEq]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hStep.symm

private theorem check_loc_valid_spec (loc : RA64ValLoc) (fplan : RA64FuncPlan) (hasMem : Bool) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_loc_valid loc fplan hasMem = ok res) :
    res = checkLocValid (liftAArch64ValLoc loc) (liftAArch64FuncPlan fplan) hasMem := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_loc_valid at h
  unfold checkLocValid
  cases loc with
  | Reg64 r =>
      simp only [liftAArch64ValLoc]
      by_cases hzr : r ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · have hzr' : r.val ≠ regZr := fun e => hzr (UScalar.eq_of_val_eq (by rw [e, reg_zr_val]))
        simp only [hzr, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, vec_deref_eq] at h ⊢
        have hw := reg_writable_spec r fplan.saved_regs.slice hasMem false h
        rw [show (r.val != regZr) = true from bne_iff_ne.mpr hzr', Bool.true_and]; simpa [vec_slice_val, liftAArch64FuncPlan] using hw
      · push Not at hzr; subst hzr
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; simp [reg_zr_val]
  | Spill64 s =>
      simp only [liftAArch64ValLoc, liftAArch64FuncPlan, ok.injEq] at h ⊢
      rw [← h]; by_cases hlt : s < fplan.spill_slots
      · simp [hlt, show s.val < fplan.spill_slots.val from hlt]
      · simp [hlt, show ¬(s.val < fplan.spill_slots.val) from hlt]

private theorem check_loc_matches_sym_spec (st : RA64SymMach) (loc : RA64ValLoc) (expected : Std.U32) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_loc_matches_sym st loc expected = ok res) :
    res = checkLocMatchesSym (liftSymMachState st) (liftAArch64ValLoc loc) expected.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_loc_matches_sym at h
  unfold checkLocMatchesSym
  cases loc with
  | Reg64 r =>
      simp only [liftAArch64ValLoc, liftSymMachState, lift, bind_ok] at h ⊢
      have hrv := u8_cast_usize_val r
      by_cases hlt : UScalar.cast .Usize r < alloc.vec.Vec.len st.regs
      · simp only [hlt, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨v, hv, h⟩
        have ⟨_, hg⟩ := vec_index_ok hv; rw [hrv] at hg
        rw [show (u32sToNatList st.regs.val)[r.val]? = some v.val from by unfold u32sToNatList; rw [List.getElem?_map, hg]; rfl]
        by_cases hn : v ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
        · simp only [hn, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
          have hn' : (v.val != noSym) = true := bne_iff_ne.mpr (fun e => hn (UScalar.eq_of_val_eq (by rw [e, no_sym_val, ← noSym_eq])))
          rcases ok_bind_elim h with ⟨v2, hv2, h⟩
          have hv2eq : v2 = v := ok_inj (hv2.symm.trans hv)
          rw [hv2eq] at h; simp only [ok.injEq] at h; rw [← h]
          simp only [hn', Bool.true_and]; exact Bool.eq_iff_iff.mpr (by simp [uscalar_eq_iff'])
        · push Not at hn; subst hn
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          simp [no_sym_val, noSym_eq]
      · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
        have hge : st.regs.val.length ≤ r.val := by
          have := Nat.le_of_not_lt hlt; rwa [vec_len_val, hrv] at this
        simp [u32sToNatList, List.getElem?_eq_none hge]
  | Spill64 s =>
      simp only [liftAArch64ValLoc, liftSymMachState, lift, bind_ok] at h ⊢
      have hsv := u32_cast_usize_val s
      by_cases hlt : UScalar.cast .Usize s < alloc.vec.Vec.len st.spills
      · simp only [hlt, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨v, hv, h⟩
        have ⟨_, hg⟩ := vec_index_ok hv; rw [hsv] at hg
        rw [show (u32sToNatList st.spills.val)[s.val]? = some v.val from by unfold u32sToNatList; rw [List.getElem?_map, hg]; rfl]
        by_cases hn : v ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
        · simp only [hn, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
          have hn' : (v.val != noSym) = true := bne_iff_ne.mpr (fun e => hn (UScalar.eq_of_val_eq (by rw [e, no_sym_val, ← noSym_eq])))
          rcases ok_bind_elim h with ⟨v2, hv2, h⟩
          have hv2eq : v2 = v := ok_inj (hv2.symm.trans hv)
          rw [hv2eq] at h; simp only [ok.injEq] at h; rw [← h]
          simp only [hn', Bool.true_and]; exact Bool.eq_iff_iff.mpr (by simp [uscalar_eq_iff'])
        · push Not at hn; subst hn
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          simp [no_sym_val, noSym_eq]
      · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
        have hge : st.spills.val.length ≤ s.val := by
          have := Nat.le_of_not_lt hlt; rwa [vec_len_val, hsv] at this
        simp [u32sToNatList, List.getElem?_eq_none hge]

private theorem check_locs_match_syms_at_spec (st : RA64SymMach) (locs : Slice RA64ValLoc) (syms : Slice Std.U32)
    (i : Std.Usize) (hLen : locs.val.length = syms.val.length) (hiLe : i.val ≤ locs.val.length) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms_at st locs syms i = ok res) :
    res = checkLocsMatchSyms (liftSymMachState st)
      ((locs.val.map liftAArch64ValLoc).drop i.val) ((u32sToNatList syms.val).drop i.val) := by
  induction k : locs.val.length - i.val generalizing i with
  | zero =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms_at at h
      have hge : i ≥ Slice.len locs := by show (Slice.len locs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_of_length_le (by simp; omega)]
      by_cases he : i = Slice.len syms
      · have hev : i.val = syms.val.length := by have := congrArg UScalar.val he; rwa [slice_len_val] at this
        rw [List.drop_of_length_le (by simp [u32sToNatList]; omega)]; simp [he, checkLocsMatchSyms]
      · have hne : syms.val.length ≠ i.val := fun e => he (UScalar.eq_of_val_eq (by rw [slice_len_val]; exact e.symm))
        omega
  | succ m ih =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms_at at h
      have hlt : ¬(i ≥ Slice.len locs) := by show ¬((Slice.len locs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      by_cases hge2 : i ≥ Slice.len syms
      · simp only [hge2, ↓reduceIte, ok.injEq] at h; subst h
        have hdrop1 : ∃ x xs, (locs.val.map liftAArch64ValLoc).drop i.val = x :: xs :=
          ⟨_, _, List.drop_eq_getElem_cons (by simp; omega)⟩
        have hge2v : syms.val.length ≤ i.val := by
          have : (Slice.len syms).val ≤ i.val := hge2; rwa [slice_len_val] at this
        rcases hdrop1 with ⟨x, xs, hx⟩
        rw [hx, List.drop_of_length_le (by simp [u32sToNatList]; omega)]; rfl
      · simp only [hge2, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨lv, hlv, h⟩
        rcases ok_bind_elim h with ⟨sv, hsv, h⟩
        rcases ok_bind_elim h with ⟨b, hb, h⟩
        have ⟨_, hgl⟩ := slice_index_ok hlv; have ⟨_, hgs⟩ := slice_index_ok hsv
        have hd1 : (locs.val.map liftAArch64ValLoc).drop i.val =
            liftAArch64ValLoc lv :: (locs.val.map liftAArch64ValLoc).drop (i.val + 1) := by
          apply list_drop_cons; rw [List.getElem?_map, hgl]; rfl
        have hd2 : (u32sToNatList syms.val).drop i.val =
            sv.val :: (u32sToNatList syms.val).drop (i.val + 1) := by
          apply list_drop_cons; unfold u32sToNatList; rw [List.getElem?_map, hgs]; rfl
        have hb' := check_loc_matches_sym_spec st lv sv hb
        rw [hd1, hd2, checkLocsMatchSyms, ← hb']
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; simp [h]
        | true =>
            simp only [↓reduceIte] at h
            rcases ok_bind_elim h with ⟨i4, hi4, h⟩
            have h1u : (1#usize).val = 1 := rfl
            have hRec := ih i4 (by have := uscalar_add_ok hi4; omega) h (by have := uscalar_add_ok hi4; omega)
            rw [uscalar_add_ok hi4, h1u] at hRec; simpa using hRec

private theorem check_locs_match_syms_spec (st : RA64SymMach) (locs : Slice RA64ValLoc) (syms : Slice Std.U32) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms st locs syms = ok res) :
    res = checkLocsMatchSyms (liftSymMachState st) (locs.val.map liftAArch64ValLoc) (u32sToNatList syms.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms at h
  by_cases he : Slice.len locs = Slice.len syms
  · simp only [he, ↓reduceIte] at h
    have h0u : (0#usize).val = 0 := rfl
    have hLen : locs.val.length = syms.val.length := by
      have := congrArg UScalar.val he; rwa [slice_len_val, slice_len_val] at this
    have hStep := check_locs_match_syms_at_spec st locs syms 0#usize hLen (Nat.zero_le _) h
    rw [h0u, List.drop_zero, List.drop_zero] at hStep; exact hStep
  · simp only [he, ↓reduceIte, ok.injEq] at h; subst h
    have hlen : ∀ (xs : List AArch64ValLoc) (ys : List Nat), xs.length ≠ ys.length →
        checkLocsMatchSyms (liftSymMachState st) xs ys = false := by
      intro xs; induction xs with
      | nil => intro ys hn; cases ys with | nil => exact absurd rfl hn | cons _ _ => rfl
      | cons x xr ih => intro ys hn; cases ys with | nil => rfl | cons y yr => simp [checkLocsMatchSyms, ih yr (by simp_all)]
    have hne : locs.val.length ≠ syms.val.length := fun e => he (UScalar.eq_of_val_eq (by rw [slice_len_val, slice_len_val]; exact e))
    exact (hlen _ _ (by simp [u32sToNatList, hne])).symm

private theorem check_edge_jump_spec (prog : Slice RA64Instr) (start endIdx targetStart : Std.Usize)
    {moveEnd : Std.Usize} {jumpOk : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_edge_jump prog start endIdx targetStart = ok (moveEnd, jumpOk)) :
    (moveEnd.val, jumpOk) = checkEdgeJump (prog.val.map liftA64Instr) start.val endIdx.val targetStart.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_edge_jump at h
  unfold checkEdgeJump
  by_cases hgt : endIdx > start
  · have hgt' : endIdx.val > start.val := (uscalar_lt_iff _ _).mp hgt
    simp only [hgt, hgt', ↓reduceIte] at h ⊢
    rcases ok_bind_elim h with ⟨last, hlast, h⟩
    have hlastv : last.val = endIdx.val - 1 := (uscalar_sub_ok hlast).2
    rcases ok_bind_elim h with ⟨ai, hai, h⟩
    have ⟨_, hga⟩ := slice_index_ok hai
    rcases ok_bind_elim h with ⟨o, ho, h⟩
    have ho' := as_b_imm26_spec ai ho
    rw [show (prog.val.map liftA64Instr)[endIdx.val - 1]? = some (liftA64Instr ai) from by
      rw [← hlastv, List.getElem?_map, hga]; rfl]
    dsimp only; rw [← ho']
    cases o with
    | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2]
        exact Prod.ext rfl (Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq, uscalar_eq_iff']))
    | some imm26 =>
        simp only [lift, bind_ok] at h
        rcases ok_bind_elim h with ⟨s26, hs26, h⟩
        simp only [ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2, hlastv]
        have hs' := sext26_spec imm26 hs26
        have hadd := u64ToUInt64_wrapping_add (UScalar.cast .U64 last) s26
        have hu64cast : ∀ (u : Std.Usize), u64ToUInt64 (UScalar.cast .U64 u) = UInt64.ofNat u.val := fun u => by
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          show (UScalar.cast .U64 u).bv.toNat = u.val % 2 ^ 64
          rw [UScalar.cast_bv_eq .U64, BitVec.toNat_setWidth]; rfl
        have htb : targetStart.val < 2 ^ 64 := by
          have hb := targetStart.hBounds
          have hle : UScalarTy.Usize.numBits ≤ 64 := by
            rcases System.Platform.numBits_eq with hnb | hnb <;> simp [UScalarTy.numBits, hnb]
          exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hle)
        have hdst : u64ToUInt64 (core.num.U64.wrapping_add (UScalar.cast .U64 last) s26) =
            UInt64.ofNat (endIdx.val - 1) + sext26 (u32ToUInt32 imm26) := by
          rw [hadd, hs', hu64cast last, hlastv]
        refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
        simp only [Option.map_some, decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro he; have := congrArg (fun x => (u64ToUInt64 x).toNat) he
          rw [hdst, hu64cast targetStart] at this
          have hm : (UInt64.ofNat targetStart.val).toNat = targetStart.val := by
            change targetStart.val % 2 ^ 64 = targetStart.val; exact Nat.mod_eq_of_lt htb
          rw [hm] at this; exact this
        · intro he
          apply UScalar.eq_of_val_eq
          show (u64ToUInt64 (core.num.U64.wrapping_add (UScalar.cast .U64 last) s26)).toNat =
            (u64ToUInt64 (UScalar.cast .U64 targetStart)).toNat
          rw [hdst, hu64cast targetStart]
          have hm : (UInt64.ofNat targetStart.val).toNat = targetStart.val := by
            change targetStart.val % 2 ^ 64 = targetStart.val; exact Nat.mod_eq_of_lt htb
          rw [hm]; exact he
  · have hgt' : ¬(endIdx.val > start.val) := mt (uscalar_lt_iff _ _).mpr hgt
    simp only [hgt, hgt', ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
    rw [← h.1, ← h.2]; exact And.intro rfl (Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq, uscalar_eq_iff']))

private theorem check_prologue_saves_loop_spec (prog : Slice RA64Instr) (saved : Slice Std.U8)
    (frameBytes : Std.U32) (baseIdx : Std.Usize) (hProgLen : prog.val.length < 4294967296) :
    ∀ (n : Nat) (ok1 : Bool) (k : Std.Usize) (res : Bool),
      saved.val.length - k.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves_loop prog saved frameBytes baseIdx ok1 k = ok res →
      res = (ok1 && checkPrologueSavesAux (prog.val.map liftA64Instr) frameBytes.val ((u8sToRegList saved.val).drop k.val) k.val baseIdx.val) := by
  intro n
  induction n with
  | zero =>
      intro ok1 k res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hge : ¬(k < Slice.len saved) := by show ¬(k.val < (Slice.len saved).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp [u8sToRegList]; omega)]; rfl
  | succ m ih =>
      intro ok1 k res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hlt : k < Slice.len saved := by show k.val < (Slice.len saved).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨idx, hidx, hcf⟩
          have hidxv := uscalar_add_ok hidx
          rcases ok_bind_elim hcf with ⟨ok2, hok2, hcf⟩
          rcases ok_bind_elim hcf with ⟨k1, hk1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hk1v := uscalar_add_ok hk1; have h1u : (1#usize).val = 1 := rfl
          have hStep := ih ok2 k1 res (by omega) hloop
          rw [hk1v, h1u] at hStep
          by_cases hge : idx ≥ Slice.len prog
          · simp only [hge, ↓reduceIte, ok.injEq] at hok2; subst hok2
            simp only [Bool.false_and] at hStep
            have hge' : prog.val.length ≤ baseIdx.val + k.val := by
              have := hge; change (Slice.len prog).val ≤ idx.val at this; rw [slice_len_val, hidxv] at this; exact this
            have hsk : k.val < saved.val.length := by omega
            have hdrop : (u8sToRegList saved.val).drop k.val =
                (saved.val[k.val]'hsk).val :: (u8sToRegList saved.val).drop (k.val + 1) := by
              apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, List.getElem?_eq_getElem hsk]; rfl
            rw [hdrop, checkPrologueSavesAux, List.getElem?_eq_none (by simp [hge'])]; exact hStep
          · simp only [hge, ↓reduceIte, lift, bind_ok] at hok2
            rcases ok_bind_elim hok2 with ⟨i3, hi3, hok2⟩
            rcases ok_bind_elim hok2 with ⟨i5, hi5, hok2⟩
            rcases ok_bind_elim hok2 with ⟨offB, hoffB, hok2⟩
            rcases ok_bind_elim hok2 with ⟨rk, hrk, hok2⟩
            rcases ok_bind_elim hok2 with ⟨i7, hi7, hok2⟩
            rcases ok_bind_elim hok2 with ⟨exp, hexp, hok2⟩
            rcases ok_bind_elim hok2 with ⟨ai, hai, hok2⟩
            rcases ok_bind_elim hok2 with ⟨enc, henc, hok2⟩
            have ⟨_, hgr⟩ := slice_index_ok hrk
            have ⟨_, hgp⟩ := slice_index_ok hai
            have hdrop : (u8sToRegList saved.val).drop k.val =
                rk.val :: (u8sToRegList saved.val).drop (k.val + 1) := by
              apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, hgr]; rfl
            have hgp' : (prog.val.map liftA64Instr)[baseIdx.val + k.val]? = some (liftA64Instr ai) := by
              rw [← hidxv, List.getElem?_map, hgp]; rfl
            have hoffEq : (UScalar.cast .U16 i7).val = (UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8)).toNat := by
              have h3v := (uscalar_sub_ok hi3).2
              have h5v := uscalar_mul_ok hi5
              have hbv := (uscalar_sub_ok hoffB).2
              have h7v : i7.val = offB.val / 8 := by
                have hd := UScalar.div_spec (x := offB) (y := 8#u32) (by decide)
                rw [hi7] at hd; rcases hd with ⟨z, hz, hzv⟩; have hz' := ok_inj hz; subst hz'; exact hzv
              have hkBnd : k.val < 2 ^ 32 := by
                have := Nat.lt_of_not_ge hge
                omega
              change (UScalar.cast .U16 i7).bv.toNat = _
              rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]
              have hk32 : (UScalar.cast .U32 k).val = k.val := usize_cast_u32_val hkBnd
              change i7.val % 2 ^ UScalarTy.U16.numBits = _
              rw [h7v, hbv, h5v, h3v, hk32]; rfl
            have hexp' := encode_a64_instr_spec (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.StrXImm rk magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP (UScalar.cast .U16 i7)) hexp
            have henc' := encode_a64_instr_spec ai henc
            simp only [liftA64Instr, reg_sp_val] at hexp'
            have hu16 : u16ToUInt16 (UScalar.cast .U16 i7) = UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8) :=
              UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hoffEq)
            rw [hu16] at hexp'
            rw [hdrop, checkPrologueSavesAux, hgp', hStep]
            by_cases hne : enc ≠ exp
            · have hne' : (encodeA64Instr (liftA64Instr ai) == encodeA64Instr (.strXImm rk.val regSp (UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8)))) = false := by
                rw [← henc', ← hexp']; exact Bool.eq_false_iff.mpr (fun e => hne (u32ToUInt32_inj.mp (beq_iff_eq.mp e)))
              simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
              simp [hne']
            · push Not at hne
              have heq' : (encodeA64Instr (liftA64Instr ai) == encodeA64Instr (.strXImm rk.val regSp (UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8)))) = true := by
                rw [← henc', ← hexp', hne]; exact beq_self_eq_true _
              simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
              simp [heq']

private theorem check_prologue_saves_spec (prog : Slice RA64Instr) (saved : Slice Std.U8)
    (frameBytes : Std.U32) (baseIdx : Std.Usize) (hProgLen : prog.val.length < 4294967296) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves prog saved frameBytes baseIdx = ok res) :
    res = checkPrologueSaves (prog.val.map liftA64Instr) (u8sToRegList saved.val) frameBytes.val baseIdx.val := by
  have hStep := check_prologue_saves_loop_spec prog saved frameBytes baseIdx hProgLen saved.val.length true 0#usize res
    (by change saved.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero, Bool.true_and] at hStep; exact hStep

/-! ## Section 5C: Symbolic Execution, Block/Function Validators, and Pipeline Refinement -/

private theorem reg_x0_val : (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0).val = regX0 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0 regX0; rfl
private theorem reg_x1_val : (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X1).val = regX1 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X1 regX1; rfl
private theorem reg_x9_val : (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X9).val = regX9 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X9 regX9; rfl

private theorem usize_val_lt_u64 (u : Std.Usize) : u.val < 2 ^ 64 := by
  have hb := u.hBounds
  have hle : UScalarTy.Usize.numBits ≤ 64 := by
    rcases System.Platform.numBits_eq with hnb | hnb <;> simp [UScalarTy.numBits, hnb]
  exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hle)

private theorem u64_cast_usize_val (u : Std.Usize) : (UScalar.cast .U64 u).val = u.val := by
  change (UScalar.cast .U64 u).bv.toNat = u.val
  rw [UScalar.cast_bv_eq .U64, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (usize_val_lt_u64 u)

private theorem u64ToUInt64_cast_usize (u : Std.Usize) :
    u64ToUInt64 (UScalar.cast .U64 u) = UInt64.ofNat u.val := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (UScalar.cast .U64 u).val = u.val % 2 ^ 64
  rw [u64_cast_usize_val, Nat.mod_eq_of_lt (usize_val_lt_u64 u)]

private theorem u16_cast_usize_val (u : Std.U16) : (UScalar.cast .Usize u).val = u.val := by
  change (UScalar.cast .Usize u).bv.toNat = u.val
  rw [UScalar.cast_bv_eq .Usize, BitVec.toNat_setWidth]
  have hle : 16 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with hnb | hnb <;> simp [UScalarTy.numBits, hnb]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le u.hBounds (Nat.pow_le_pow_right (by omega) hle))

private theorem u64_val_cast_u64 (u : Std.U32) : (UScalar.cast .U64 u).val = u.val := by
  change (UScalar.cast .U64 u).bv.toNat = u.val
  rw [UScalar.cast_bv_eq .U64, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans u.hBounds (by decide))

private theorem u64ToUInt64_cast_u32 (u : Std.U32) :
    u64ToUInt64 (UScalar.cast .U64 u) = UInt64.ofNat u.val := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (UScalar.cast .U64 u).val = u.val % 2 ^ 64
  rw [u64_val_cast_u64, Nat.mod_eq_of_lt (Nat.lt_trans u.hBounds (by decide))]

private theorem u64_ofNat_toNat_eq {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simpa [UInt64.toNat_ofNat'] using Nat.mod_eq_of_lt hn

private theorem bool_eq_spec (a b : Bool) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bool_eq a b = ok res) :
    res = (a == b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.bool_eq at h
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at h <;> exact h.symm

private theorem opt_u32_eq_spec (o : Option Std.U32) (exp : Std.U32) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.opt_u32_eq o exp = ok res) :
    res = (o.map (·.val) == some exp.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.opt_u32_eq at h
  cases o with
  | none => simp only [ok.injEq] at h; rw [← h]; rfl
  | some v =>
      simp only [ok.injEq] at h; rw [← h]
      exact Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq, uscalar_eq_iff'])

private theorem choose_u32_spec (cond : Bool) (a b : Std.U32) {res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.choose_u32 cond a b = ok res) :
    res = (if cond then a else b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.choose_u32 at h
  cases cond <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at h <;> exact h.symm

private theorem slice_u32_eq_loop_spec (a b : Slice Std.U32) (hLen : a.val.length = b.val.length) :
    ∀ (n : Nat) (ok1 : Bool) (i : Std.Usize) (res : Bool),
      a.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq_loop a b ok1 i = ok res →
      res = (ok1 && ((u32sToNatList a.val).drop i.val == (u32sToNatList b.val).drop i.val)) := by
  intro n
  induction n with
  | zero =>
      intro ok1 i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hge : ¬(i < Slice.len a) := by show ¬(i.val < (Slice.len a).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf
          rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]
          rw [List.drop_of_length_le (by simp [u32sToNatList]; omega),
              List.drop_of_length_le (by simp [u32sToNatList]; omega)]; rfl
  | succ k ih =>
      intro ok1 i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hlt : i < Slice.len a := by show i.val < (Slice.len a).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨x, hx, hcf⟩
          rcases ok_bind_elim hcf with ⟨y, hy, hcf⟩
          rcases ok_bind_elim hcf with ⟨ok2, hok2, hcf⟩
          rcases ok_bind_elim hcf with ⟨i4, hi4, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have ⟨_, hgx⟩ := slice_index_ok hx; have ⟨_, hgy⟩ := slice_index_ok hy
          have hdx : (u32sToNatList a.val).drop i.val = x.val :: (u32sToNatList a.val).drop (i.val + 1) := by
            apply list_drop_cons; unfold u32sToNatList; rw [List.getElem?_map, hgx]; rfl
          have hdy : (u32sToNatList b.val).drop i.val = y.val :: (u32sToNatList b.val).drop (i.val + 1) := by
            apply list_drop_cons; unfold u32sToNatList; rw [List.getElem?_map, hgy]; rfl
          have hi4v := uscalar_add_ok hi4; have h1u : (1#usize).val = 1 := rfl
          have hStep := ih ok2 i4 res (by omega) hloop
          rw [hi4v, h1u] at hStep
          rw [hdx, hdy, hStep]
          by_cases hne : x ≠ y
          · simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
            have hne' : x.val ≠ y.val := fun e => hne (UScalar.eq_of_val_eq e)
            simp [hne']
          · push Not at hne; subst hne
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
            simp

private theorem slice_u32_eq_spec (a b : Slice Std.U32) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq a b = ok res) :
    res = (u32sToNatList a.val == u32sToNatList b.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.slice_u32_eq at h
  by_cases hne : Slice.len a ≠ Slice.len b
  · simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
    have hlen : a.val.length ≠ b.val.length := fun e => hne (UScalar.eq_of_val_eq (by rw [slice_len_val, slice_len_val]; exact e))
    exact (beq_eq_false_iff_ne.mpr (fun e => hlen (by simpa [u32sToNatList] using congrArg List.length e))).symm
  · push Not at hne
    have hlen : a.val.length = b.val.length := by have := congrArg UScalar.val hne; rwa [slice_len_val, slice_len_val] at this
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have hStep := slice_u32_eq_loop_spec a b hlen a.val.length true 0#usize res
      (by change a.val.length - 0 = _; omega) h
    have h0u : (0#usize).val = 0 := rfl
    rw [h0u, List.drop_zero, List.drop_zero, Bool.true_and] at hStep; exact hStep

private theorem mach_effect_eq_spec (a b : RA64MachEff) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effect_eq a b = ok res) :
    res = (liftA64MachEffect a == liftA64MachEffect b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effect_eq at h
  cases a with
  | Load64 w1 s1 d1 a1 =>
      cases b with
      | Load64 w2 s2 d2 a2 =>
          rcases ok_bind_elim h with ⟨bw, hbw, h⟩
          have hw : bw = (liftMemWidth w1 == liftMemWidth w2) := by
            rw [memWidth_eq_spec w1 w2] at hbw; exact (ok_inj hbw).symm
          cases bw with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
              have : liftMemWidth w1 ≠ liftMemWidth w2 := fun e => by simp [e] at hw
              simp [liftA64MachEffect, this]
          | true =>
              simp only [↓reduceIte] at h
              have hwe : liftMemWidth w1 = liftMemWidth w2 := beq_iff_eq.mp hw.symm
              rcases ok_bind_elim h with ⟨bs, hbs, h⟩
              rw [bool_eq_spec _ _ hbs] at h
              by_cases hs : s1 = s2
              · subst hs; simp only [beq_self_eq_true, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨bd, hbd, h⟩
                rw [bool_eq_spec _ _ hbd] at h
                by_cases hd : d1 = d2
                · subst hd; simp only [beq_self_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
                  by_cases ha : a1 = a2
                  · subst ha; simp [liftA64MachEffect, hwe]
                  · have : a1.val ≠ a2.val := fun e => ha (UScalar.eq_of_val_eq e)
                    simp [liftA64MachEffect, hwe, ha, this]
                · simp only [beq_eq_false_iff_ne.mpr hd, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
                  simp [liftA64MachEffect, hd]
              · simp only [beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
                simp [liftA64MachEffect, hs]
      | _ => simp only [ok.injEq] at h; rw [← h]; rfl
  | Store64 w1 a1 v1 =>
      cases b with
      | Store64 w2 a2 v2 =>
          rcases ok_bind_elim h with ⟨bw, hbw, h⟩
          have hw : bw = (liftMemWidth w1 == liftMemWidth w2) := by
            rw [memWidth_eq_spec w1 w2] at hbw; exact (ok_inj hbw).symm
          cases bw with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
              have : liftMemWidth w1 ≠ liftMemWidth w2 := fun e => by simp [e] at hw
              simp [liftA64MachEffect, this]
          | true =>
              simp only [↓reduceIte] at h
              have hwe : liftMemWidth w1 = liftMemWidth w2 := beq_iff_eq.mp hw.symm
              by_cases ha : a1 = a2
              · subst ha; simp only [↓reduceIte, ok.injEq] at h; rw [← h]
                by_cases hv : v1 = v2
                · subst hv; simp [liftA64MachEffect, hwe]
                · have : v1.val ≠ v2.val := fun e => hv (UScalar.eq_of_val_eq e)
                  simp [liftA64MachEffect, hwe, hv, this]
              · simp only [ha, ↓reduceIte, ok.injEq] at h; rw [← h]
                have : a1.val ≠ a2.val := fun e => ha (UScalar.eq_of_val_eq e)
                simp [liftA64MachEffect, this]
      | _ => simp only [ok.injEq] at h; rw [← h]; rfl
  | Call c1 a1 =>
      cases b with
      | Call c2 a2 =>
          by_cases hc : c1 = c2
          · subst hc; simp only [↓reduceIte] at h
            have hargs := slice_u32_eq_spec _ _ h
            rw [hargs]; simp [liftA64MachEffect, vec_deref_eq, vec_slice_val]
          · simp only [hc, ↓reduceIte, ok.injEq] at h; rw [← h]
            have : c1.val ≠ c2.val := fun e => hc (UScalar.eq_of_val_eq e)
            simp [liftA64MachEffect, this]
      | _ => simp only [ok.injEq] at h; rw [← h]; rfl

private theorem mach_effects_eq_loop_spec (a b : Slice RA64MachEff) (hLen : a.val.length = b.val.length) :
    ∀ (n : Nat) (ok1 : Bool) (i : Std.Usize) (res : Bool),
      a.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq_loop a b ok1 i = ok res →
      res = (ok1 && ((a.val.map liftA64MachEffect).drop i.val == (b.val.map liftA64MachEffect).drop i.val)) := by
  intro n
  induction n with
  | zero =>
      intro ok1 i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hge : ¬(i < Slice.len a) := by show ¬(i.val < (Slice.len a).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf
          rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]
          rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]; rfl
  | succ k ih =>
      intro ok1 i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf
          rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hlt : i < Slice.len a := by show i.val < (Slice.len a).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨x, hx, hcf⟩
          rcases ok_bind_elim hcf with ⟨y, hy, hcf⟩
          rcases ok_bind_elim hcf with ⟨be, hbe, hcf⟩
          rcases ok_bind_elim hcf with ⟨ok2, hok2, hcf⟩
          rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have ⟨_, hgx⟩ := slice_index_ok hx; have ⟨_, hgy⟩ := slice_index_ok hy
          have hdx : (a.val.map liftA64MachEffect).drop i.val = liftA64MachEffect x :: (a.val.map liftA64MachEffect).drop (i.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hgx]; rfl
          have hdy : (b.val.map liftA64MachEffect).drop i.val = liftA64MachEffect y :: (b.val.map liftA64MachEffect).drop (i.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hgy]; rfl
          have hi2v := uscalar_add_ok hi2; have h1u : (1#usize).val = 1 := rfl
          have hStep := ih ok2 i2 res (by omega) hloop
          rw [hi2v, h1u] at hStep
          have hbe' := mach_effect_eq_spec x y hbe
          rw [hdx, hdy, hStep]
          simp only [hbe'] at hok2
          cases hxy : (liftA64MachEffect x == liftA64MachEffect y) with
          | false =>
              simp only [hxy, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
              have : liftA64MachEffect x ≠ liftA64MachEffect y := beq_eq_false_iff_ne.mp hxy
              simp [this]
          | true =>
              simp only [hxy, ↓reduceIte, ok.injEq] at hok2; subst hok2
              have : liftA64MachEffect x = liftA64MachEffect y := beq_iff_eq.mp hxy
              simp [this]

private theorem mach_effects_eq_spec (a b : Slice RA64MachEff) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq a b = ok res) :
    res = (a.val.map liftA64MachEffect == b.val.map liftA64MachEffect) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mach_effects_eq at h
  by_cases hne : Slice.len a ≠ Slice.len b
  · simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; rw [← h]
    have hlen : a.val.length ≠ b.val.length := fun e => hne (UScalar.eq_of_val_eq (by rw [slice_len_val, slice_len_val]; exact e))
    exact (beq_eq_false_iff_ne.mpr (fun e => hlen (by simpa using congrArg List.length e))).symm
  · push Not at hne
    have hlen : a.val.length = b.val.length := by have := congrArg UScalar.val hne; rwa [slice_len_val, slice_len_val] at this
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have hStep := mach_effects_eq_loop_spec a b hlen a.val.length true 0#usize res
      (by change a.val.length - 0 = _; omega) h
    have h0u : (0#usize).val = 0 := rfl
    rw [h0u, List.drop_zero, List.drop_zero, Bool.true_and] at hStep; exact hStep

private theorem clone_u32_vec_loop_spec (src : Slice Std.U32) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U32) (i : Std.Usize) (res : alloc.vec.Vec Std.U32),
      src.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_u32_vec_loop src out i = ok res →
      res.val = out.val ++ src.val.drop i.val := by
  intro n
  induction n with
  | zero =>
      intro out i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_u32_vec_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_u32_vec_loop.body at hcf
      have hge : ¬(i < Slice.len src) := by show ¬(i.val < (Slice.len src).val); rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at hcf
      rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]
      rw [List.drop_of_length_le (by omega), List.append_nil]
  | succ k ih =>
      intro out i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_u32_vec_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_u32_vec_loop.body at hcf
      have hlt : i < Slice.len src := by show i.val < (Slice.len src).val; rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨x, hx, hcf⟩
      rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i3, hi3, hcf⟩
      rw [← ok_inj hcf] at hloop; dsimp only at hloop
      have ⟨_, hgx⟩ := slice_index_ok hx
      have hi3v := uscalar_add_ok hi3; have h1u : (1#usize).val = 1 := rfl
      have hStep := ih out1 i3 res (by omega) hloop
      rw [hi3v, h1u, vec_push_ok hout1] at hStep
      have hd : src.val.drop i.val = x :: src.val.drop (i.val + 1) := list_drop_cons hgx
      rw [hStep, hd, List.append_assoc]; rfl

private theorem clone_u32_vec_spec (src : Slice Std.U32) {res : alloc.vec.Vec Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_u32_vec src = ok res) :
    res.val = src.val := by
  have hStep := clone_u32_vec_loop_spec src src.val.length (alloc.vec.Vec.new Std.U32) 0#usize res
    (by change src.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero] at hStep; simpa using hStep

private theorem clone_sym_mach_state_no_effects_spec {st res : RA64SymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_sym_mach_state_no_effects st = ok res) :
    res.regs.val = st.regs.val ∧ res.spills.val = st.spills.val ∧ res.effects.val = [] ∧ res.flags = st.flags := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clone_sym_mach_state_no_effects at h
  rcases ok_bind_elim h with ⟨v, hv, h⟩
  rcases ok_bind_elim h with ⟨v1, hv1, h⟩
  simp only [ok.injEq] at h; subst h
  refine ⟨?_, ?_, rfl, rfl⟩
  · simpa [vec_deref_eq, vec_slice_val] using clone_u32_vec_spec _ hv
  · simpa [vec_deref_eq, vec_slice_val] using clone_u32_vec_spec _ hv1

private theorem check_epilogue_restores_loop_spec (prog : Slice RA64Instr) (saved : Slice Std.U8)
    (frameBytes : Std.U32) (baseIdx : Std.Usize) (hProgLen : prog.val.length < 4294967296) :
    ∀ (n : Nat) (ok1 : Bool) (k : Std.Usize) (res : Bool),
      saved.val.length - k.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_epilogue_restores_loop prog saved frameBytes baseIdx ok1 k = ok res →
      res = (ok1 && checkEpilogueRestoresAux (prog.val.map liftA64Instr) frameBytes.val ((u8sToRegList saved.val).drop k.val) k.val baseIdx.val) := by
  intro n
  induction n with
  | zero =>
      intro ok1 k res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_epilogue_restores_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_epilogue_restores_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hge : ¬(k < Slice.len saved) := by show ¬(k.val < (Slice.len saved).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; subst hloop
          rw [List.drop_of_length_le (by simp [u8sToRegList]; omega)]; rfl
  | succ m ih =>
      intro ok1 k res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_epilogue_restores_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_epilogue_restores_loop.body at hcf
      cases ok1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq] at hloop; rw [← hloop]; simp
      | true =>
          have hlt : k < Slice.len saved := by show k.val < (Slice.len saved).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨idx, hidx, hcf⟩
          have hidxv := uscalar_add_ok hidx
          rcases ok_bind_elim hcf with ⟨ok2, hok2, hcf⟩
          rcases ok_bind_elim hcf with ⟨k1, hk1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hk1v := uscalar_add_ok hk1; have h1u : (1#usize).val = 1 := rfl
          have hStep := ih ok2 k1 res (by omega) hloop
          rw [hk1v, h1u] at hStep
          by_cases hge : idx ≥ Slice.len prog
          · simp only [hge, ↓reduceIte, ok.injEq] at hok2; subst hok2
            simp only [Bool.false_and] at hStep
            have hge' : prog.val.length ≤ baseIdx.val + k.val := by
              have := hge; change (Slice.len prog).val ≤ idx.val at this; rw [slice_len_val, hidxv] at this; exact this
            have hsk : k.val < saved.val.length := by omega
            have hdrop : (u8sToRegList saved.val).drop k.val =
                (saved.val[k.val]'hsk).val :: (u8sToRegList saved.val).drop (k.val + 1) := by
              apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, List.getElem?_eq_getElem hsk]; rfl
            rw [hdrop, checkEpilogueRestoresAux, List.getElem?_eq_none (by simp [hge'])]; exact hStep
          · simp only [hge, ↓reduceIte, lift, bind_ok] at hok2
            rcases ok_bind_elim hok2 with ⟨i3, hi3, hok2⟩
            rcases ok_bind_elim hok2 with ⟨i5, hi5, hok2⟩
            rcases ok_bind_elim hok2 with ⟨offB, hoffB, hok2⟩
            rcases ok_bind_elim hok2 with ⟨rk, hrk, hok2⟩
            rcases ok_bind_elim hok2 with ⟨i7, hi7, hok2⟩
            rcases ok_bind_elim hok2 with ⟨exp, hexp, hok2⟩
            rcases ok_bind_elim hok2 with ⟨ai, hai, hok2⟩
            rcases ok_bind_elim hok2 with ⟨enc, henc, hok2⟩
            have ⟨_, hgr⟩ := slice_index_ok hrk
            have ⟨_, hgp⟩ := slice_index_ok hai
            have hdrop : (u8sToRegList saved.val).drop k.val =
                rk.val :: (u8sToRegList saved.val).drop (k.val + 1) := by
              apply list_drop_cons; unfold u8sToRegList; rw [List.getElem?_map, hgr]; rfl
            have hgp' : (prog.val.map liftA64Instr)[baseIdx.val + k.val]? = some (liftA64Instr ai) := by
              rw [← hidxv, List.getElem?_map, hgp]; rfl
            have hoffEq : (UScalar.cast .U16 i7).val = (UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8)).toNat := by
              have h3v := (uscalar_sub_ok hi3).2
              have h5v := uscalar_mul_ok hi5
              have hbv := (uscalar_sub_ok hoffB).2
              have h7v : i7.val = offB.val / 8 := by
                have hd := UScalar.div_spec (x := offB) (y := 8#u32) (by decide)
                rw [hi7] at hd; rcases hd with ⟨z, hz, hzv⟩; have hz' := ok_inj hz; subst hz'; exact hzv
              have hkBnd : k.val < 2 ^ 32 := by have := Nat.lt_of_not_ge hge; omega
              change (UScalar.cast .U16 i7).bv.toNat = _
              rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]
              have hk32 : (UScalar.cast .U32 k).val = k.val := usize_cast_u32_val hkBnd
              change i7.val % 2 ^ UScalarTy.U16.numBits = _
              rw [h7v, hbv, h5v, h3v, hk32]; rfl
            have hexp' := encode_a64_instr_spec (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.LdrXImm rk magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP (UScalar.cast .U16 i7)) hexp
            have henc' := encode_a64_instr_spec ai henc
            simp only [liftA64Instr, reg_sp_val] at hexp'
            have hu16 : u16ToUInt16 (UScalar.cast .U16 i7) = UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8) :=
              UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hoffEq)
            rw [hu16] at hexp'
            rw [hdrop, checkEpilogueRestoresAux, hgp', hStep]
            by_cases hne : enc ≠ exp
            · have hne' : (encodeA64Instr (liftA64Instr ai) == encodeA64Instr (.ldrXImm rk.val regSp (UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8)))) = false := by
                rw [← henc', ← hexp']; exact Bool.eq_false_iff.mpr (fun e => hne (u32ToUInt32_inj.mp (beq_iff_eq.mp e)))
              simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
              simp [hne']
            · push Not at hne
              have heq' : (encodeA64Instr (liftA64Instr ai) == encodeA64Instr (.ldrXImm rk.val regSp (UInt16.ofNat ((frameBytes.val - 24 - k.val * 8) / 8)))) = true := by
                rw [← henc', ← hexp', hne]; exact beq_self_eq_true _
              simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2; subst hok2
              simp [heq']

private theorem check_epilogue_restores_spec (prog : Slice RA64Instr) (saved : Slice Std.U8)
    (frameBytes : Std.U32) (baseIdx : Std.Usize) (hProgLen : prog.val.length < 4294967296) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_epilogue_restores prog saved frameBytes baseIdx = ok res) :
    res = checkEpilogueRestores (prog.val.map liftA64Instr) (u8sToRegList saved.val) frameBytes.val baseIdx.val := by
  have hStep := check_epilogue_restores_loop_spec prog saved frameBytes baseIdx hProgLen saved.val.length true 0#usize res
    (by change saved.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, List.drop_zero, Bool.true_and] at hStep; exact hStep

private theorem write_sym_reg_regs_len {st st1 : RA64SymMach} {rd : Std.U8} {v : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v = ok st1) :
    st1.regs.val.length = st.regs.val.length := by
  have hs := write_sym_reg_spec h
  have hl := congrArg (fun s => s.regs.length) hs
  unfold liftSymMachState writeSymReg at hl; dsimp only at hl
  split at hl <;> simpa [u32sToNatList] using hl

private theorem sym_step_rr_mono {a a1 : RSym64Arena} {fplan : RA64FuncPlan}
    {hasMem allowX28 : Bool} {op : RA64AluOp} {rd rn rm : Std.U8}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr a fplan hasMem allowX28 op rd rn rm st = ok (ok1, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr at h
  rcases ok_bind_elim h with ⟨b, _, h⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_pair_elim h with ⟨o1, a', ho1, h⟩
      have hm1 := read_sym_reg_mono ho1
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
      | some x =>
          rcases ok_bind_pair_elim h with ⟨o2, a'', ho2, h⟩
          have hm2 := read_sym_reg_mono ho2
          cases o2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 hm2, rfl⟩
          | some y =>
              rcases ok_bind_pair_elim h with ⟨v, a''', hv, h⟩
              rcases ok_bind_elim h with ⟨st', hst', h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
              exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (mk_op64_mono hv)), write_sym_reg_regs_len hst'⟩

private theorem sym_step_rr_spec {a a1 : RSym64Arena} {fplan : RA64FuncPlan}
    {hasMem allowX28 : Bool} {op : RA64AluOp} {rd rn rm : Std.U8}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr a fplan hasMem allowX28 op rd rn rm st = ok (ok1, a1, st1)) :
    (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
      symStepRR (liftSym64Arena a) (liftAArch64FuncPlan fplan) hasMem allowX28
        (liftA64AluOp op) rd.val rn.val rm.val (liftSymMachState st) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr at h
  unfold symStepRR
  rcases ok_bind_elim h with ⟨b, hb, h⟩
  have hb' := reg_writable_spec rd (alloc.vec.Vec.deref fplan.saved_regs) hasMem allowX28 hb
  simp only [vec_deref_eq, vec_slice_val] at hb'
  rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢
      rw [← h.1]; rfl
  | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
      have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
        cases o1 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
        | some x =>
            rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
            have hm2 := read_sym_reg_mono ho2
            cases o2 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm2
            | some y =>
                rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
                rcases ok_bind_elim h with ⟨st', _, h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                exact Nat.le_trans hm2 (mk_op64_mono hv)
      have hr1 := read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho1
      rw [← hr1]
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
      | some x =>
          rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
          have hm2 : am2.nodes.val.length ≤ a1.nodes.val.length := by
            cases o2 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
            | some y =>
                rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
                rcases ok_bind_elim h with ⟨st', _, h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                exact mk_op64_mono hv
          have hr2 := read_sym_reg_spec (Nat.lt_of_le_of_lt hm2 hBnd) ho2
          simp only [Option.map_some]; rw [← hr2]
          cases o2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
          | some y =>
              rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
              rcases ok_bind_elim h with ⟨st', hst', h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h
              rw [← h.1, ← h.2.1, ← h.2.2]
              have hmk := mk_op64_spec (by rw [h.2.1]; exact hBnd) hv
              simp only [Option.map_some, ↓reduceIte]; rw [← hmk, write_sym_reg_spec hst']

private theorem sym_step_mem_load_mono {a a1 : RSym64Arena} {fplan : RA64FuncPlan}
    {hasMem allowEffects allowX28 signed dst64 : Bool} {width : magnetite_ir_v2.MemWidth} {rt rn : Std.U8}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load a fplan hasMem allowEffects allowX28 width signed dst64 rt rn st = ok (ok1, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load at h
  cases allowEffects <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩)
  cases hasMem <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩)
  by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
  · simp only [hsp, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  · simp only [hsp, ↓reduceIte] at h
    rcases ok_bind_elim h with ⟨b, _, h⟩
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
    | true =>
        simp only [↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
        have hm1 := read_sym_reg_mono ho1
        cases o1 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
        | some base =>
            rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
            have hm2 := extract_a64_mem_offset_mono ho2
            cases o2 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 hm2, rfl⟩
            | some off =>
                rcases ok_bind_elim h with ⟨k, _, h⟩
                rcases ok_bind_elim h with ⟨effs, _, h⟩
                rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
                rcases ok_bind_elim h with ⟨st', hst', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (intern64_mono hv)), by simpa using write_sym_reg_regs_len hst'⟩

private theorem sym_step_mem_load_spec {a a1 : RSym64Arena} {fplan : RA64FuncPlan}
    {hasMem allowEffects allowX28 signed dst64 : Bool} {width : magnetite_ir_v2.MemWidth} {rt rn : Std.U8}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (hBnd : a1.nodes.val.length < 4294967296)
    (hEffBnd : st.effects.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load a fplan hasMem allowEffects allowX28 width signed dst64 rt rn st = ok (ok1, a1, st1)) :
    (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
      symStepMemLoad (liftSym64Arena a) (liftAArch64FuncPlan fplan) hasMem allowEffects allowX28
        (liftMemWidth width) signed dst64 rt.val rn.val (liftSymMachState st) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load at h
  unfold symStepMemLoad
  cases allowEffects with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
  | true =>
      cases hasMem with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      | true =>
          by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
          · have hspv : rn.val = regSp := by rw [hsp, reg_sp_val]
            simp only [hsp, reg_sp_val, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.true_or, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
          · have hsp' : (rn.val == regSp) = false := beq_eq_false_iff_ne.mpr (fun e => hsp (UScalar.eq_of_val_eq (by rw [e, reg_sp_val])))
            simp only [hsp, hsp', ↓reduceIte, Bool.not_true, Bool.false_or] at h ⊢
            rcases ok_bind_elim h with ⟨b, hb, h⟩
            have hb' := reg_writable_spec rt (alloc.vec.Vec.deref fplan.saved_regs) true allowX28 hb
            simp only [vec_deref_eq, vec_slice_val] at hb'
            rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
            | true =>
                simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
                rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
                have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
                  cases o1 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                  | some base =>
                      rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
                      have hm2 := extract_a64_mem_offset_mono ho2
                      cases o2 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm2
                      | some off =>
                          rcases ok_bind_elim h with ⟨k, _, h⟩
                          rcases ok_bind_elim h with ⟨effs, _, h⟩
                          rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
                          rcases ok_bind_elim h with ⟨st', _, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                          exact Nat.le_trans hm2 (intern64_mono hv)
                rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho1]
                cases o1 with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
                | some base =>
                    rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
                    have hm2 : am2.nodes.val.length ≤ a1.nodes.val.length := by
                      cases o2 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                      | some off =>
                          rcases ok_bind_elim h with ⟨k, _, h⟩
                          rcases ok_bind_elim h with ⟨effs, _, h⟩
                          rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
                          rcases ok_bind_elim h with ⟨st', _, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                          exact intern64_mono hv
                    simp only [Option.map_some]; rw [← extract_a64_mem_offset_spec (Nat.lt_of_le_of_lt hm2 hBnd) ho2]
                    cases o2 with
                    | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
                    | some off =>
                        rcases ok_bind_elim h with ⟨k, hk, h⟩
                        rcases ok_bind_elim h with ⟨effs, heffs, h⟩
                        rcases ok_bind_pair_elim h with ⟨v, am3, hv, h⟩
                        rcases ok_bind_elim h with ⟨st', hst', h⟩
                        simp only [ok.injEq, Prod.mk.injEq] at h
                        rw [← h.1, ← h.2.1, ← h.2.2]
                        have hkv : k.val = st.effects.val.length := by
                          rw [← ok_inj hk, usize_cast_u32_val (by rw [vec_len_val]; exact hEffBnd), vec_len_val]
                        have hin := intern64_spec (by rw [h.2.1]; exact hBnd) hv
                        simp only [liftSym64, hkv] at hin
                        have hlen : (liftSymMachState st).effects.length = st.effects.val.length := by simp [liftSymMachState]
                        simp only [Option.map_some]; rw [hlen, ← hin, write_sym_reg_spec hst']
                        simp [liftSymMachState, vec_push_ok heffs, liftA64MachEffect]

private theorem sym_step_mem_store_mono {a a1 : RSym64Arena}
    {hasMem allowEffects : Bool} {width : magnetite_ir_v2.MemWidth} {rt rn : Std.U8}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store a hasMem allowEffects width rt rn st = ok (ok1, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store at h
  cases allowEffects <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩)
  cases hasMem <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩)
  by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
  · simp only [hsp, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  · simp only [hsp, ↓reduceIte] at h
    rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
    have hm1 := read_sym_reg_mono ho1
    cases o1 with
    | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
    | some base =>
        rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
        have hm2 := read_sym_reg_mono ho2
        cases o2 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 hm2, rfl⟩
        | some val =>
            rcases ok_bind_pair_elim h with ⟨o3, am3, ho3, h⟩
            have hm3 := extract_a64_mem_offset_mono ho3
            cases o3 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 hm3), rfl⟩
            | some off =>
                rcases ok_bind_elim h with ⟨effs, _, h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 hm3), rfl⟩

private theorem sym_step_mem_store_spec {a a1 : RSym64Arena}
    {hasMem allowEffects : Bool} {width : magnetite_ir_v2.MemWidth} {rt rn : Std.U8}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (hBnd : a1.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store a hasMem allowEffects width rt rn st = ok (ok1, a1, st1)) :
    (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
      symStepMemStore (liftSym64Arena a) hasMem allowEffects (liftMemWidth width) rt.val rn.val (liftSymMachState st) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store at h
  unfold symStepMemStore
  cases allowEffects with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
  | true =>
      cases hasMem with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      | true =>
          by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
          · have hspv : rn.val = regSp := by rw [hsp, reg_sp_val]
            simp only [hsp, reg_sp_val, beq_self_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
          · have hsp' : (rn.val == regSp) = false := beq_eq_false_iff_ne.mpr (fun e => hsp (UScalar.eq_of_val_eq (by rw [e, reg_sp_val])))
            simp only [hsp, hsp', ↓reduceIte, Bool.not_true, Bool.false_or] at h ⊢
            rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
            have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
              cases o1 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
              | some base =>
                  rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
                  have hm2 := read_sym_reg_mono ho2
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm2
                  | some val =>
                      rcases ok_bind_pair_elim h with ⟨o3, am3, ho3, h⟩
                      have hm3 := extract_a64_mem_offset_mono ho3
                      cases o3 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact Nat.le_trans hm2 hm3
                      | some off =>
                          rcases ok_bind_elim h with ⟨bv, _, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact Nat.le_trans hm2 hm3
            rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho1]
            cases o1 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
            | some base =>
                rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
                have hm2 : am2.nodes.val.length ≤ a1.nodes.val.length := by
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                  | some val =>
                      rcases ok_bind_pair_elim h with ⟨o3, am3, ho3, h⟩
                      have hm3 := extract_a64_mem_offset_mono ho3
                      cases o3 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm3
                      | some off =>
                          rcases ok_bind_elim h with ⟨bv, _, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm3
                simp only [Option.map_some]; rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm2 hBnd) ho2]
                cases o2 with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
                | some val =>
                    rcases ok_bind_pair_elim h with ⟨o3, am3, ho3, h⟩
                    have hm3 : am3.nodes.val.length ≤ a1.nodes.val.length := by
                      cases o3 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                      | some off =>
                          rcases ok_bind_elim h with ⟨bv, _, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                    simp only [Option.map_some]; rw [← extract_a64_mem_offset_spec (Nat.lt_of_le_of_lt hm3 hBnd) ho3]
                    cases o3 with
                    | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
                    | some off =>
                        rcases ok_bind_elim h with ⟨effs, heffs, h⟩
                        simp only [ok.injEq, Prod.mk.injEq] at h
                        rw [← h.1, ← h.2.1, ← h.2.2]
                        simp [liftSymMachState, vec_push_ok heffs, liftA64MachEffect]

private theorem clobber_caller_saved_len {regs res : Slice Std.U32} (hLen : regs.val.length ≤ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved regs = ok res) :
    res.val.length = regs.val.length := by
  have hs := clobber_caller_saved_spec hLen h
  have haux : ∀ (xs : List Nat) (r : Nat), (clobberCallerSavedAux xs r).length = xs.length := by
    intro xs; induction xs with | nil => intro r; rfl | cons x xr ih => intro r; simp [clobberCallerSavedAux, ih]
  have hl := congrArg List.length hs
  simpa [clobberCallerSaved, haux, u32sToNatList] using hl

private theorem sym_step_call_mono {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {progLen pcIdx : Std.Usize} {imm26 : Std.U32} {allowEffects : Bool}
    {st st1 : RA64SymMach} {ok1 : Bool} (hRegsLen : st.regs.val.length ≤ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_call a m plan progLen pcIdx imm26 allowEffects st = ok (ok1, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_call at h
  cases allowEffects with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨s26, _, h⟩
      by_cases hge : core.num.U64.wrapping_add (UScalar.cast .U64 pcIdx) s26 ≥ UScalar.cast .U64 progLen
      · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      · simp only [hge, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨o, _, h⟩
        cases o with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
        | some c =>
            by_cases hcge : UScalar.cast .Usize c ≥ alloc.vec.Vec.len m.functions
            · simp only [hcge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
            · simp only [hcge, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨fv, _, h⟩
              rcases ok_bind_elim h with ⟨emp, _, h⟩
              cases emp with
              | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨bv, _, h⟩
                  have htail : ∀ (am : RSym64Arena) (startReg : Std.U8),
                      a.nodes.val.length ≤ am.nodes.val.length →
                      ((do
                        let (o1, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args am st startReg (alloc.vec.Vec.len bv.params)
                        match o1 with
                        | none => ok (false, arena1, st)
                        | some v => do
                          let k ← lift (UScalar.cast .U32 (alloc.vec.Vec.len st.effects))
                          let v1 ← alloc.vec.Vec.push st.effects (magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64MachEffect.Call c v)
                          let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut st.regs)
                          let s2 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved s1
                          let (i6, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 arena1 (magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.Eff k)
                          let v2 := deref_mut_back s2
                          let i7 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0)
                          let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i7
                          let v3 := index_mut_back i6
                          ok (true, arena2, { st with regs := v3, effects := v1, flags := none })) = ok (ok1, a1, st1)) →
                      a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
                    intro am startReg hm ht
                    rcases ok_bind_pair_elim ht with ⟨o1, am1, ho1, ht⟩
                    have hmr := read_abi_call_args_mono ho1
                    cases o1 with
                    | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]; exact ⟨Nat.le_trans hm hmr, rfl⟩
                    | some v =>
                        simp only [lift, bind_ok] at ht
                        rcases ok_bind_elim ht with ⟨_, _, ht⟩
                        rcases ok_bind_elim ht with ⟨s2, hs2, ht⟩
                        rcases ok_bind_pair_elim ht with ⟨i6, am2, hi6, ht⟩
                        rcases ok_bind_pair_elim ht with ⟨_, back, hbm, ht⟩
                        simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]
                        have hcl := clobber_caller_saved_len hRegsLen hs2
                        have hbm_len := (vec_index_mut_ok hbm).2.2 i6
                        refine ⟨Nat.le_trans hm (Nat.le_trans hmr (intern64_mono hi6)), ?_⟩
                        rw [hbm_len, List.length_set]; exact hcl
                  by_cases hmem : m.mem_size > 0#u32
                  · simp only [hmem, ↓reduceIte] at h
                    rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
                    have hm1 := read_sym_reg_mono ho1
                    rcases ok_bind_pair_elim h with ⟨am2, isMb, hmb, h⟩
                    have hm2 : am2.nodes.val.length = am1.nodes.val.length := by
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at hmb; rw [← hmb.1]
                      | some id =>
                          rcases ok_bind_elim hmb with ⟨_, _, hmb⟩
                          rcases ok_bind_elim hmb with ⟨_, _, hmb⟩
                          simp only [ok.injEq, Prod.mk.injEq] at hmb; rw [← hmb.1]
                    cases isMb with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨by omega, rfl⟩
                    | true =>
                        simp only [↓reduceIte] at h
                        by_cases h7 : alloc.vec.Vec.len bv.params > 7#usize
                        · simp only [h7, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨by omega, rfl⟩
                        · simp only [h7, ↓reduceIte] at h
                          rcases ok_bind_pair_elim h with ⟨o1, am3, ho1', h⟩
                          have hmr := read_abi_call_args_mono ho1'
                          cases o1 with
                          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 (by omega), rfl⟩
                          | some v =>
                              simp only [] at h
                              rcases ok_bind_elim h with ⟨bv, _, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
                              rcases ok_bind_pair_elim h with ⟨i6, am4, hi6, h⟩; rcases ok_bind_pair_elim h with ⟨_, _, hbm, h⟩
                              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                              exact ⟨Nat.le_trans hm1 (by have := intern64_mono hi6; omega), by rw [(vec_index_mut_ok hbm).2.2 i6, List.length_set]; exact clobber_caller_saved_len hRegsLen hs2⟩
                  · simp only [hmem, ↓reduceIte] at h
                    by_cases h8 : alloc.vec.Vec.len bv.params > 8#usize
                    · simp only [h8, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
                    · simp only [h8, ↓reduceIte] at h
                      rcases ok_bind_pair_elim h with ⟨o1, am3, ho1', h⟩
                      have hmr := read_abi_call_args_mono ho1'
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hmr, rfl⟩
                      | some v =>
                          simp only [] at h
                          rcases ok_bind_elim h with ⟨bv, _, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
                          rcases ok_bind_pair_elim h with ⟨i6, am4, hi6, h⟩; rcases ok_bind_pair_elim h with ⟨_, _, hbm, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                          exact ⟨Nat.le_trans hmr (intern64_mono hi6), by rw [(vec_index_mut_ok hbm).2.2 i6, List.length_set]; exact clobber_caller_saved_len hRegsLen hs2⟩

private theorem sym_step_call_spec {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {progLen pcIdx : Std.Usize} {imm26 : Std.U32} {allowEffects : Bool}
    {st st1 : RA64SymMach} {ok1 : Bool}
    (hBnd : a1.nodes.val.length < 4294967296)
    (hEffBnd : st.effects.val.length < 4294967296)
    (hRegsLen : st.regs.val.length ≤ 32)
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : progLen.val < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_call a m plan progLen pcIdx imm26 allowEffects st = ok (ok1, a1, st1)) :
    (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
      symStepCall (liftSym64Arena a) (liftModuleV2 m) (liftAArch64Plan plan)
        progLen.val pcIdx.val (u32ToUInt32 imm26) allowEffects (liftSymMachState st) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_call at h
  unfold symStepCall
  cases allowEffects with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
  | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, lift, bind_ok] at h ⊢
      rcases ok_bind_elim h with ⟨s26, hs26, h⟩
      set targetIdx := core.num.U64.wrapping_add (UScalar.cast .U64 pcIdx) s26 with htiDef
      have htiEq : u64ToUInt64 targetIdx = UInt64.ofNat pcIdx.val + sext26 (u32ToUInt32 imm26) := by
        rw [htiDef, u64ToUInt64_wrapping_add, u64ToUInt64_cast_usize, sext26_spec imm26 hs26]
      have htiNat : targetIdx.val = (UInt64.ofNat pcIdx.val + sext26 (u32ToUInt32 imm26)).toNat := by
        rw [← htiEq]; rfl
      by_cases hge : targetIdx ≥ UScalar.cast .U64 progLen
      · have hge' : (UInt64.ofNat pcIdx.val + sext26 (u32ToUInt32 imm26)).toNat ≥ progLen.val := by
          have : (UScalar.cast .U64 progLen).val ≤ targetIdx.val := hge
          rw [u64_cast_usize_val, htiNat] at this; exact this
        simp only [hge, hge', ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      · have hge' : ¬((UInt64.ofNat pcIdx.val + sext26 (u32ToUInt32 imm26)).toNat ≥ progLen.val) := by
          intro h'; apply hge; show (UScalar.cast .U64 progLen).val ≤ targetIdx.val; rw [u64_cast_usize_val, htiNat]; exact h'
        simp only [hge, hge', ↓reduceIte] at h ⊢
        have htiLt32 : targetIdx.val < 4294967296 := Nat.lt_trans (Nat.lt_of_not_ge (by rwa [htiNat])) hProgLen
        have hti32 : (UScalar.cast .U32 targetIdx).val = (UInt64.ofNat pcIdx.val + sext26 (u32ToUInt32 imm26)).toNat := by
          rw [← htiNat]
          change (UScalar.cast .U32 targetIdx).bv.toNat = targetIdx.bv.toNat
          rw [UScalar.cast_bv_eq .U32, BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (show targetIdx.val < 2 ^ 32 from htiLt32)
        rcases ok_bind_elim h with ⟨o, ho, h⟩
        have hf := find_callee_by_entry_spec hFuncsLen (by simpa [vec_deref_eq] using ho)
        simp only [vec_slice_val, hti32] at hf
        rw [show (liftAArch64Plan plan).funcs = plan.funcs.val.map liftAArch64FuncPlan from rfl, ← hf]
        cases o with
        | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
        | some c =>
            simp only [Option.map_some] at h ⊢
            have hcv := u32_cast_usize_val c
            by_cases hcge : UScalar.cast .Usize c ≥ alloc.vec.Vec.len m.functions
            · have hgeM : m.functions.val.length ≤ c.val := by
                have : (alloc.vec.Vec.len m.functions).val ≤ (UScalar.cast .Usize c).val := hcge
                rwa [vec_len_val, hcv] at this
              simp only [hcge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
              rw [← h.1]; simp [liftModuleV2, List.getElem?_eq_none hgeM]
            · simp only [hcge, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨fv, hfv, h⟩
              have ⟨_, hgF⟩ := vec_index_ok hfv; rw [hcv] at hgF
              rw [show (liftModuleV2 m).functions[c.val]? = some (liftFunctionV2 fv) from by
                simp only [liftModuleV2, List.getElem?_map, hgF]; rfl]
              dsimp only
              rcases ok_bind_elim h with ⟨emp, hemp, h⟩
              have hemp' : emp = fv.blocks.val.isEmpty := by
                rw [alloc.vec.Vec.is_empty] at hemp; simp only [ok.injEq] at hemp
                rw [← hemp]; cases hbv : fv.blocks.val <;> simp [hbv]
              cases emp with
              | true =>
                  have hnil : fv.blocks.val = [] := List.isEmpty_iff.mp hemp'.symm
                  simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
                  rw [← h.1]; simp [liftFunctionV2, hnil]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨bv, hbv, h⟩
                  have ⟨_, hgB⟩ := vec_index_ok hbv
                  have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgB
                  rw [show (liftFunctionV2 fv).blocks[0]? = some (liftBlockV2 bv) from by
                    simp only [liftFunctionV2, List.getElem?_map, hgB]; rfl]
                  dsimp only
                  have hargLen : (liftBlockV2 bv).params.length = (alloc.vec.Vec.len bv.params).val := by
                    simp [liftBlockV2, u32sToNatList]
                  have htail : ∀ (am : RSym64Arena) (startReg : Std.U8) (maxCnt : Nat),
                      startReg.val + maxCnt < 256 →
                      (alloc.vec.Vec.len bv.params).val ≤ maxCnt →
                      ((do
                        let (o1, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args am st startReg (alloc.vec.Vec.len bv.params)
                        match o1 with
                        | none => ok (false, arena1, st)
                        | some v => do
                          let k ← lift (UScalar.cast .U32 (alloc.vec.Vec.len st.effects))
                          let v1 ← alloc.vec.Vec.push st.effects (magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64MachEffect.Call c v)
                          let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut st.regs)
                          let s2 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved s1
                          let (i6, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 arena1 (magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.Eff k)
                          let v2 := deref_mut_back s2
                          let i7 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0)
                          let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i7
                          let v3 := index_mut_back i6
                          ok (true, arena2, { st with regs := v3, effects := v1, flags := none })) = ok (ok1, a1, st1)) →
                      (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
                        (match readAbiCallArgs (liftSym64Arena am) (liftSymMachState st) startReg.val (liftBlockV2 bv).params.length with
                         | none => none
                         | some (n2, callArgs) =>
                             let (n3, effId) := intern64 n2 (.eff (liftSymMachState st).effects.length)
                             let regs2 := (clobberCallerSaved (liftSymMachState st).regs).set regX0 effId
                             some (n3, { liftSymMachState st with regs := regs2, effects := (liftSymMachState st).effects ++ [.call c.val callArgs], flags := none })) := by
                    intro am startReg maxCnt hOv hLe ht
                    rcases ok_bind_pair_elim ht with ⟨o1, am1, ho1, ht⟩
                    have hmR : am1.nodes.val.length ≤ a1.nodes.val.length := by
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                      | some v =>
                          simp only [lift, bind_ok] at ht
                          rcases ok_bind_elim ht with ⟨_, _, ht⟩
                          rcases ok_bind_elim ht with ⟨_, _, ht⟩
                          rcases ok_bind_pair_elim ht with ⟨i6, am2, hi6, ht⟩
                          rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩
                          simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                          exact intern64_mono hi6
                    have hrA := read_abi_call_args_spec (Nat.lt_of_le_of_lt hmR hBnd) (by omega) ho1
                    rw [hargLen, ← hrA]
                    cases o1 with
                    | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at ht ⊢; rw [← ht.1]; rfl
                    | some v =>
                        simp only [Option.map_some, lift, bind_ok] at ht ⊢
                        rcases ok_bind_elim ht with ⟨v1, hv1, ht⟩
                        rcases ok_bind_elim ht with ⟨s2, hs2, ht⟩
                        rcases ok_bind_pair_elim ht with ⟨i6, am2, hi6, ht⟩
                        rcases ok_bind_pair_elim ht with ⟨_, back, hbm, ht⟩
                        simp only [ok.injEq, Prod.mk.injEq] at ht
                        rw [← ht.1, ← ht.2.1, ← ht.2.2]
                        have hkv : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length := by
                          rw [usize_cast_u32_val (by rw [vec_len_val]; exact hEffBnd), vec_len_val]
                        have hin := intern64_spec (by rw [ht.2.1]; exact hBnd) hi6
                        simp only [liftSym64, hkv] at hin
                        have hcl := clobber_caller_saved_spec hRegsLen hs2
                        have hbm_upd := (vec_index_mut_ok hbm).2.2 i6
                        have hx0v : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0).val = regX0 := by
                          rw [u8_cast_usize_val, reg_x0_val]
                        have hlenEff : (liftSymMachState st).effects.length = st.effects.val.length := by simp [liftSymMachState]
                        rw [hlenEff, ← hin]
                        simp only [liftSymMachState, vec_push_ok hv1, List.map_append, List.map_singleton,
                          liftA64MachEffect, hbm_upd, u32sToNatList, List.map_set, hx0v]
                        exact congrArg (fun r => some (liftSym64Arena am2, SymMachState.mk (r.set regX0 i6.val) (st.spills.val.map (·.val)) (st.effects.val.map liftA64MachEffect ++ [.call c.val (v.val.map (·.val))]) none)) hcl
                  by_cases hmem : m.mem_size > 0#u32
                  · have hmem' : (liftModuleV2 m).memSize > 0 := by show m.mem_size.val > 0; exact (uscalar_lt_iff _ _).mp hmem
                    simp only [hmem, hmem', ↓reduceIte] at h ⊢
                    have htest := h
                    rcases ok_bind_pair_elim htest with ⟨o1, am1, ho1, h1⟩
                    rcases ok_bind_pair_elim h1 with ⟨am2, isMb, hmb, h2⟩
                    cases o1 with
                    | none =>
                        simp only [ok.injEq, Prod.mk.injEq] at hmb h2 ⊢
                        have hi : isMb = false := hmb.2.symm
                        rw [hi] at h2; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2
                        have hr0 := read_sym_reg_spec (by rw [hmb.1, h2.2.1]; exact hBnd) ho1
                        rw [reg_x0_val] at hr0; rw [← hr0]; simp [← h2.1]
                    | some id =>
                        rcases ok_bind_elim hmb with ⟨o2, ho2, hmb⟩
                        have hg2 := get_sym64_spec (alloc.vec.Vec.deref am1.nodes) id ho2
                        simp only [vec_deref_eq, vec_slice_val] at hg2
                        have hlook : (liftSym64Arena am1)[id.val]? = o2.map liftSym64 := by
                          unfold liftSym64Arena; simp only [List.getElem?_map, hg2]
                        have hmbPair : am2 = am1 ∧ isMb = (match o2 with | some .MemBase => true | _ => false) := by
                          cases o2 with
                          | none => simp only [bind_ok, ok.injEq, Prod.mk.injEq] at hmb; exact ⟨hmb.1.symm, hmb.2.symm⟩
                          | some s2 => cases s2 <;> (simp only [bind_ok, ok.injEq, Prod.mk.injEq] at hmb; exact ⟨hmb.1.symm, hmb.2.symm⟩)
                        have hmb' := hmbPair.2
                        rw [hmbPair.1] at h2
                        have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
                          cases isMb with
                          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]
                          | true =>
                              simp only [↓reduceIte] at h2
                              by_cases h7 : alloc.vec.Vec.len bv.params > 7#usize
                              · simp only [h7, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]
                              · simp only [h7, ↓reduceIte] at h2
                                rcases ok_bind_pair_elim h2 with ⟨o3, am3, ho3, h2⟩
                                have hmR := read_abi_call_args_mono ho3
                                cases o3 with
                                | none => simp only [ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]; exact hmR
                                | some _ =>
                                    simp only [] at h2
                                    rcases ok_bind_elim h2 with ⟨_, _, h2⟩; rcases ok_bind_elim h2 with ⟨_, _, h2⟩
                                    rcases ok_bind_pair_elim h2 with ⟨_, _, hi6, h2⟩; rcases ok_bind_pair_elim h2 with ⟨_, _, _, h2⟩
                                    simp only [ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]
                                    exact Nat.le_trans hmR (intern64_mono hi6)
                        have hr0 := read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho1
                        rw [reg_x0_val] at hr0; rw [← hr0]
                        simp only [Option.map_some, hlook] at h2 ⊢
                        cases o2 with
                        | none =>
                            rw [hmb'] at h2; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2 ⊢; rw [← h2.1]; rfl
                        | some n0 =>
                            cases n0 <;> try (rw [hmb'] at h2; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2 ⊢; rw [← h2.1]; rfl)
                            rw [hmb'] at h2; simp only [↓reduceIte] at h2 ⊢
                            by_cases h7 : alloc.vec.Vec.len bv.params > 7#usize
                            · have h7' : ¬((liftBlockV2 bv).params.length ≤ 7) := by rw [hargLen]; exact Nat.not_le_of_gt h7
                              simp only [h7, h7', ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2 ⊢; rw [← h2.1]; rfl
                            · have h7v : (alloc.vec.Vec.len bv.params).val ≤ 7 := Nat.le_of_not_lt h7
                              have h7' : (liftBlockV2 bv).params.length ≤ 7 := by rwa [hargLen]
                              simp only [h7, h7', ↓reduceIte] at h2 ⊢
                              rcases ok_bind_pair_elim h2 with ⟨o3, am3, ho3, h2⟩
                              have hmR := read_abi_call_args_mono ho3
                              have hBnd3 : am3.nodes.val.length < 4294967296 := by
                                have hm32 : am3.nodes.val.length ≤ a1.nodes.val.length := by
                                  cases o3 with
                                  | none => simp only [ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]
                                  | some _ =>
                                      simp only [] at h2
                                      rcases ok_bind_elim h2 with ⟨_, _, h2⟩; rcases ok_bind_elim h2 with ⟨_, _, h2⟩
                                      rcases ok_bind_pair_elim h2 with ⟨_, _, hi6, h2⟩; rcases ok_bind_pair_elim h2 with ⟨_, _, _, h2⟩
                                      simp only [ok.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]; exact intern64_mono hi6
                                exact Nat.lt_of_le_of_lt hm32 hBnd
                              have hrA := read_abi_call_args_spec hBnd3 (by rw [reg_x1_val]; change 1 + (alloc.vec.Vec.len bv.params).val < 256; omega) ho3
                              rw [reg_x1_val] at hrA; simp only [Option.map_some, liftSym64]; rw [hargLen, ← hrA]
                              cases o3 with
                              | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h2 ⊢; rw [← h2.1]; rfl
                              | some v =>
                                  simp only [Option.map_some] at h2 ⊢
                                  rcases ok_bind_elim h2 with ⟨v1, hv1, h2⟩; rcases ok_bind_elim h2 with ⟨s2, hs2, h2⟩
                                  rcases ok_bind_pair_elim h2 with ⟨i6, am4, hi6, h2⟩; rcases ok_bind_pair_elim h2 with ⟨_, back, hbm, h2⟩
                                  simp only [ok.injEq, Prod.mk.injEq] at h2
                                  rw [← h2.1, ← h2.2.1, ← h2.2.2]
                                  have hcl := clobber_caller_saved_spec hRegsLen hs2
                                  have hi6' := intern64_spec (by rw [h2.2.1]; exact hBnd) hi6
                                  simp only [liftSym64, usize_cast_u32_val (show st.effects.len.val < 4294967296 from by rwa [vec_len_val])] at hi6'
                                  rw [show st.effects.len.val = st.effects.val.length from vec_len_val _] at hi6'
                                  simp only [liftSymMachState, List.length_map]
                                  rw [← hi6']
                                  have hv1' := vec_push_ok hv1
                                  have hbm' := (vec_index_mut_ok hbm).2.2 i6
                                  simp only [u32sToNatList, hv1', hbm', u8_cast_usize_val, reg_x0_val,
                                    List.map_append, List.map_singleton, List.map_set, liftA64MachEffect,
                                    Option.map_none, ↓reduceIte]
                                  rw [show ({ slice := s2 } : alloc.vec.Vec Std.U32).val = s2.val from rfl,
                                      show List.map (fun x => x.val) s2.val = u32sToNatList s2.val from rfl,
                                      show u32sToNatList s2.val = clobberCallerSaved (u32sToNatList st.regs.val) from by
                                        simpa [u32sToNatList, vec_deref_eq, vec_slice_val] using hcl]
                                  rfl
                  · have hmem' : ¬((liftModuleV2 m).memSize > 0) := by intro h'; apply hmem; exact (uscalar_lt_iff _ _).mpr h'
                    simp only [hmem, hmem', ↓reduceIte] at h ⊢
                    by_cases h8 : alloc.vec.Vec.len bv.params > 8#usize
                    · have h8' : ¬((liftBlockV2 bv).params.length ≤ 8) := by rw [hargLen]; exact Nat.not_le_of_gt h8
                      simp only [h8, h8', ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
                    · have h8v : (alloc.vec.Vec.len bv.params).val ≤ 8 := Nat.le_of_not_lt h8
                      have h8' : (liftBlockV2 bv).params.length ≤ 8 := by rwa [hargLen]
                      simp only [h8, h8', ↓reduceIte] at h ⊢
                      rcases ok_bind_pair_elim h with ⟨o1, am1, ho1', h⟩
                      have hmR := read_abi_call_args_mono ho1'
                      have harg8 : (liftBlockV2 bv).params.length = (alloc.vec.Vec.len bv.params).val := hargLen
                      have hBnd1 : am1.nodes.val.length < 4294967296 := by
                        have hm12 : am1.nodes.val.length ≤ a1.nodes.val.length := by
                          cases o1 with
                          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
                          | some _ =>
                              simp only [] at h
                              rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                              rcases ok_bind_pair_elim h with ⟨_, _, hi6, h⟩; rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
                              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact intern64_mono hi6
                        exact Nat.lt_of_le_of_lt hm12 hBnd
                      have hrA := read_abi_call_args_spec hBnd1 (by rw [reg_x0_val]; change 0 + (alloc.vec.Vec.len bv.params).val < 256; omega) ho1'
                      rw [reg_x0_val] at hrA; rw [harg8, ← hrA]
                      cases o1 with
                      | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
                      | some v =>
                          simp only [Option.map_some] at h ⊢
                          rcases ok_bind_elim h with ⟨v1, hv1, h⟩; rcases ok_bind_elim h with ⟨s2, hs2, h⟩
                          rcases ok_bind_pair_elim h with ⟨i6, am2, hi6, h⟩; rcases ok_bind_pair_elim h with ⟨_, back, hbm, h⟩
                          simp only [ok.injEq, Prod.mk.injEq] at h
                          rw [← h.1, ← h.2.1, ← h.2.2]
                          have hkv : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length := by
                            rw [usize_cast_u32_val (by rw [vec_len_val]; exact hEffBnd), vec_len_val]
                          have hin := intern64_spec (by rw [h.2.1]; exact hBnd) hi6
                          simp only [liftSym64, hkv] at hin
                          have hcl := clobber_caller_saved_spec hRegsLen hs2
                          have hbm_upd := (vec_index_mut_ok hbm).2.2 i6
                          have hx0v : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0).val = regX0 := by
                            rw [u8_cast_usize_val, reg_x0_val]
                          have hlenEff : (liftSymMachState st).effects.length = st.effects.val.length := by simp [liftSymMachState]
                          rw [hlenEff, ← hin]
                          simp only [liftSymMachState, vec_push_ok hv1, List.map_append, List.map_singleton,
                            liftA64MachEffect, hbm_upd, u32sToNatList, List.map_set, hx0v]
                          exact congrArg (fun r => some (liftSym64Arena am2, SymMachState.mk (r.set regX0 i6.val) (st.spills.val.map (·.val)) (st.effects.val.map liftA64MachEffect ++ [.call c.val (v.val.map (·.val))]) none)) hcl

private theorem sym_step_instr_mono {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {progLen pcIdx : Std.Usize} {instr : RA64Instr}
    {allowEffects allowX28 : Bool} {st st1 : RA64SymMach} {ok1 : Bool}
    (hRegsLen : st.regs.val.length ≤ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr a m plan fplan progLen pcIdx instr allowEffects allowX28 st = ok (ok1, a1, st1)) :
    a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr at h
  cases instr with
  | Movz sf rd imm16 hw =>
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      | true =>
          simp only [↓reduceIte] at h
          cases sf with
          | true =>
              simp only [↓reduceIte, lift, bind_ok] at h
              rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_pair_elim h with ⟨_, a', hi, h⟩
              rcases ok_bind_elim h with ⟨st', hst', h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
              exact ⟨c64_mono hi, write_sym_reg_regs_len hst'⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hw2 : hw ≥ 2#u8
              · simp only [hw2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
              · simp only [hw2, ↓reduceIte, lift, bind_ok] at h
                rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                rcases ok_bind_pair_elim h with ⟨_, a', hi, h⟩
                rcases ok_bind_elim h with ⟨st', hst', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                exact ⟨c64_mono hi, write_sym_reg_regs_len hst'⟩
  | Movk sf rd imm16 hw =>
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      | true =>
          simp only [↓reduceIte] at h
          have hmt : ∀ (ht : (do
              let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rd
              match o with
              | none => ok (false, arena1, st)
              | some id => do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.get_sym64 (alloc.vec.Vec.deref arena1.nodes) id
                let o2 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.is_const_sym64 o1
                match o2 with
                | none => ok (false, arena1, st)
                | some v => do
                  let shift ← (UScalar.cast .U32 hw) * 16#u32
                  let i1 ← 65535#u64 <<< shift
                  let i4 ← (UScalar.cast .U64 imm16) <<< shift
                  let val ← if sf then ok ((v &&& (~~~ i1)) ||| i4) else ok (((v &&& (~~~ i1)) ||| i4) &&& 4294967295#u64)
                  let (id1, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 val
                  let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd id1
                  ok (true, arena2, st1)) = ok (ok1, a1, st1)),
              a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
            intro ht
            rcases ok_bind_pair_elim ht with ⟨o, am1, ho, ht⟩
            have hm1 := read_sym_reg_mono ho
            cases o with
            | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]; exact ⟨hm1, rfl⟩
            | some id =>
                rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨o2, _, ht⟩
                cases o2 with
                | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]; exact ⟨hm1, rfl⟩
                | some v =>
                    simp only [] at ht
                    rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨_, _, ht⟩
                    rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨_, _, ht⟩
                    rcases ok_bind_pair_elim ht with ⟨_, am2, hi, ht⟩
                    rcases ok_bind_elim ht with ⟨st', hst', ht⟩
                    simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]
                    exact ⟨Nat.le_trans hm1 (c64_mono hi), write_sym_reg_regs_len hst'⟩
          cases sf with
          | true =>
              simp only [↓reduceIte, lift, bind_ok] at h
              rcases ok_bind_pair_elim h with ⟨o, am1, ho, h⟩
              have hm1 := read_sym_reg_mono ho
              cases o with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
              | some _ =>
                  rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨o2, _, h⟩
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
                  | some _ =>
                      simp only [] at h
                      rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                      rcases ok_bind_elim h with ⟨_, _, h⟩
                      rcases ok_bind_pair_elim h with ⟨_, am2, hi, h⟩
                      rcases ok_bind_elim h with ⟨st', hst', h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                      exact ⟨Nat.le_trans hm1 (c64_mono hi), write_sym_reg_regs_len hst'⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hw2 : hw ≥ 2#u8
              · simp only [hw2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
              · simp only [hw2, ↓reduceIte, lift, bind_ok] at h
                rcases ok_bind_pair_elim h with ⟨o, am1, ho, h⟩
                have hm1 := read_sym_reg_mono ho
                cases o with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
                | some _ =>
                    rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨o2, _, h⟩
                    cases o2 with
                    | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
                    | some _ =>
                        simp only [] at h
                        rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                        rcases ok_bind_elim h with ⟨_, _, h⟩
                        rcases ok_bind_pair_elim h with ⟨_, am2, hi, h⟩
                        rcases ok_bind_elim h with ⟨st', hst', h⟩
                        simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                        exact ⟨Nat.le_trans hm1 (c64_mono hi), write_sym_reg_regs_len hst'⟩
  | OrrReg sf rd rn rm | AndReg sf rd rn rm | EorReg sf rd rn rm
  | AddReg sf rd rn rm | SubReg sf rd rn rm | Lslv sf rd rn rm
  | Lsrv sf rd rn rm | Asrv sf rd rn rm =>
      rcases ok_bind_elim h with ⟨op, _, h⟩; exact sym_step_rr_mono h
  | SubsReg sf rd rn rm =>
      by_cases hzr : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · simp only [hzr, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      · simp only [hzr, bne_iff_ne, ↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
        have hm1 := read_sym_reg_mono ho1
        cases o1 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
        | some x =>
            rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
            have hm2 := read_sym_reg_mono ho2
            cases o2 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 hm2, rfl⟩
            | some y => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_trans hm1 hm2, rfl⟩
  | AddExtUxtw rd rn rm =>
      by_cases h1 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
        · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
        · simp only [h2, ↓reduceIte] at h; exact sym_step_rr_mono h
  | Csinc _ rd rn rm cond =>
      by_cases h1 : rn ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      · simp only [h1, bne_iff_ne, ne_eq, ↓reduceIte] at h
        by_cases h2 : rm ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
        · simp only [h2, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
        · simp only [h2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨b, _, h⟩
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
          | true =>
              simp only [↓reduceIte] at h
              cases hfl : st.flags with
              | none => simp only [hfl, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
              | some c =>
                  simp only [hfl] at h
                  rcases ok_bind_elim h with ⟨o, _, h⟩
                  cases o with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
                  | some op =>
                      rcases ok_bind_pair_elim h with ⟨_, a', hi, h⟩
                      rcases ok_bind_elim h with ⟨st', hst', h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                      exact ⟨mk_op64_mono hi, write_sym_reg_regs_len hst'⟩
  | Sbfm sf rd rn immr imms =>
      by_cases h1 : immr ≠ 0#u8
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      · simp only [h1, bne_iff_ne, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b, _, h⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
        | true =>
            simp only [↓reduceIte] at h
            have hsx : ∀ (op : RA64AluOp) (ht : (do
                let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rn
                match o with
                | none => ok (false, arena1, st)
                | some x => do
                  let (zero, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 0#u64
                  let (v, arena3) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 arena2 op x zero
                  let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v
                  ok (true, arena3, st1)) = ok (ok1, a1, st1)),
                a.nodes.val.length ≤ a1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
              intro op ht
              rcases ok_bind_pair_elim ht with ⟨o, am1, ho, ht⟩
              have hm1 := read_sym_reg_mono ho
              cases o with
              | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]; exact ⟨hm1, rfl⟩
              | some x =>
                  rcases ok_bind_pair_elim ht with ⟨_, am2, hc, ht⟩
                  rcases ok_bind_pair_elim ht with ⟨_, am3, hm, ht⟩
                  rcases ok_bind_elim ht with ⟨st', hst', ht⟩
                  simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1, ← ht.2.2]
                  exact ⟨Nat.le_trans hm1 (Nat.le_trans (c64_mono hc) (mk_op64_mono hm)), write_sym_reg_regs_len hst'⟩
            cases sf
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              split at h
              · exact hsx _ h
              · exact hsx _ h
              · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
            · simp only [↓reduceIte] at h
              split at h
              · exact hsx _ h
              · exact hsx _ h
              · exact hsx _ h
              · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | Ldrb rt rn | Ldrh rt rn | LdrW rt rn | LdrsbW rt rn
  | LdrshW rt rn | LdrsbX rt rn | LdrshX rt rn | LdrswX rt rn =>
      exact sym_step_mem_load_mono h
  | Strb rt rn | Strh rt rn | StrW rt rn =>
      exact sym_step_mem_store_mono h
  | LdrXImm rt rn imm12 =>
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [hsp, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b, _, h⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
        | true =>
            simp only [↓reduceIte, lift, bind_ok] at h
            by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
            · simp only [hs, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨v, _, h⟩
              by_cases hv : v = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
              · simp only [hv, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
              · simp only [hv, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨st', hst', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]
                exact ⟨Nat.le_refl _, write_sym_reg_regs_len hst'⟩
      · simp only [hsp, ↓reduceIte] at h
        by_cases h0 : imm12 = 0#u16
        · simp only [h0, ↓reduceIte] at h; exact sym_step_mem_load_mono h
        · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | StrXImm rt rn imm12 =>
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [hsp, ↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o, am1, ho, h⟩
        have hm1 := read_sym_reg_mono ho
        cases o with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
        | some x =>
            simp only [lift, bind_ok] at h
            by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
            · simp only [hs, ↓reduceIte] at h
              rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨hm1, rfl⟩
      · simp only [hsp, ↓reduceIte] at h
        by_cases h0 : imm12 = 0#u16
        · simp only [h0, ↓reduceIte] at h; exact sym_step_mem_store_mono h
        · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | Bl imm26 => exact sym_step_call_mono hRegsLen h
  | _ => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl⟩

private theorem sym_step_instr_spec {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {progLen pcIdx : Std.Usize} {instr : RA64Instr}
    {allowEffects allowX28 : Bool} {st st1 : RA64SymMach} {ok1 : Bool}
    (hBnd : a1.nodes.val.length < 4294967296)
    (hEffBnd : st.effects.val.length < 4294967296)
    (hRegsLen : st.regs.val.length ≤ 32)
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : progLen.val < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr a m plan fplan progLen pcIdx instr allowEffects allowX28 st = ok (ok1, a1, st1)) :
    (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
      symStepInstr (liftSym64Arena a) (liftModuleV2 m) (liftAArch64Plan plan)
        (liftAArch64FuncPlan fplan) progLen.val pcIdx.val (liftA64Instr instr)
        allowEffects allowX28 (liftSymMachState st) := by
  have hmemEq : decide (m.mem_size > 0#u32) = decide ((liftModuleV2 m).memSize > 0) :=
    Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq, liftModuleV2])
  have hspIff : ∀ r : Std.U8, (r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP) ↔ r.val = regSp := fun r =>
    ⟨fun e => by rw [e, reg_sp_val], fun e => UScalar.eq_of_val_eq (by rw [e, reg_sp_val])⟩
  have hzrIff : ∀ r : Std.U8, (r = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR) ↔ r.val = regZr := fun r =>
    ⟨fun e => by rw [e, reg_zr_val], fun e => UScalar.eq_of_val_eq (by rw [e, reg_zr_val])⟩
  have hmaskSf : ∀ (sf : Bool) (x : Std.U64),
      u64ToUInt64 (if sf then x else x &&& 4294967295#u64) = maskSf sf (u64ToUInt64 x) := fun sf x => by
    cases sf with
    | true => rfl
    | false =>
        have hmask32 : ∀ (x : Std.U64), (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := fun x => by
          change (x.bv &&& (4294967295 : BitVec 64)).toNat = x.bv.toNat % 2 ^ 32
          rw [BitVec.toNat_and]
          exact Nat.and_two_pow_sub_one_eq_mod x.bv.toNat 32
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have hL : (u64ToUInt64 (x &&& 4294967295#u64)).toBitVec.toNat = x.val % 2 ^ 32 := by
          change (x &&& 4294967295#u64).val = x.val % 2 ^ 32; exact hmask32 x
        have hR : (maskSf false (u64ToUInt64 x)).toBitVec.toNat = x.val % 2 ^ 32 := by
          simp [maskSf, u64ToUInt64, zext32]; change x.val &&& (2 ^ 32 - 1) = x.val % 2 ^ 32
          exact Nat.and_two_pow_sub_one_eq_mod x.val 32
        exact hL.trans hR.symm
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr at h
  cases instr with
  | Movz sf rd imm16 hw =>
      unfold symStepInstr; simp only [liftA64Instr]
      rcases ok_bind_elim h with ⟨b, hb, h⟩
      have hb' := reg_writable_spec rd (alloc.vec.Vec.deref fplan.saved_regs) (decide (m.mem_size > 0#u32)) allowX28 hb
      simp only [vec_deref_eq, vec_slice_val, hmemEq] at hb'
      rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
          have htail : ∀ (hwLt : hw.val < 4)
              (ht : (do
                let i ← lift (UScalar.cast .U64 imm16)
                let i1 ← lift (UScalar.cast .U32 hw)
                let i2 ← i1 * 16#u32
                let raw ← i <<< i2
                let val ← if sf then ok raw else ok (raw &&& 4294967295#u64)
                let (id, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 a val
                let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd id
                ok (true, arena1, st1)) = ok (ok1, a1, st1)),
              (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
                (let (n1, id) := c64 (liftSym64Arena a) (maskSf sf ((u16ToUInt16 imm16).toUInt64 <<< UInt64.ofNat (hw.val * 16)))
                 some (n1, writeSymReg (liftSymMachState st) rd.val id)) := by
            intro hwLt ht
            simp only [lift, bind_ok] at ht
            rcases ok_bind_elim ht with ⟨i2, hi2, ht⟩
            rcases ok_bind_elim ht with ⟨raw, hraw, ht⟩
            rcases ok_bind_elim ht with ⟨val, hval, ht⟩
            rcases ok_bind_pair_elim ht with ⟨id, am1, hid, ht⟩
            rcases ok_bind_elim ht with ⟨st', hst', ht⟩
            simp only [ok.injEq, Prod.mk.injEq] at ht
            rw [← ht.1, ← ht.2.1, ← ht.2.2]
            have hi2v : i2.val = hw.val * 16 := by
              rw [uscalar_mul_ok hi2]
              change (UScalar.cast .U32 hw).bv.toNat * 16 = _
              rw [UScalar.cast_bv_eq .U32, BitVec.toNat_setWidth, show hw.bv.toNat = hw.val from rfl,
                Nat.mod_eq_of_lt (show hw.val < 2 ^ UScalarTy.U32.numBits by have := hw.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)]
            have hrawEq : u64ToUInt64 raw = (u16ToUInt16 imm16).toUInt64 <<< UInt64.ofNat (hw.val * 16) := by
              have ⟨_, hsh⟩ := u64_shl_u32_eq hraw
              rw [hsh]
              have hshEq : (u32ToUInt32 i2).toUInt64 = UInt64.ofNat (hw.val * 16) := by
                apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                change (i2.bv.setWidth 64).toNat = (hw.val * 16) % 2 ^ 64
                rw [BitVec.toNat_setWidth, show i2.bv.toNat = i2.val from rfl,
                  Nat.mod_eq_of_lt (Nat.lt_trans i2.hBounds (by decide)), hi2v]
                exact (Nat.mod_eq_of_lt (by omega)).symm
              have hcast16 : u64ToUInt64 (UScalar.cast .U64 imm16) = (u16ToUInt16 imm16).toUInt64 := by
                apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                simp [u64ToUInt64, u16ToUInt16, UScalar.cast_bv_eq, BitVec.toNat_setWidth]
              rw [hshEq, hcast16]
            have hvalEq : u64ToUInt64 val = maskSf sf ((u16ToUInt16 imm16).toUInt64 <<< UInt64.ofNat (hw.val * 16)) := by
              cases sf <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at hval <;> rw [← hval, ← hrawEq]
              · exact hmaskSf false raw
              · rfl
            have hc := c64_spec (by rw [ht.2.1]; exact hBnd) hid
            rw [hvalEq] at hc; simp only [↓reduceIte]; rw [← hc, write_sym_reg_spec hst']
          cases sf with
          | true =>
              simp only [↓reduceIte, Bool.not_true, Bool.false_and] at h ⊢
              simp only [lift, bind_ok] at h
              rcases ok_bind_elim h with ⟨i2, hi2, h'⟩
              rcases ok_bind_elim h' with ⟨raw, hraw, _⟩
              have hi2v : i2.val = hw.val * 16 := by
                rw [uscalar_mul_ok hi2]
                change (UScalar.cast .U32 hw).bv.toNat * 16 = _
                rw [UScalar.cast_bv_eq .U32, BitVec.toNat_setWidth, show hw.bv.toNat = hw.val from rfl,
                  Nat.mod_eq_of_lt (show hw.val < 2 ^ UScalarTy.U32.numBits by have := hw.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)]
              have hw4 : hw.val < 4 := by have := (u64_shl_u32_eq hraw).1; omega
              exact htail hw4 (by simpa [lift, bind_ok] using h)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at h ⊢
              by_cases hw2 : hw ≥ 2#u8
              · have hw2' : hw.val ≥ 2 := hw2
                simp only [hw2, hw2', ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
              · have hw2' : ¬(hw.val ≥ 2) := hw2
                simp only [hw2, hw2', ↓reduceIte] at h ⊢
                exact htail (by omega) h
  | Movk sf rd imm16 hw =>
      unfold symStepInstr; simp only [liftA64Instr]
      rcases ok_bind_elim h with ⟨b, hb, h⟩
      have hb' := reg_writable_spec rd (alloc.vec.Vec.deref fplan.saved_regs) (decide (m.mem_size > 0#u32)) allowX28 hb
      simp only [vec_deref_eq, vec_slice_val, hmemEq] at hb'
      rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
          have htail : ∀ (hwLt : hw.val < 4)
              (ht : (do
                let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rd
                match o with
                | none => ok (false, arena1, st)
                | some id => do
                  let o1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.get_sym64 (alloc.vec.Vec.deref arena1.nodes) id
                  let o2 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.is_const_sym64 o1
                  match o2 with
                  | none => ok (false, arena1, st)
                  | some v => do
                    let i ← lift (UScalar.cast .U32 hw)
                    let shift ← i * 16#u32
                    let i1 ← 65535#u64 <<< shift
                    let clear ← lift (~~~ i1)
                    let i2 ← lift (v &&& clear)
                    let i3 ← lift (UScalar.cast .U64 imm16)
                    let i4 ← i3 <<< shift
                    let next ← lift (i2 ||| i4)
                    let val ← if sf then ok next else ok (next &&& 4294967295#u64)
                    let (id1, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 val
                    let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd id1
                    ok (true, arena2, st1)) = ok (ok1, a1, st1)),
              (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
                (match readSymReg (liftSym64Arena a) (liftSymMachState st) rd.val with
                 | none => none
                 | some (n1, prevId) =>
                     match isConstSym64 n1[prevId]? with
                     | none => none
                     | some prev =>
                         let shift := UInt64.ofNat (hw.val * 16)
                         let clear := ~~~((0xFFFF : UInt64) <<< shift)
                         let next := (prev &&& clear) ||| ((u16ToUInt16 imm16).toUInt64 <<< shift)
                         let (n2, id) := c64 n1 (maskSf sf next)
                         some (n2, writeSymReg (liftSymMachState st) rd.val id)) := by
            intro hwLt ht
            rcases ok_bind_pair_elim ht with ⟨o, am1, ho, ht⟩
            have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
              cases o with
              | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
              | some id =>
                  rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨o2, _, ht⟩
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                  | some v =>
                      simp only [lift, bind_ok] at ht
                      rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨_, _, ht⟩
                      rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨_, _, ht⟩
                      rcases ok_bind_pair_elim ht with ⟨_, am2, hi, ht⟩
                      rcases ok_bind_elim ht with ⟨_, _, ht⟩
                      simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]; exact c64_mono hi
            rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho]
            cases o with
            | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at ht ⊢; rw [← ht.1]; rfl
            | some id =>
                simp only [Option.map_some] at ht ⊢
                rcases ok_bind_elim ht with ⟨o1, ho1, ht⟩
                rcases ok_bind_elim ht with ⟨o2, ho2, ht⟩
                have hg1 := get_sym64_spec (alloc.vec.Vec.deref am1.nodes) id ho1
                simp only [vec_deref_eq, vec_slice_val] at hg1
                have hlook : (liftSym64Arena am1)[id.val]? = o1.map liftSym64 := by
                  unfold liftSym64Arena; simp only [List.getElem?_map, hg1]
                have hcs := is_const_sym64_spec o1 ho2
                rw [hlook, ← hcs]
                cases o2 with
                | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at ht ⊢; rw [← ht.1]; rfl
                | some v =>
                    simp only [Option.map_some, lift, bind_ok] at ht ⊢
                    rcases ok_bind_elim ht with ⟨shift, hshift, ht⟩
                    rcases ok_bind_elim ht with ⟨i1, hi1, ht⟩
                    rcases ok_bind_elim ht with ⟨i4, hi4, ht⟩
                    rcases ok_bind_elim ht with ⟨val, hval, ht⟩
                    rcases ok_bind_pair_elim ht with ⟨id1, am2, hid1, ht⟩
                    rcases ok_bind_elim ht with ⟨st', hst', ht⟩
                    simp only [ok.injEq, Prod.mk.injEq] at ht
                    rw [← ht.1, ← ht.2.1, ← ht.2.2]
                    have hsv : shift.val = hw.val * 16 := by
                      rw [uscalar_mul_ok hshift]
                      change (UScalar.cast .U32 hw).bv.toNat * 16 = _
                      rw [UScalar.cast_bv_eq .U32, BitVec.toNat_setWidth, show hw.bv.toNat = hw.val from rfl,
                        Nat.mod_eq_of_lt (show hw.val < 2 ^ UScalarTy.U32.numBits by have := hw.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)]
                    have hshEq : (u32ToUInt32 shift).toUInt64 = UInt64.ofNat (hw.val * 16) := by
                      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                      change (shift.bv.setWidth 64).toNat = (hw.val * 16) % 2 ^ 64
                      rw [BitVec.toNat_setWidth, show shift.bv.toNat = shift.val from rfl, hsv,
                        Nat.mod_eq_of_lt (by omega)]
                    have hi1Eq : u64ToUInt64 i1 = (0xFFFF : UInt64) <<< UInt64.ofNat (hw.val * 16) := by
                      have ⟨_, hsh⟩ := u64_shl_u32_eq hi1
                      rw [hsh, hshEq]; rfl
                    have hi4Eq : u64ToUInt64 i4 = (u16ToUInt16 imm16).toUInt64 <<< UInt64.ofNat (hw.val * 16) := by
                      have ⟨_, hsh⟩ := u64_shl_u32_eq hi4
                      have hcast16 : u64ToUInt64 (UScalar.cast .U64 imm16) = (u16ToUInt16 imm16).toUInt64 := by
                        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                        simp [u64ToUInt64, u16ToUInt16, UScalar.cast_bv_eq, BitVec.toNat_setWidth]
                      rw [hsh, hshEq, hcast16]
                    have hvalEq : u64ToUInt64 val = maskSf sf ((u64ToUInt64 v &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (hw.val * 16))) ||| ((u16ToUInt16 imm16).toUInt64 <<< UInt64.ofNat (hw.val * 16))) := by
                      have hnext : u64ToUInt64 ((v &&& (~~~i1)) ||| i4) = (u64ToUInt64 v &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (hw.val * 16))) ||| ((u16ToUInt16 imm16).toUInt64 <<< UInt64.ofNat (hw.val * 16)) := by
                        rw [← hi1Eq, ← hi4Eq]; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp [u64ToUInt64]
                      cases sf <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at hval <;> rw [← hval, ← hnext]
                      · exact hmaskSf false _
                      · rfl
                    have hc := c64_spec (by rw [ht.2.1]; exact hBnd) hid1
                    rw [hvalEq] at hc; simp only [↓reduceIte]; rw [← hc, write_sym_reg_spec hst']
          cases sf with
          | true =>
              simp only [↓reduceIte, Bool.not_true, Bool.false_and] at h ⊢
              by_cases hw4 : hw.val < 4
              · exact htail hw4 h
              · rcases ok_bind_pair_elim h with ⟨o, am1, ho, ht⟩
                have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
                  cases o with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                  | some id =>
                      rcases ok_bind_elim ht with ⟨o1, _, ht⟩
                      rcases ok_bind_elim ht with ⟨o2, _, ht⟩
                      cases o2 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                      | some _ =>
                          simp only [lift, bind_ok] at ht
                          rcases ok_bind_elim ht with ⟨sh, hsh, ht⟩
                          rcases ok_bind_elim ht with ⟨i1, hi1, _⟩
                          have hsv : sh.val = hw.val * 16 := by
                            rw [uscalar_mul_ok hsh]
                            change (UScalar.cast .U32 hw).bv.toNat * 16 = _
                            rw [UScalar.cast_bv_eq .U32, BitVec.toNat_setWidth, show hw.bv.toNat = hw.val from rfl,
                              Nat.mod_eq_of_lt (show hw.val < 2 ^ UScalarTy.U32.numBits by have := hw.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)]
                          exact absurd (show hw.val < 4 by have := (u64_shl_u32_eq hi1).1; omega) hw4
                rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho]
                cases o with
                | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at ht ⊢; rw [← ht.1]; rfl
                | some id =>
                    simp only [Option.map_some] at ht ⊢
                    rcases ok_bind_elim ht with ⟨o1, ho1, ht⟩
                    rcases ok_bind_elim ht with ⟨o2, ho2, ht⟩
                    have hg1 := get_sym64_spec (alloc.vec.Vec.deref am1.nodes) id ho1
                    simp only [vec_deref_eq, vec_slice_val] at hg1
                    have hlook : (liftSym64Arena am1)[id.val]? = o1.map liftSym64 := by
                      unfold liftSym64Arena; simp only [List.getElem?_map, hg1]
                    rw [hlook, ← is_const_sym64_spec o1 ho2]
                    cases o2 with
                    | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at ht ⊢; rw [← ht.1]; rfl
                    | some _ =>
                        simp only [lift, bind_ok] at ht
                        rcases ok_bind_elim ht with ⟨sh, hsh, ht⟩
                        rcases ok_bind_elim ht with ⟨i1, hi1, _⟩
                        have hsv : sh.val = hw.val * 16 := by
                          rw [uscalar_mul_ok hsh]
                          change (UScalar.cast .U32 hw).bv.toNat * 16 = _
                          rw [UScalar.cast_bv_eq .U32, BitVec.toNat_setWidth, show hw.bv.toNat = hw.val from rfl,
                            Nat.mod_eq_of_lt (show hw.val < 2 ^ UScalarTy.U32.numBits by have := hw.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)]
                        exact absurd (show hw.val < 4 by have := (u64_shl_u32_eq hi1).1; omega) hw4
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at h ⊢
              by_cases hw2 : hw ≥ 2#u8
              · have hw2' : hw.val ≥ 2 := hw2
                simp only [hw2, hw2', ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
              · have hw2' : ¬(hw.val ≥ 2) := hw2
                simp only [hw2, hw2', ↓reduceIte] at h ⊢
                exact htail (by omega) h
  | OrrReg sf rd rn rm | AndReg sf rd rn rm | EorReg sf rd rn rm
  | AddReg sf rd rn rm | SubReg sf rd rn rm | Lslv sf rd rn rm
  | Lsrv sf rd rn rm | Asrv sf rd rn rm =>
      unfold symStepInstr; simp only [liftA64Instr]
      rcases ok_bind_elim h with ⟨op, hop, h⟩
      have hs := sym_step_rr_spec hBnd h
      cases sf <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at hop <;> subst hop <;>
        simpa [liftA64AluOp, liftModuleV2, uscalar_lt_iff] using hs
  | SubsReg sf rd rn rm =>
      unfold symStepInstr; simp only [liftA64Instr]
      by_cases hzr : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · have hzr' : (rd.val != regZr) = true := bne_iff_ne.mpr (mt (hzrIff rd).mpr hzr)
        simp only [hzr, hzr', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      · push Not at hzr
        have hzr' : (rd.val != regZr) = false := by rw [hzr, reg_zr_val]; rfl
        simp only [hzr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases ok_bind_pair_elim h with ⟨o1, am1, ho1, h⟩
        have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
          | some x =>
              rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
              have hm2 := read_sym_reg_mono ho2
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm2
              | some y => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hm2
        rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho1]
        cases o1 with
        | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_zr_val]
        | some x =>
            simp only [Option.map_some] at h ⊢
            rcases ok_bind_pair_elim h with ⟨o2, am2, ho2, h⟩
            have hm2 : am2.nodes.val.length ≤ a1.nodes.val.length := by
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
              | some y => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
            rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm2 hBnd) ho2]
            cases o2 with
            | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_zr_val]
            | some y =>
                simp only [Option.map_some, ok.injEq, Prod.mk.injEq] at h ⊢
                rw [← h.1, ← h.2.1, ← h.2.2]; simp [liftSymMachState, liftCmpState, reg_zr_val]
  | AddExtUxtw rd rn rm =>
      unfold symStepInstr; simp only [liftA64Instr]
      by_cases h1 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · have h1' : (rd.val == regSp) = true := beq_iff_eq.mpr ((hspIff rd).mp h1)
        simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_sp_val]
      · have h1' : (rd.val == regSp) = false := beq_eq_false_iff_ne.mpr (mt (hspIff rd).mpr h1)
        simp only [h1, h1', Bool.false_or, ↓reduceIte] at h ⊢
        by_cases h2 : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
        · have h2' : (rn.val == regSp) = true := beq_iff_eq.mpr ((hspIff rn).mp h2)
          simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_sp_val]
        · have h2' : (rn.val == regSp) = false := beq_eq_false_iff_ne.mpr (mt (hspIff rn).mpr h2)
          simp only [h2, h2', Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hrr := sym_step_rr_spec hBnd h
          rw [hmemEq] at hrr; exact hrr
  | Csinc _ rd rn rm cond =>
      unfold symStepInstr; simp only [liftA64Instr]
      by_cases h1 : rn ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · have h1' : (rn.val != regZr) = true := bne_iff_ne.mpr (mt (hzrIff rn).mpr h1)
        simp only [h1, h1', Bool.true_or, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp []
      · push Not at h1
        have h1' : (rn.val != regZr) = false := by rw [h1, reg_zr_val]; rfl
        simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h2 : rm ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
        · have h2' : (rm.val != regZr) = true := bne_iff_ne.mpr (mt (hzrIff rm).mpr h2)
          simp only [h2, h2', bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_zr_val]
        · push Not at h2
          have h2' : (rm.val != regZr) = false := by rw [h2, reg_zr_val]; rfl
          simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases ok_bind_elim h with ⟨b, hb, h⟩
          have hb' := reg_writable_spec rd (alloc.vec.Vec.deref fplan.saved_regs) (decide (m.mem_size > 0#u32)) allowX28 hb
          simp only [vec_deref_eq, vec_slice_val, hmemEq] at hb'
          rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_zr_val]
          | true =>
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
              cases hf : st.flags with
              | none => simp only [hf, Option.map_none, liftSymMachState, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_zr_val]
              | some c =>
                  simp only [hf, Option.map_some, liftSymMachState, liftCmpState] at h ⊢
                  rcases ok_bind_elim h with ⟨o, ho, h⟩
                  rw [← cond_to_cmp_op_spec c.sf cond ho]
                  cases o with
                  | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_zr_val]
                  | some op =>
                      simp only [Option.map_some] at h ⊢
                      rcases ok_bind_pair_elim h with ⟨v, am1, hv, h⟩
                      rcases ok_bind_elim h with ⟨st', hst', h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h
                      rw [← h.1, ← h.2.1, ← h.2.2]
                      have hmk := mk_op64_spec (by rw [h.2.1]; exact hBnd) hv
                      have hwr := write_sym_reg_spec hst'
                      simp only [liftSymMachState, liftCmpState, hf, Option.map_some] at hwr ⊢
                      simp only [reg_zr_val, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ← hmk, hwr]
  | Sbfm sf rd rn immr imms =>
      unfold symStepInstr; simp only [liftA64Instr]
      by_cases h1 : immr ≠ 0#u8
      · have h1' : (immr.val != 0) = true := bne_iff_ne.mpr (fun e => h1 (UScalar.eq_of_val_eq e))
        simp only [h1, h1', Bool.true_or, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
      · push Not at h1; subst h1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases ok_bind_elim h with ⟨b, hb, h⟩
        have hb' := reg_writable_spec rd (alloc.vec.Vec.deref fplan.saved_regs) (decide (m.mem_size > 0#u32)) allowX28 hb
        simp only [vec_deref_eq, vec_slice_val, hmemEq] at hb'
        rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
        | true =>
            simp only [↓reduceIte, Bool.not_true] at h ⊢
            have hsx : ∀ (op : RA64AluOp)
                (ht : (do
                  let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rn
                  match o with
                  | none => ok (false, arena1, st)
                  | some x => do
                    let (zero, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 0#u64
                    let (v, arena3) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 arena2 op x zero
                    let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v
                    ok (true, arena3, st1)) = ok (ok1, a1, st1)),
                (if ok1 then some (liftSym64Arena a1, liftSymMachState st1) else none) =
                  (match readSymReg (liftSym64Arena a) (liftSymMachState st) rn.val with
                   | none => none
                   | some (n1, x) =>
                       let (n2, z0) := c64 n1 0
                       let (n3, v) := mkOp64 n2 (liftA64AluOp op) x z0
                       some (n3, writeSymReg (liftSymMachState st) rd.val v)) := by
              intro op ht
              rcases ok_bind_pair_elim ht with ⟨o, am1, ho, ht⟩
              have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
                cases o with
                | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                | some x =>
                    rcases ok_bind_pair_elim ht with ⟨_, am2, hc, ht⟩
                    rcases ok_bind_pair_elim ht with ⟨_, am3, hm, ht⟩
                    rcases ok_bind_elim ht with ⟨_, _, ht⟩
                    simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.1]
                    exact Nat.le_trans (c64_mono hc) (mk_op64_mono hm)
              rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho]
              cases o with
              | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at ht ⊢; rw [← ht.1]; rfl
              | some x =>
                  simp only [Option.map_some] at ht ⊢
                  rcases ok_bind_pair_elim ht with ⟨z0, am2, hz0, ht⟩
                  rcases ok_bind_pair_elim ht with ⟨v, am3, hv, ht⟩
                  rcases ok_bind_elim ht with ⟨st', hst', ht⟩
                  simp only [ok.injEq, Prod.mk.injEq] at ht
                  rw [← ht.1, ← ht.2.1, ← ht.2.2]
                  have hz' := c64_spec (Nat.lt_of_le_of_lt (by rw [← ht.2.1]; exact mk_op64_mono hv) hBnd) hz0
                  rw [show u64ToUInt64 0#u64 = 0 from rfl] at hz'
                  have hv' := mk_op64_spec (by rw [ht.2.1]; exact hBnd) hv
                  simp only [↓reduceIte]; rw [← hz', ← hv', write_sym_reg_spec hst']
            cases sf with
            | true =>
                by_cases e7 : imms.val = 7; · have : imms = 7#u8 := UScalar.eq_of_val_eq e7; subst this; exact hsx _ h
                by_cases e15 : imms.val = 15; · have : imms = 15#u8 := UScalar.eq_of_val_eq e15; subst this; exact hsx _ h
                by_cases e31 : imms.val = 31; · have : imms = 31#u8 := UScalar.eq_of_val_eq e31; subst this; exact hsx _ h
                have hne7 : imms ≠ 7#u8 := fun e => e7 (congrArg UScalar.val e)
                have hne15 : imms ≠ 15#u8 := fun e => e15 (congrArg UScalar.val e)
                have hne31 : imms ≠ 31#u8 := fun e => e31 (congrArg UScalar.val e)
                simp only [↓reduceIte] at h ⊢
                have hokF : ok (false, a, st) = ok (ok1, a1, st1) := by
                  have hsplit := h
                  revert hne7 hne15 hne31
                  split at hsplit
                  · intro h7 _ _; exact absurd rfl h7
                  · intro _ h15 _; exact absurd rfl h15
                  · intro _ _ h31; exact absurd rfl h31
                  · intro _ _ _; exact hsplit
                rw [← (Prod.mk.inj (ok_inj hokF)).1]
                simp only [Bool.false_eq_true, ↓reduceIte, show (0#u8).val = 0 from rfl,
                  bne_self_eq_false, Bool.or_self]
                split
                · rfl
                · rename_i heq
                  exfalso
                  split at heq <;> simp_all
            | false =>
                by_cases e7 : imms.val = 7; · have : imms = 7#u8 := UScalar.eq_of_val_eq e7; subst this; exact hsx _ h
                by_cases e15 : imms.val = 15; · have : imms = 15#u8 := UScalar.eq_of_val_eq e15; subst this; exact hsx _ h
                have hne7 : imms ≠ 7#u8 := fun e => e7 (congrArg UScalar.val e)
                have hne15 : imms ≠ 15#u8 := fun e => e15 (congrArg UScalar.val e)
                simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                have hokF : ok (false, a, st) = ok (ok1, a1, st1) := by
                  revert hne7 hne15
                  split at h
                  · intro h7 _; exact absurd rfl h7
                  · intro _ h15; exact absurd rfl h15
                  · intro _ _; exact h
                rw [← (Prod.mk.inj (ok_inj hokF)).1]
                simp only [Bool.false_eq_true, ↓reduceIte, show (0#u8).val = 0 from rfl,
                  bne_self_eq_false, Bool.or_self]
                split
                · rfl
                · rename_i heq
                  exfalso
                  split at heq <;> simp_all
  | Ldrb rt rn | Ldrh rt rn | LdrW rt rn | LdrsbW rt rn
  | LdrshW rt rn | LdrsbX rt rn | LdrshX rt rn | LdrswX rt rn =>
      unfold symStepInstr; simp only [liftA64Instr]
      simpa [liftModuleV2, liftMemWidth, uscalar_lt_iff] using sym_step_mem_load_spec hBnd hEffBnd h
  | Strb rt rn | Strh rt rn | StrW rt rn =>
      unfold symStepInstr; simp only [liftA64Instr]
      simpa [liftModuleV2, liftMemWidth, uscalar_lt_iff] using sym_step_mem_store_spec hBnd h
  | LdrXImm rt rn imm12 =>
      unfold symStepInstr; simp only [liftA64Instr]
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · have hsp' : (rn.val == regSp) = true := beq_iff_eq.mpr ((hspIff rn).mp hsp)
        simp only [hsp, ↓reduceIte] at h ⊢
        rcases ok_bind_elim h with ⟨b, hb, h⟩
        have hb' := reg_writable_spec rt (alloc.vec.Vec.deref fplan.saved_regs) (decide (m.mem_size > 0#u32)) allowX28 hb
        simp only [vec_deref_eq, vec_slice_val, hmemEq] at hb'
        rw [show (liftAArch64FuncPlan fplan).savedRegs = u8sToRegList fplan.saved_regs.val from rfl, ← hb']
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_sp_val]
        | true =>
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, lift, bind_ok] at h ⊢
            have hiv := u16_cast_usize_val imm12
            by_cases hge : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · have hge' : st.spills.val.length ≤ imm12.val := by
                have : (alloc.vec.Vec.len st.spills).val ≤ (UScalar.cast .Usize imm12).val := hge
                rwa [vec_len_val, hiv] at this
              simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
              rw [← h.1]; simp [liftSymMachState, u32sToNatList, reg_sp_val, List.getElem?_eq_none (show st.spills.val.length ≤ imm12.val from hge'), show (u16ToUInt16 imm12).toNat = imm12.val from rfl]
            · simp only [hge, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨v, hv, h⟩
              have ⟨_, hg⟩ := vec_index_ok hv; rw [hiv] at hg
              rw [show (liftSymMachState st).spills[(u16ToUInt16 imm12).toNat]? = some v.val from by
                simp only [liftSymMachState, u32sToNatList, List.getElem?_map, show (u16ToUInt16 imm12).toNat = imm12.val from rfl, hg]; rfl]
              by_cases hn : v = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
              · simp only [hn, no_sym_val, noSym_eq, beq_self_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_sp_val]
              · have hn' : (v.val == noSym) = false := beq_eq_false_iff_ne.mpr (fun e => hn (UScalar.eq_of_val_eq (by rw [e, no_sym_val, ← noSym_eq])))
                simp only [hn, hn', Bool.false_eq_true, ↓reduceIte] at h ⊢
                rcases ok_bind_elim h with ⟨st', hst', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h
                rw [← h.1, ← h.2.1, ← h.2.2, write_sym_reg_spec hst']; simp [reg_sp_val]
      · have hsp' : (rn.val == regSp) = false := beq_eq_false_iff_ne.mpr (mt (hspIff rn).mpr hsp)
        simp only [hsp, hsp', Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : imm12 = 0#u16
        · have h0' : (u16ToUInt16 imm12 == 0) = true := by rw [h0]; rfl
          simp only [h0, ↓reduceIte] at h ⊢
          have hld := sym_step_mem_load_spec hBnd hEffBnd h
          simpa [show u16ToUInt16 0#u16 = 0 from rfl, liftModuleV2, liftMemWidth, uscalar_lt_iff] using hld
        · have h0' : (u16ToUInt16 imm12 == 0) = false := beq_eq_false_iff_ne.mpr (fun e => h0 (UScalar.eq_of_val_eq (congrArg UInt16.toNat e)))
          simp only [h0, h0', Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; rfl
  | StrXImm rt rn imm12 =>
      unfold symStepInstr; simp only [liftA64Instr]
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · have hsp' : (rn.val == regSp) = true := beq_iff_eq.mpr ((hspIff rn).mp hsp)
        simp only [hsp, ↓reduceIte] at h ⊢
        rcases ok_bind_pair_elim h with ⟨o, am1, ho, h⟩
        have hm1 : am1.nodes.val.length ≤ a1.nodes.val.length := by
          cases o with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
          | some x =>
              simp only [lift, bind_ok] at h
              by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
              · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
              · simp only [hs, ↓reduceIte] at h
                rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
        rw [← read_sym_reg_spec (Nat.lt_of_le_of_lt hm1 hBnd) ho]
        cases o with
        | none => simp only [Option.map_none, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp [reg_sp_val]
        | some x =>
            simp only [Option.map_some, lift, bind_ok] at h ⊢
            have hiv := u16_cast_usize_val imm12
            by_cases hge : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · have hge' : ¬(imm12.val < st.spills.val.length) := by
                have : (alloc.vec.Vec.len st.spills).val ≤ (UScalar.cast .Usize imm12).val := hge
                rw [vec_len_val, hiv] at this; omega
              simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
              rw [← h.1]; simp [liftSymMachState, u32sToNatList, reg_sp_val, show (u16ToUInt16 imm12).toNat = imm12.val from rfl, hge']
            · have hlt' : imm12.val < st.spills.val.length := by
                have := Nat.lt_of_not_ge hge; rwa [vec_len_val, hiv] at this
              simp only [hge, ↓reduceIte] at h
              rcases ok_bind_pair_elim h with ⟨_, back, hbm, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h
              rw [← h.1, ← h.2.1, ← h.2.2]
              simp [liftSymMachState, u32sToNatList, reg_sp_val, show (u16ToUInt16 imm12).toNat = imm12.val from rfl, hlt', (vec_index_mut_ok hbm).2.2 x, hiv, List.map_set]
      · have hsp' : (rn.val == regSp) = false := beq_eq_false_iff_ne.mpr (mt (hspIff rn).mpr hsp)
        simp only [hsp, hsp', Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : imm12 = 0#u16
        · have h0' : (u16ToUInt16 imm12 == 0) = true := by rw [h0]; rfl
          simp only [h0, ↓reduceIte] at h ⊢
          have hst := sym_step_mem_store_spec hBnd h
          simpa [show u16ToUInt16 0#u16 = 0 from rfl, show rn.val ≠ regSp from mt (hspIff rn).mpr hsp, liftModuleV2, liftMemWidth, uscalar_lt_iff] using hst
        · have h0' : (u16ToUInt16 imm12 == 0) = false := beq_eq_false_iff_ne.mpr (fun e => h0 (UScalar.eq_of_val_eq (congrArg UInt16.toNat e)))
          simp only [h0, h0', Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢; rw [← h.1]; simp []
  | Bl imm26 =>
      unfold symStepInstr; simp only [liftA64Instr]
      exact sym_step_call_spec hBnd hEffBnd hRegsLen hFuncsLen hProgLen h
  | _ =>
      unfold symStepInstr; simp only [liftA64Instr]
      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl

private theorem sym_exec_range_loop_mono (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (fplan : RA64FuncPlan)
    (prog : Slice RA64Instr) (endIdx : Std.Usize) (allowEffects allowX28 : Bool) :
    ∀ (n : Nat) (a : RSym64Arena) (st : RA64SymMach) (ok1 : Bool) (cur : Std.Usize)
      (okF : Bool) (aF : RSym64Arena) (stF : RA64SymMach),
      endIdx.val - cur.val = n → st.regs.val.length ≤ 32 →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop a m plan fplan prog endIdx allowEffects allowX28 st ok1 cur = ok (okF, aF, stF) →
      a.nodes.val.length ≤ aF.nodes.val.length ∧ stF.regs.val.length = st.regs.val.length := by
  intro n
  induction n with
  | zero =>
      intro a st ok1 cur okF aF stF hn _ h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.1, ← hloop.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      | true =>
          have hge : ¬(cur < endIdx) := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.1, ← hloop.2.2]; exact ⟨Nat.le_refl _, rfl⟩
  | succ k ih =>
      intro a st ok1 cur okF aF stF hn hRL h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.1, ← hloop.2.2]; exact ⟨Nat.le_refl _, rfl⟩
      | true =>
          have hlt : cur < endIdx := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_triple_elim hcf with ⟨am1, st1, ok2, hstep, hcf⟩
          rcases ok_bind_elim hcf with ⟨cur1, hcur1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hms : a.nodes.val.length ≤ am1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length := by
            by_cases hge : cur ≥ Slice.len prog
            · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep; rw [← hstep.1, ← hstep.2.1]; exact ⟨Nat.le_refl _, rfl⟩
            · simp only [hge, ↓reduceIte] at hstep
              rcases ok_bind_elim hstep with ⟨ai, _, hstep⟩
              rcases ok_bind_triple_elim hstep with ⟨b, am2, st2, hs, hstep⟩
              rcases ok_bind_elim hstep with ⟨_, _, hstep⟩
              simp only [ok.injEq, Prod.mk.injEq] at hstep; rw [← hstep.1, ← hstep.2.1]
              exact sym_step_instr_mono hRL hs
          have hrec := ih am1 st1 ok2 cur1 okF aF stF (by have := uscalar_add_ok hcur1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) (by rw [hms.2]; exact hRL) hloop
          exact ⟨Nat.le_trans hms.1 hrec.1, hrec.2.trans hms.2⟩

private theorem sym_exec_range_mono {a aF : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {prog : Slice RA64Instr} {start endIdx : Std.Usize}
    {allowEffects allowX28 : Bool} {st stF : RA64SymMach} {okF : Bool}
    (hRL : st.regs.val.length ≤ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range a m plan fplan prog start endIdx allowEffects allowX28 st = ok (okF, aF, stF)) :
    a.nodes.val.length ≤ aF.nodes.val.length ∧ stF.regs.val.length = st.regs.val.length :=
  sym_exec_range_loop_mono m plan fplan prog endIdx allowEffects allowX28 (endIdx.val - start.val) a st true start okF aF stF rfl hRL h

private theorem sym_step_instr_effects_mono {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {progLen pcIdx : Std.Usize} {instr : RA64Instr}
    {allowEffects allowX28 : Bool} {st st1 : RA64SymMach} {ok1 : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr a m plan fplan progLen pcIdx instr allowEffects allowX28 st = ok (ok1, a1, st1)) :
    st.effects.val.length ≤ st1.effects.val.length := by
  have hmemLoad : ∀ {w : magnetite_ir_v2.MemWidth} {s d : Bool} {rt rn : Std.U8},
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load a fplan (decide (m.mem_size > 0#u32)) allowEffects allowX28 w s d rt rn st = ok (ok1, a1, st1) →
      st.effects.val.length ≤ st1.effects.val.length := by
    intro w s d rt rn hl
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load at hl
    cases allowEffects <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2])
    cases hms : decide (m.mem_size > 0#u32) <;> try (simp only [hms, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2])
    by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
    · simp only [hms, hsp, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2]
    · simp only [hms, hsp, ↓reduceIte] at hl
      rcases ok_bind_elim hl with ⟨b, _, hl⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2]
      | true =>
          simp only [↓reduceIte] at hl
          rcases ok_bind_pair_elim hl with ⟨o1, _, _, hl⟩
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2]
          | some _ =>
              rcases ok_bind_pair_elim hl with ⟨o2, _, _, hl⟩
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2]
              | some _ =>
                  rcases ok_bind_elim hl with ⟨_, _, hl⟩
                  rcases ok_bind_elim hl with ⟨effs, heffs, hl⟩
                  rcases ok_bind_pair_elim hl with ⟨_, _, _, hl⟩
                  rcases ok_bind_elim hl with ⟨st', hst', hl⟩
                  simp only [ok.injEq, Prod.mk.injEq] at hl; rw [← hl.2.2]
                  have heffEq : st'.effects = effs := by
                    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg at hst'
                    by_cases h1 : rt ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
                    · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, lift, bind_ok] at hst'
                      by_cases h2 : UScalar.cast .Usize rt < alloc.vec.Vec.len st.regs
                      · simp only [h2, ↓reduceIte] at hst'; rcases ok_bind_pair_elim hst' with ⟨_, _, _, hst'⟩; rw [← ok_inj hst']
                      · simp only [h2, ↓reduceIte, ok.injEq] at hst'; rw [← hst']
                    · simp only [h1, bne_iff_ne, ↓reduceIte, ok.injEq] at hst'; rw [← hst']
                  rw [heffEq, vec_push_ok heffs]; simp
  have hmemStore : ∀ {w : magnetite_ir_v2.MemWidth} {rt rn : Std.U8},
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store a (decide (m.mem_size > 0#u32)) allowEffects w rt rn st = ok (ok1, a1, st1) →
      st.effects.val.length ≤ st1.effects.val.length := by
    intro w rt rn hs
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store at hs
    cases allowEffects <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2])
    cases hms : decide (m.mem_size > 0#u32) <;> try (simp only [hms, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2])
    by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
    · simp only [hms, hsp, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2]
    · simp only [hms, hsp, ↓reduceIte] at hs
      rcases ok_bind_pair_elim hs with ⟨o1, _, _, hs⟩
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2]
      | some _ =>
          rcases ok_bind_pair_elim hs with ⟨o2, _, _, hs⟩
          cases o2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2]
          | some _ =>
              rcases ok_bind_pair_elim hs with ⟨o3, _, _, hs⟩
              cases o3 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2]
              | some _ =>
                  rcases ok_bind_elim hs with ⟨effs, heffs, hs⟩
                  simp only [ok.injEq, Prod.mk.injEq] at hs; rw [← hs.2.2, vec_push_ok heffs]; simp
  have hwrEff : ∀ {rd : Std.U8} {v : Std.U32} {st' : RA64SymMach},
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v = ok st' → st'.effects = st.effects := by
    intro rd v st' hw
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg at hw
    by_cases h1 : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
    · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, lift, bind_ok] at hw
      by_cases h2 : UScalar.cast .Usize rd < alloc.vec.Vec.len st.regs
      · simp only [h2, ↓reduceIte] at hw; rcases ok_bind_pair_elim hw with ⟨_, _, _, hw⟩; rw [← ok_inj hw]
      · simp only [h2, ↓reduceIte, ok.injEq] at hw; rw [← hw]
    · simp only [h1, bne_iff_ne, ↓reduceIte, ok.injEq] at hw; rw [← hw]
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr at h
  cases instr with
  | Ldrb _ _ | Ldrh _ _ | LdrW _ _ | LdrsbW _ _ | LdrshW _ _ | LdrsbX _ _ | LdrshX _ _ | LdrswX _ _ => exact hmemLoad h
  | Strb _ _ | Strh _ _ | StrW _ _ => exact hmemStore h
  | LdrXImm _ rn imm12 =>
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [hsp, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b, _, h⟩
        cases b <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
        simp only [↓reduceIte, lift, bind_ok] at h
        by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
        · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [hs, ↓reduceIte] at h; rcases ok_bind_elim h with ⟨v, _, h⟩
          by_cases hv : v = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
          · simp only [hv, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          · simp only [hv, ↓reduceIte] at h; rcases ok_bind_elim h with ⟨st', hst', h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
      · simp only [hsp, ↓reduceIte] at h
        by_cases h0 : imm12 = 0#u16
        · simp only [h0, ↓reduceIte] at h; exact hmemLoad h
        · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | StrXImm _ rn imm12 =>
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [hsp, ↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o, _, _, h⟩
        cases o with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | some _ =>
            simp only [lift, bind_ok] at h
            by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
            · simp only [hs, ↓reduceIte] at h; rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [hsp, ↓reduceIte] at h
        by_cases h0 : imm12 = 0#u16
        · simp only [h0, ↓reduceIte] at h; exact hmemStore h
        · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | Bl imm26 =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_call at h
      cases allowEffects with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨_, _, h⟩
          split at h <;> try (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
          rcases ok_bind_elim h with ⟨o, _, h⟩
          cases o with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          | some c =>
              by_cases hgc : UScalar.cast .Usize c ≥ alloc.vec.Vec.len m.functions
              · simp only [hgc, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              · simp only [hgc, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨emp, _, h⟩
                cases emp with
                | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    rcases ok_bind_elim h with ⟨bv, _, h⟩
                    have hte : ∀ {am : RSym64Arena} {sr : Std.U8} {n : Std.Usize},
                        ((do
                          let (o1, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_abi_call_args am st sr n
                          match o1 with
                          | none => ok (false, arena1, st)
                          | some v => do
                            let v1 ← alloc.vec.Vec.push st.effects (magnetite_ir_v2.magnetite_v2_validator.aarch64_val.A64MachEffect.Call c v)
                            let (s1, deref_mut_back) := alloc.vec.Vec.deref_mut st.regs
                            let s2 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.clobber_caller_saved s1
                            let (i6, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 arena1 (magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.Eff (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)))
                            let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) (deref_mut_back s2) (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0)
                            ok (true, arena2, { st with regs := index_mut_back i6, effects := v1, flags := none })) = ok (ok1, a1, st1)) →
                        st.effects.val.length ≤ st1.effects.val.length := by
                      intro am sr n ht
                      rcases ok_bind_pair_elim ht with ⟨o1, _, _, ht⟩
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2]
                      | some _ =>
                      simp only [] at ht
                      rcases ok_bind_elim ht with ⟨effs, heffs, ht⟩
                      rcases ok_bind_elim ht with ⟨_, _, ht⟩
                      rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩
                      rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩
                      simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2, vec_push_ok heffs]; simp
                    by_cases hm : m.mem_size > 0#u32
                    · simp only [hm, ↓reduceIte] at h
                      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_pair_elim h with ⟨_, isMb, _, h⟩
                      cases isMb with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
                      | true =>
                          simp only [↓reduceIte] at h
                          by_cases h7 : alloc.vec.Vec.len bv.params > 7#usize
                          · simp only [h7, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
                          · simp only [h7, ↓reduceIte] at h; exact hte h
                    · simp only [hm, ↓reduceIte] at h
                      by_cases h8 : alloc.vec.Vec.len bv.params > 8#usize
                      · simp only [h8, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
                      · simp only [h8, ↓reduceIte] at h; exact hte h
  | OrrReg _ _ _ _ | AndReg _ _ _ _ | EorReg _ _ _ _ | AddReg _ _ _ _ | SubReg _ _ _ _
  | Lslv _ _ _ _ | Lsrv _ _ _ _ | Asrv _ _ _ _ =>
      rcases ok_bind_elim h with ⟨_, _, h⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr at h
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      | true =>
          simp only [↓reduceIte] at h; rcases ok_bind_pair_elim h with ⟨o1, _, _, h⟩
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          | some _ =>
              rcases ok_bind_pair_elim h with ⟨o2, _, _, h⟩
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              | some _ =>
                  rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
                  rcases ok_bind_elim h with ⟨st', hst', h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
  | AddExtUxtw rd rn _ =>
      by_cases h1 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
        · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [h2, ↓reduceIte] at h
          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr at h
          rcases ok_bind_elim h with ⟨b, _, h⟩
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          | true =>
              simp only [↓reduceIte] at h; rcases ok_bind_pair_elim h with ⟨o1, _, _, h⟩
              cases o1 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              | some _ =>
                  rcases ok_bind_pair_elim h with ⟨o2, _, _, h⟩
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
                  | some _ =>
                      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
                      rcases ok_bind_elim h with ⟨st', hst', h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
  | Movz _ _ _ _ =>
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
      simp only [↓reduceIte] at h
      simp only [lift, bind_ok] at h
      split at h
      · rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨st', hst', h⟩
        simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
      · split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_elim h with ⟨_, _, h⟩
          rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨st', hst', h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
  | Movk _ _ _ _ =>
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
      simp only [↓reduceIte] at h
      simp only [lift, bind_ok] at h
      split at h
      · rcases ok_bind_pair_elim h with ⟨o, _, _, h⟩
        cases o with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | some _ =>
            rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨o2, _, h⟩
            cases o2 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
            | some _ =>
                simp only [bind_ok] at h
                rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                rcases ok_bind_elim h with ⟨_, _, h⟩
                rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨st', hst', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
      · split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · rcases ok_bind_pair_elim h with ⟨o, _, _, h⟩
          cases o with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          | some _ =>
              rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨o2, _, h⟩
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              | some _ =>
                  simp only [bind_ok] at h
                  rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨st', hst', h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
  | SubsReg _ rd _ _ =>
      by_cases h1 : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, bne_iff_ne, ↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o1, _, _, h⟩
        cases o1 <;> try (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
        rcases ok_bind_pair_elim h with ⟨o2, _, _, h⟩
        cases o2 <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
  | Csinc _ _ rn rm _ =>
      by_cases h1 : rn ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, bne_iff_ne, ne_eq, ↓reduceIte] at h
        by_cases h2 : rm ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
        · simp only [h2, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [h2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨b, _, h⟩
          cases b <;> try (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
          simp only [↓reduceIte] at h
          cases hfl : st.flags with
          | none => simp only [hfl, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          | some c =>
              simp only [hfl] at h; rcases ok_bind_elim h with ⟨o, _, h⟩
              cases o <;> try (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
              rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨st', hst', h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hst']
  | Sbfm sf rd rn immr imms =>
      by_cases h1 : immr ≠ 0#u8
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, bne_iff_ne, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b, _, h⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | true =>
            simp only [↓reduceIte] at h
            have hsx : ∀ (op : RA64AluOp),
                (do
                  let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rn
                  match o with
                  | none => ok (false, arena1, st)
                  | some x => do
                    let (zero, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 0#u64
                    let (v, arena3) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 arena2 op x zero
                    let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v
                    ok (true, arena3, st1)) = ok (ok1, a1, st1) →
                st1.effects = st.effects := by
              intro op ht; rcases ok_bind_pair_elim ht with ⟨o, _, _, ht⟩
              cases o with
              | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2]
              | some _ =>
                  rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩; rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩
                  rcases ok_bind_elim ht with ⟨st', hst', ht⟩
                  simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2, hwrEff hst']
            cases sf with
            | true =>
                simp only [↓reduceIte] at h
                split at h
                · rw [hsx _ h]
                · rw [hsx _ h]
                · rw [hsx _ h]
                · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · rw [hsx _ h]
                · rw [hsx _ h]
                · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | _ =>
      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]

private theorem sym_exec_range_loop_effects_mono (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (fplan : RA64FuncPlan)
    (prog : Slice RA64Instr) (endIdx : Std.Usize) (allowEffects allowX28 : Bool) :
    ∀ (n : Nat) (a : RSym64Arena) (st : RA64SymMach) (ok1 : Bool) (cur : Std.Usize)
      (okF : Bool) (aF : RSym64Arena) (stF : RA64SymMach),
      endIdx.val - cur.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop a m plan fplan prog endIdx allowEffects allowX28 st ok1 cur = ok (okF, aF, stF) →
      st.effects.val.length ≤ stF.effects.val.length := by
  intro n
  induction n with
  | zero =>
      intro a st ok1 cur okF aF stF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.2]
      | true =>
          have hge : ¬(cur < endIdx) := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.2]
  | succ k ih =>
      intro a st ok1 cur okF aF stF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.2]
      | true =>
          have hlt : cur < endIdx := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_triple_elim hcf with ⟨am1, st1, ok2, hstep, hcf⟩
          rcases ok_bind_elim hcf with ⟨cur1, hcur1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hme : st.effects.val.length ≤ st1.effects.val.length := by
            by_cases hge : cur ≥ Slice.len prog
            · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep; rw [← hstep.2.1]
            · simp only [hge, ↓reduceIte] at hstep
              rcases ok_bind_elim hstep with ⟨_, _, hstep⟩
              rcases ok_bind_triple_elim hstep with ⟨_, _, st2, hs, hstep⟩
              rcases ok_bind_elim hstep with ⟨_, _, hstep⟩
              simp only [ok.injEq, Prod.mk.injEq] at hstep; rw [← hstep.2.1]
              exact sym_step_instr_effects_mono hs
          exact Nat.le_trans hme (ih am1 st1 ok2 cur1 okF aF stF (by have := uscalar_add_ok hcur1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) hloop)

private theorem sym_exec_range_loop_spec (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (fplan : RA64FuncPlan)
    (prog : Slice RA64Instr) (endIdx : Std.Usize) (allowEffects allowX28 : Bool)
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296) :
    ∀ (n : Nat) (a : RSym64Arena) (st : RA64SymMach) (ok1 : Bool) (cur : Std.Usize)
      (okF : Bool) (aF : RSym64Arena) (stF : RA64SymMach),
      endIdx.val - cur.val = n →
      aF.nodes.val.length < 4294967296 →
      stF.effects.val.length < 4294967296 →
      st.regs.val.length ≤ 32 →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop a m plan fplan prog endIdx allowEffects allowX28 st ok1 cur = ok (okF, aF, stF) →
      (if ok1 then
         (if okF then some (liftSym64Arena aF, liftSymMachState stF) else none) =
           symExecRangeAux (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan)
             (prog.val.map liftA64Instr) allowEffects allowX28 n cur.val (liftSym64Arena a) (liftSymMachState st)
       else okF = false) := by
  intro n
  induction n with
  | zero =>
      intro a st ok1 cur okF aF stF hn _ _ _ h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.1.symm
      | true =>
          have hge : ¬(cur < endIdx) := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop
          rw [← hloop.1, ← hloop.2.1, ← hloop.2.2]; rfl
  | succ k ih =>
      intro a st ok1 cur okF aF stF hn hBnd hEffBnd hRL h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.1.symm
      | true =>
          have hlt : cur < endIdx := by rw [uscalar_lt_iff]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_triple_elim hcf with ⟨am1, st1, ok2, hstep, hcf⟩
          rcases ok_bind_elim hcf with ⟨cur1, hcur1, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hcur1v := uscalar_add_ok hcur1; have h1u : (1#usize).val = 1 := rfl
          rw [symExecRangeAux]
          by_cases hge : cur ≥ Slice.len prog
          · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep
            rw [← hstep.2.2] at hloop
            have hge' : prog.val.length ≤ cur.val := by
              have : (Slice.len prog).val ≤ cur.val := hge; rwa [slice_len_val] at this
            have hFalse := ih am1 st1 false cur1 okF aF stF (by omega) hBnd hEffBnd (by rw [← hstep.2.1]; exact hRL) hloop
            simp only [Bool.false_eq_true, ↓reduceIte] at hFalse ⊢
            rw [hFalse, List.getElem?_eq_none (by simp [hge'])]; rfl
          · simp only [hge, ↓reduceIte] at hstep
            rcases ok_bind_elim hstep with ⟨ai, hai, hstep⟩
            rcases ok_bind_triple_elim hstep with ⟨b, am2, st2, hs, hstep⟩
            rcases ok_bind_elim hstep with ⟨ok2', hok2', hstep⟩
            simp only [ok.injEq, Prod.mk.injEq] at hstep
            rw [← hstep.1, ← hstep.2.1, ← hstep.2.2] at hloop
            have ⟨_, hga⟩ := slice_index_ok hai
            rw [show (prog.val.map liftA64Instr)[cur.val]? = some (liftA64Instr ai) from by rw [List.getElem?_map, hga]; rfl]
            dsimp only
            have hmStep := sym_step_instr_mono hRL hs
            have hrecMono := sym_exec_range_loop_mono m plan fplan prog endIdx allowEffects allowX28 k am2 st2 ok2' cur1 okF aF stF (by omega) (by omega) hloop
            have hrecEff := sym_exec_range_loop_effects_mono m plan fplan prog endIdx allowEffects allowX28 k am2 st2 ok2' cur1 okF aF stF (by omega) hloop
            have hEffCur : st.effects.val.length < 4294967296 :=
              Nat.lt_of_le_of_lt (Nat.le_trans (sym_step_instr_effects_mono hs) hrecEff) hEffBnd
            have hStep := sym_step_instr_spec (Nat.lt_of_le_of_lt hrecMono.1 hBnd) hEffCur hRL hFuncsLen (by rw [slice_len_val]; exact hProgLen) hs
            rw [slice_len_val] at hStep; rw [show (prog.val.map liftA64Instr).length = prog.val.length from by simp, ← hStep]
            have hrec := ih am2 st2 ok2' cur1 okF aF stF (by omega) hBnd hEffBnd (by omega) hloop
            cases b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2'; subst hok2'
                simp only [Bool.false_eq_true, ↓reduceIte] at hrec ⊢; rw [hrec]; rfl
            | true =>
                simp only [↓reduceIte, ok.injEq] at hok2'; subst hok2'
                rw [hcur1v, h1u] at hrec; simp only [↓reduceIte] at hrec ⊢; exact hrec

private theorem sym_exec_range_spec {a aF : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {prog : Slice RA64Instr} {start endIdx : Std.Usize}
    {allowEffects allowX28 : Bool} {st stF : RA64SymMach} {okF : Bool}
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296)
    (hBnd : aF.nodes.val.length < 4294967296)
    (hEffBnd : stF.effects.val.length < 4294967296)
    (hRL : st.regs.val.length ≤ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range a m plan fplan prog start endIdx allowEffects allowX28 st = ok (okF, aF, stF)) :
    (if okF then some (liftSym64Arena aF, liftSymMachState stF) else none) =
      symExecRange (liftSym64Arena a) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan)
        (prog.val.map liftA64Instr) start.val endIdx.val allowEffects allowX28 (liftSymMachState st) :=
  sym_exec_range_loop_spec m plan fplan prog endIdx allowEffects allowX28 hFuncsLen hProgLen
    (endIdx.val - start.val) a st true start okF aF stF rfl hBnd hEffBnd hRL h

private theorem init_param_locs_loop_mono (fplan : RA64FuncPlan) (params : Slice Std.U32)
    (locs : Slice RA64ValLoc) (hasMem : Bool) :
    ∀ (n : Nat) (a : RSym64Arena) (st : RA64SymMach) (ok1 : Bool) (i : Std.Usize)
      (okF : Bool) (aF : RSym64Arena) (stF : RA64SymMach),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop a fplan params locs hasMem st ok1 i = ok (okF, aF, stF) →
      a.nodes.val.length ≤ aF.nodes.val.length ∧ stF.regs.val.length = st.regs.val.length ∧ stF.effects = st.effects := by
  intro n
  induction n with
  | zero =>
      intro a st ok1 i okF aF stF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.1, ← hloop.2.2]; exact ⟨Nat.le_refl _, rfl, rfl⟩
      | true =>
          have hge : ¬(i < Slice.len params) := by show ¬(i.val < (Slice.len params).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.1, ← hloop.2.2]; exact ⟨Nat.le_refl _, rfl, rfl⟩
  | succ k ih =>
      intro a st ok1 i okF aF stF hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.2.1, ← hloop.2.2]; exact ⟨Nat.le_refl _, rfl, rfl⟩
      | true =>
          have hlt : i < Slice.len params := by show i.val < (Slice.len params).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨loc, _, hcf⟩
          rcases ok_bind_elim hcf with ⟨b, _, hcf⟩
          rcases ok_bind_triple_elim hcf with ⟨am1, st1, ok2, hstep, hcf⟩
          rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have hms : a.nodes.val.length ≤ am1.nodes.val.length ∧ st1.regs.val.length = st.regs.val.length ∧ st1.effects = st.effects := by
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep; rw [← hstep.1, ← hstep.2.1]; exact ⟨Nat.le_refl _, rfl, rfl⟩
            | true =>
                simp only [↓reduceIte, lift, bind_ok] at hstep
                rcases ok_bind_pair_elim hstep with ⟨id, am2, hid, hstep⟩
                rcases ok_bind_elim hstep with ⟨⟨sa, vr, vs, b1⟩, hloc, hstep⟩
                rcases Prod.mk.inj (ok_inj hstep) with ⟨hsa, hst1⟩
                rcases Prod.mk.inj hst1 with ⟨hst1', _⟩
                rw [← hsa, ← hst1']
                cases loc with
                | Reg64 r =>
                    simp only [] at hloc
                    rcases ok_bind_elim hloc with ⟨v, _, hloc⟩
                    rcases ok_bind_pair_elim hloc with ⟨vr', b2, hvr, hloc⟩
                    simp only [ok.injEq, Prod.mk.injEq] at hloc
                    rw [← hloc.1, ← hloc.2.1]
                    by_cases hne : v ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                    · simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hvr
                      rw [← hvr.1]; exact ⟨intern64_mono hid, rfl, rfl⟩
                    · simp only [hne, bne_iff_ne, ↓reduceIte] at hvr
                      rcases ok_bind_pair_elim hvr with ⟨_, back, hbm, hvr⟩
                      simp only [ok.injEq, Prod.mk.injEq] at hvr
                      rw [← hvr.1, (vec_index_mut_ok hbm).2.2 id, List.length_set]
                      exact ⟨intern64_mono hid, rfl, rfl⟩
                | Spill64 s =>
                    simp only [] at hloc
                    rcases ok_bind_elim hloc with ⟨v, _, hloc⟩
                    rcases ok_bind_pair_elim hloc with ⟨vs', b2, hvs, hloc⟩
                    simp only [ok.injEq, Prod.mk.injEq] at hloc
                    rw [← hloc.1, ← hloc.2.1]; exact ⟨intern64_mono hid, rfl, rfl⟩
          have hrec := ih am1 st1 ok2 i2 okF aF stF (by have := uscalar_add_ok hi2; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) hloop
          exact ⟨Nat.le_trans hms.1 hrec.1, hrec.2.1.trans hms.2.1, hrec.2.2.trans hms.2.2⟩

private theorem init_param_locs_loop_spec (fplan : RA64FuncPlan) (params : Slice Std.U32)
    (locs : Slice RA64ValLoc) (hasMem : Bool) (hLenEq : params.val.length = locs.val.length)
    (hLenBnd : params.val.length < 4294967296) :
    ∀ (n : Nat) (a : RSym64Arena) (st : RA64SymMach) (ok1 : Bool) (i : Std.Usize)
      (okF : Bool) (aF : RSym64Arena) (stF : RA64SymMach),
      params.val.length - i.val = n →
      aF.nodes.val.length < 4294967296 →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop a fplan params locs hasMem st ok1 i = ok (okF, aF, stF) →
      (if ok1 then
         (if okF then some (liftSym64Arena aF, liftSymMachState stF) else none) =
           initParamLocsAux (liftAArch64FuncPlan fplan) hasMem (liftSym64Arena a)
             ((locs.val.map liftAArch64ValLoc).drop i.val) i.val (liftSymMachState st)
       else okF = false) := by
  intro n
  induction n with
  | zero =>
      intro a st ok1 i okF aF stF hn _ h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.1.symm
      | true =>
          have hge : ¬(i < Slice.len params) := by show ¬(i.val < (Slice.len params).val); rw [slice_len_val]; omega
          simp only [↓reduceIte, hge, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop
          rw [← hloop.1, ← hloop.2.1, ← hloop.2.2, List.drop_of_length_le (by simp; omega)]; rfl
  | succ k ih =>
      intro a st ok1 i okF aF stF hn hBnd h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs_loop.body at hcf
      cases ok1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop; simp only [ok.injEq, Prod.mk.injEq] at hloop; exact hloop.1.symm
      | true =>
          have hlt : i < Slice.len params := by show i.val < (Slice.len params).val; rw [slice_len_val]; omega
          simp only [↓reduceIte, hlt] at hcf
          rcases ok_bind_elim hcf with ⟨loc, hlocI, hcf⟩
          rcases ok_bind_elim hcf with ⟨b, hb, hcf⟩
          rcases ok_bind_triple_elim hcf with ⟨am1, st1, ok2, hstep, hcf⟩
          rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
          rw [← ok_inj hcf] at hloop; dsimp only at hloop
          have ⟨hiLt, hgl⟩ := slice_index_ok hlocI
          have hdrop : (locs.val.map liftAArch64ValLoc).drop i.val = liftAArch64ValLoc loc :: (locs.val.map liftAArch64ValLoc).drop (i.val + 1) := by
            apply list_drop_cons; rw [List.getElem?_map, hgl]; rfl
          have hi2v := uscalar_add_ok hi2; have h1u : (1#usize).val = 1 := rfl
          rw [hdrop, initParamLocsAux, ← check_loc_valid_spec loc fplan hasMem hb]
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep
              rw [← hstep.2.2] at hloop
              have hrec := ih am1 st1 false i2 okF aF stF (by omega) hBnd hloop
              simp only [Bool.false_eq_true, ↓reduceIte] at hrec ⊢; rw [hrec]; rfl
          | true =>
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, lift, bind_ok] at hstep ⊢
              rcases ok_bind_pair_elim hstep with ⟨id, am2, hid, hstep⟩
              rcases ok_bind_elim hstep with ⟨⟨sa, vr, vs, b1⟩, hloc, hstep⟩
              rcases Prod.mk.inj (ok_inj hstep) with ⟨hsa, hst1⟩
              rcases Prod.mk.inj hst1 with ⟨hst1', hb1'⟩
              rw [← hsa, ← hst1', ← hb1'] at hloop
              have hrecMono := init_param_locs_loop_mono fplan params locs hasMem k sa { st with regs := vr, spills := vs } b1 i2 okF aF stF (by omega) hloop
              have hiv32 : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (Nat.lt_trans (by omega) hLenBnd)
              cases loc with
              | Reg64 r =>
                  simp only [liftAArch64ValLoc] at hloc ⊢
                  rcases ok_bind_elim hloc with ⟨v, hv, hloc⟩
                  have ⟨_, hgv⟩ := vec_index_ok hv; rw [u8_cast_usize_val r] at hgv
                  rcases ok_bind_pair_elim hloc with ⟨vr', b2, hvr, hloc⟩
                  simp only [ok.injEq, Prod.mk.injEq] at hloc
                  rcases hloc with ⟨hloc1, hloc2, hloc3, hloc4⟩
                  subst hloc1 hloc2 hloc3 hloc4
                  have hin := intern64_spec (Nat.lt_of_le_of_lt hrecMono.1 hBnd) hid
                  simp only [liftSym64, hiv32] at hin
                  rw [← hin]
                  rw [show (liftSymMachState st).regs[r.val]? = some v.val from by simp only [liftSymMachState, u32sToNatList, List.getElem?_map, hgv]; rfl]
                  by_cases hne : v ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                  · have hne' : (v.val != noSym) = true := bne_iff_ne.mpr (fun e => hne (UScalar.eq_of_val_eq (by rw [e, no_sym_val, ← noSym_eq])))
                    simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hvr
                    rw [← hvr.2] at hloop
                    have hrec := ih am2 { st with regs := vr', spills := st.spills } false i2 okF aF stF (by omega) hBnd hloop
                    simp only [hne', ↓reduceIte, Bool.false_eq_true] at hrec ⊢; rw [hrec]; rfl
                  · push Not at hne; subst hne
                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, no_sym_val, noSym_eq] at hvr ⊢
                    rcases ok_bind_pair_elim hvr with ⟨_, back, hbm, hvr⟩
                    simp only [ok.injEq, Prod.mk.injEq] at hvr
                    rw [← hvr.1, ← hvr.2] at hloop
                    have hrec := ih am2 { st with regs := back id, spills := st.spills } true i2 okF aF stF (by omega) hBnd hloop
                    rw [hi2v, h1u] at hrec
                    simp only [↓reduceIte] at hrec ⊢
                    rw [hrec]; simp only [liftSymMachState, u32sToNatList, (vec_index_mut_ok hbm).2.2 id, u8_cast_usize_val r, List.map_set]
              | Spill64 s =>
                  simp only [liftAArch64ValLoc] at hloc ⊢
                  rcases ok_bind_elim hloc with ⟨v, hv, hloc⟩
                  have ⟨_, hgv⟩ := vec_index_ok hv; rw [u32_cast_usize_val s] at hgv
                  rcases ok_bind_pair_elim hloc with ⟨vs', b2, hvs, hloc⟩
                  simp only [ok.injEq, Prod.mk.injEq] at hloc
                  rcases hloc with ⟨hloc1, hloc2, hloc3, hloc4⟩
                  subst hloc1 hloc2 hloc3 hloc4
                  have hin := intern64_spec (Nat.lt_of_le_of_lt hrecMono.1 hBnd) hid
                  simp only [liftSym64, hiv32] at hin
                  rw [← hin]
                  rw [show (liftSymMachState st).spills[s.val]? = some v.val from by simp only [liftSymMachState, u32sToNatList, List.getElem?_map, hgv]; rfl]
                  by_cases hne : v ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                  · have hne' : (v.val != noSym) = true := bne_iff_ne.mpr (fun e => hne (UScalar.eq_of_val_eq (by rw [e, no_sym_val, ← noSym_eq])))
                    simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hvs
                    rw [← hvs.2] at hloop
                    have hrec := ih am2 { st with regs := st.regs, spills := vs' } false i2 okF aF stF (by omega) hBnd hloop
                    simp only [hne', ↓reduceIte, Bool.false_eq_true] at hrec ⊢; rw [hrec]; rfl
                  · push Not at hne; subst hne
                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, no_sym_val, noSym_eq] at hvs ⊢
                    rcases ok_bind_pair_elim hvs with ⟨_, back, hbm, hvs⟩
                    simp only [ok.injEq, Prod.mk.injEq] at hvs
                    rw [← hvs.1, ← hvs.2] at hloop
                    have hrec := ih am2 { st with regs := st.regs, spills := back id } true i2 okF aF stF (by omega) hBnd hloop
                    rw [hi2v, h1u] at hrec
                    simp only [↓reduceIte] at hrec ⊢
                    rw [hrec]; simp only [liftSymMachState, u32sToNatList, (vec_index_mut_ok hbm).2.2 id, u32_cast_usize_val s, List.map_set]

private theorem init_param_locs_mono {a aF : RSym64Arena} {fplan : RA64FuncPlan}
    {params : Slice Std.U32} {locs : Slice RA64ValLoc} {hasMem okF : Bool}
    {st stF : RA64SymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs a fplan params locs hasMem st = ok (okF, aF, stF)) :
    a.nodes.val.length ≤ aF.nodes.val.length ∧ stF.regs.val.length = st.regs.val.length ∧ stF.effects = st.effects := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs at h
  by_cases hne : Slice.len params ≠ Slice.len locs
  · simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.1, ← h.2.2]; exact ⟨Nat.le_refl _, rfl, rfl⟩
  · simp only [hne, bne_iff_ne, ↓reduceIte] at h
    exact init_param_locs_loop_mono fplan params locs hasMem params.val.length a st true 0#usize okF aF stF
      (by change params.val.length - 0 = _; omega) h

private theorem init_param_locs_spec {a aF : RSym64Arena} {fplan : RA64FuncPlan}
    {params : Slice Std.U32} {locs : Slice RA64ValLoc} {hasMem okF : Bool}
    {st stF : RA64SymMach}
    (hLenBnd : params.val.length < 4294967296)
    (hBnd : aF.nodes.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs a fplan params locs hasMem st = ok (okF, aF, stF)) :
    (if okF then some (liftSym64Arena aF, liftSymMachState stF) else none) =
      initParamLocs (liftSym64Arena a) (liftAArch64FuncPlan fplan)
        (u32sToNatList params.val) (locs.val.map liftAArch64ValLoc) hasMem (liftSymMachState st) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.init_param_locs at h
  unfold initParamLocs
  by_cases hne : Slice.len params ≠ Slice.len locs
  · have hne' : params.val.length ≠ locs.val.length := fun e => hne (UScalar.eq_of_val_eq (by rw [slice_len_val, slice_len_val]; exact e))
    simp only [hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
    rw [← h.1]; simp [u32sToNatList, hne']
  · push Not at hne
    have hEq : params.val.length = locs.val.length := by have := congrArg UScalar.val hne; rwa [slice_len_val, slice_len_val] at this
    simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have hStep := init_param_locs_loop_spec fplan params locs hasMem hEq hLenBnd params.val.length a st true 0#usize okF aF stF
      (by change params.val.length - 0 = _; omega) hBnd h
    have h0u : (0#usize).val = 0 := rfl
    rw [h0u, List.drop_zero] at hStep; simpa [u32sToNatList, hEq] using hStep

private theorem sym_step_instr_effects_eq_of_false {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {progLen pcIdx : Std.Usize} {instr : RA64Instr}
    {allowX28 : Bool} {st st1 : RA64SymMach} {ok1 : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr a m plan fplan progLen pcIdx instr false allowX28 st = ok (ok1, a1, st1)) :
    st1.effects = st.effects := by
  have hwrEff : ∀ {s s' : RA64SymMach} {rd : Std.U8} {v : Std.U32},
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg s rd v = ok s' →
      s'.effects = s.effects := by
    intro s s' rd v hw
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg at hw
    by_cases h1 : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
    · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at hw
      by_cases h2 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18
      · subst h2; simp only [lift, bind_ok] at hw
        by_cases h3 : UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X18 < alloc.vec.Vec.len s.regs
        · simp only [h3, ↓reduceIte] at hw
          rcases ok_bind_pair_elim hw with ⟨_, _, _, hw⟩
          simp only [ok.injEq] at hw; rw [← hw]
        · simp only [h3, ↓reduceIte, ok.injEq] at hw; rw [← hw]
      · simp only [lift, bind_ok] at hw
        by_cases h3 : UScalar.cast .Usize rd < alloc.vec.Vec.len s.regs
        · simp only [h3, ↓reduceIte] at hw
          rcases ok_bind_pair_elim hw with ⟨_, _, _, hw⟩
          simp only [ok.injEq] at hw; rw [← hw]
        · simp only [h3, ↓reduceIte, ok.injEq] at hw; rw [← hw]
    · simp only [h1, bne_iff_ne, ↓reduceIte, ok.injEq] at hw; rw [← hw]
  have hrrEff : ∀ {hasMem allowX28' : Bool} {op : RA64AluOp} {rd rn rm : Std.U8},
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr a fplan hasMem allowX28' op rd rn rm st = ok (ok1, a1, st1) →
      st1.effects = st.effects := by
    intro hasMem allowX28' op rd rn rm hr
    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_rr at hr
    rcases ok_bind_elim hr with ⟨b, _, hr⟩
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hr; rw [← hr.2.2]
    | true =>
        simp only [↓reduceIte] at hr; rcases ok_bind_pair_elim hr with ⟨o1, _, _, hr⟩
        cases o1 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at hr; rw [← hr.2.2]
        | some _ =>
            rcases ok_bind_pair_elim hr with ⟨o2, _, _, hr⟩
            cases o2 with
            | none => simp only [ok.injEq, Prod.mk.injEq] at hr; rw [← hr.2.2]
            | some _ =>
                rcases ok_bind_pair_elim hr with ⟨_, _, _, hr⟩
                rcases ok_bind_elim hr with ⟨s', hs', hr⟩
                simp only [ok.injEq, Prod.mk.injEq] at hr; rw [← hr.2.2, hwrEff hs']
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_instr at h
  cases instr with
  | Ldrb _ _ | Ldrh _ _ | LdrW _ _ | LdrsbW _ _ | LdrshW _ _ | LdrsbX _ _ | LdrshX _ _ | LdrswX _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | Strb _ _ | Strh _ _ | StrW _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | Bl _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_call at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | OrrReg _ _ _ _ | AndReg _ _ _ _ | EorReg _ _ _ _ | AddReg _ _ _ _ | SubReg _ _ _ _
  | Lslv _ _ _ _ | Lsrv _ _ _ _ | Asrv _ _ _ _ =>
      rcases ok_bind_elim h with ⟨_, _, h⟩; exact hrrEff h
  | AddExtUxtw rd rn _ =>
      by_cases h1 : rd = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [h1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
        · simp only [h2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [h2, ↓reduceIte] at h; exact hrrEff h
  | Movz sf rd imm16 hw =>
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          cases sf with
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨s', hs', h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hs']
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hw2 : hw ≥ 2#u8
              · simp only [hw2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              · simp only [hw2, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨_, _, h⟩; rcases ok_bind_elim h with ⟨_, _, h⟩
                rcases ok_bind_elim h with ⟨_, _, h⟩
                rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨s', hs', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hs']
  | Movk sf rd imm16 hw =>
      rcases ok_bind_elim h with ⟨b, _, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          have hmk : ∀ (hw' : Std.U8) (imm16' : Std.U16),
              (do
                let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rd
                match o with
                | none => ok (false, arena1, st)
                | some id => do
                  let o1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.get_sym64 (alloc.vec.Vec.deref arena1.nodes) id
                  let o2 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.is_const_sym64 o1
                  match o2 with
                  | none => ok (false, arena1, st)
                  | some v => do
                    let shift ← (UScalar.cast .U32 hw') * 16#u32
                    let i1 ← 65535#u64 <<< shift
                    let i4 ← (UScalar.cast .U64 imm16') <<< shift
                    let next := (v &&& (~~~i1)) ||| i4
                    let val ← if sf then ok next else ok (next &&& 4294967295#u64)
                    let (id1, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 val
                    let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd id1
                    ok (true, arena2, st1)) = ok (ok1, a1, st1) →
              st1.effects = st.effects := by
            intro _ _ ht; rcases ok_bind_pair_elim ht with ⟨o, _, _, ht⟩
            cases o with
            | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2]
            | some _ =>
                rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨o2, _, ht⟩
                cases o2 with
                | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2]
                | some _ =>
                    simp only [] at ht
                    rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨_, _, ht⟩
                    rcases ok_bind_elim ht with ⟨_, _, ht⟩; rcases ok_bind_elim ht with ⟨_, _, ht⟩
                    rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩; rcases ok_bind_elim ht with ⟨s', hs', ht⟩
                    simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2, hwrEff hs']
          cases sf with
          | true => simp only [↓reduceIte] at h; exact hmk hw imm16 h
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hw2 : hw ≥ 2#u8
              · simp only [hw2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              · simp only [hw2, ↓reduceIte] at h; exact hmk hw imm16 h
  | SubsReg _ rd _ _ =>
      by_cases h1 : rd ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, bne_iff_ne, ↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o1, _, _, h⟩
        cases o1 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | some _ =>
            rcases ok_bind_pair_elim h with ⟨o2, _, _, h⟩
            cases o2 <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2])
  | Csinc _ _ rn rm _ =>
      by_cases h1 : rn ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, bne_iff_ne, ne_eq, ↓reduceIte] at h
        by_cases h2 : rm ≠ magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_ZR
        · simp only [h2, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [h2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨b, _, h⟩
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
          | true =>
              simp only [↓reduceIte] at h
              cases hfl : st.flags with
              | none => simp only [hfl, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              | some _ =>
                  simp only [hfl] at h; rcases ok_bind_elim h with ⟨o, _, h⟩
                  cases o with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
                  | some _ =>
                      rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩; rcases ok_bind_elim h with ⟨s', hs', h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hs']
  | Sbfm sf rd rn immr imms =>
      by_cases h1 : immr ≠ 0#u8
      · simp only [h1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [h1, bne_iff_ne, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b, _, h⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | true =>
            have hsx : ∀ (op : RA64AluOp),
                (do
                  let (o, arena1) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.read_sym_reg a st rn
                  match o with
                  | none => ok (false, arena1, st)
                  | some x => do
                    let (zero, arena2) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.c64 arena1 0#u64
                    let (v, arena3) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.mk_op64 arena2 op x zero
                    let st1 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.write_sym_reg st rd v
                    ok (true, arena3, st1)) = ok (ok1, a1, st1) →
                st1.effects = st.effects := by
              intro op ht; rcases ok_bind_pair_elim ht with ⟨o, _, _, ht⟩
              cases o with
              | none => simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2]
              | some _ =>
                  rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩; rcases ok_bind_pair_elim ht with ⟨_, _, _, ht⟩
                  rcases ok_bind_elim ht with ⟨s', hs', ht⟩
                  simp only [ok.injEq, Prod.mk.injEq] at ht; rw [← ht.2.2, hwrEff hs']
            cases sf with
            | true =>
                simp only [↓reduceIte] at h
                split at h
                · exact hsx _ h
                · exact hsx _ h
                · exact hsx _ h
                · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · exact hsx _ h
                · exact hsx _ h
                · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | LdrXImm _ rn imm12 =>
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [hsp, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b, _, h⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | true =>
            simp only [↓reduceIte, lift, bind_ok] at h
            by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
            · simp only [hs, ↓reduceIte] at h; rcases ok_bind_elim h with ⟨v, _, h⟩
              by_cases hn : v = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
              · simp only [hn, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
              · simp only [hn, ↓reduceIte] at h; rcases ok_bind_elim h with ⟨s', hs', h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2, hwrEff hs']
      · simp only [hsp, ↓reduceIte] at h
        by_cases h0 : imm12 = 0#u16
        · simp only [h0, ↓reduceIte] at h
          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_load at h
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | StrXImm _ rn imm12 =>
      by_cases hsp : rn = magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP
      · simp only [hsp, ↓reduceIte] at h
        rcases ok_bind_pair_elim h with ⟨o, _, _, h⟩
        cases o with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        | some _ =>
            simp only [lift, bind_ok] at h
            by_cases hs : UScalar.cast .Usize imm12 ≥ alloc.vec.Vec.len st.spills
            · simp only [hs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
            · simp only [hs, ↓reduceIte] at h
              rcases ok_bind_pair_elim h with ⟨_, _, _, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
      · simp only [hsp, ↓reduceIte] at h
        by_cases h0 : imm12 = 0#u16
        · simp only [h0, ↓reduceIte] at h
          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_step_mem_store at h
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
        · simp only [h0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]
  | _ => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2.2]

private theorem validate_edge_slice_spec {a a1 : RSym64Arena} {m : magnetite_ir_v2.ModuleV2} {plan : RA64Plan}
    {fplan : RA64FuncPlan} {prog : Slice RA64Instr} {sliceStart sliceEnd : Std.Usize}
    {target : Std.U32} {expectedSyms : Slice Std.U32} {st : RA64SymMach} {ok1 : Bool}
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296)
    (hRL : st.regs.val.length ≤ 32)
    (hEffBnd : st.effects.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_edge_slice a m plan fplan prog sliceStart sliceEnd target expectedSyms st = ok (ok1, a1)) :
    ok1 = true →
      ∃ n1, validateEdgeSlice (liftSym64Arena a) (liftModuleV2 m) (liftAArch64Plan plan)
          (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr)
          sliceStart.val sliceEnd.val target.val (u32sToNatList expectedSyms.val) (liftSymMachState st) = some n1 ∧
        n1 = liftSym64Arena a1 ∧ a1.nodes.val.length < 4294967295 := by
  intro hOk; subst hOk
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_edge_slice at h
  unfold validateEdgeSlice
  simp only [lift, bind_ok] at h
  have htv := u32_cast_usize_val target
  by_cases hge : UScalar.cast .Usize target ≥ alloc.vec.Vec.len fplan.blocks
  · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; exact absurd h.1 Bool.false_ne_true
  · simp only [hge, ↓reduceIte] at h
    by_cases hss : sliceStart > sliceEnd
    · simp only [hss, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; exact absurd h.1 Bool.false_ne_true
    · have hss' : ¬(sliceStart.val > sliceEnd.val) := mt (uscalar_lt_iff _ _).mpr hss
      simp only [hss, hss', ↓reduceIte] at h ⊢
      by_cases hse : sliceEnd > Slice.len prog
      · simp only [hse, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; exact absurd h.1 Bool.false_ne_true
      · have hse' : ¬(sliceEnd.val > (prog.val.map liftA64Instr).length) := by
          simp only [List.length_map]; intro h'; apply hse; show (Slice.len prog).val < sliceEnd.val; rwa [slice_len_val]
        simp only [hse, hse', ↓reduceIte] at h ⊢
        rcases ok_bind_elim h with ⟨abp, habp, h⟩
        have ⟨_, hgb⟩ := vec_index_ok habp; rw [htv] at hgb
        rw [show (liftAArch64FuncPlan fplan).blocks[target.val]? = some (liftAArch64BlockPlan abp) from by
          simp only [liftAArch64FuncPlan, List.getElem?_map, hgb]; rfl]
        dsimp only; rw [ite_eq_right (by simp [])]
        rcases ok_bind_pair_elim h with ⟨moveEnd, jumpOk, hjmp, h⟩
        have hj' := check_edge_jump_spec prog sliceStart sliceEnd (UScalar.cast .Usize abp.start_idx) hjmp
        rw [u32_cast_usize_val abp.start_idx] at hj'
        rw [show (liftAArch64BlockPlan abp).startIdx = abp.start_idx.val from rfl, ← hj']
        cases jumpOk with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
        | true =>
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
            rcases ok_bind_triple_elim h with ⟨b, am1, st1, hsym, h⟩
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
            | true =>
                simp only [↓reduceIte] at h
                by_cases hltN : alloc.vec.Vec.len am1.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                · simp only [hltN, ↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨b1, hb1, h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h
                  have hltNv : am1.nodes.val.length < noSym := by
                    have : (alloc.vec.Vec.len am1.nodes).val < (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM).val := hltN
                    rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                  have hlt4G : am1.nodes.val.length < 4294967296 := by rw [noSym_eq] at hltNv; omega
                  have hltNv' : (liftSym64Arena am1).length < noSym := by simpa [liftSym64Arena] using hltNv
                  have hEffEq : st1.effects.val.length = st.effects.val.length := by
                    have hloop := hsym
                    have hno : ∀ (n : Nat) (a : RSym64Arena) (s : RA64SymMach) (ok0 : Bool) (c : Std.Usize) (ok' : Bool) (a' : RSym64Arena) (s' : RA64SymMach),
                        moveEnd.val - c.val = n →
                        magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop a m plan fplan prog moveEnd false false s ok0 c = ok (ok', a', s') →
                        s'.effects.val.length = s.effects.val.length := by
                      intro n; induction n with
                      | zero =>
                          intro a s ok0 c ok' a' s' hn hh
                          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at hh
                          rw [loop] at hh; rcases ok_bind_elim hh with ⟨cf, hcf, hlp⟩
                          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
                          cases ok0 with
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hcf
                              rw [← ok_inj hcf] at hlp; dsimp only at hlp; simp only [ok.injEq, Prod.mk.injEq] at hlp; rw [← hlp.2.2]
                          | true =>
                              have hge : ¬(c < moveEnd) := by rw [uscalar_lt_iff]; omega
                              simp only [↓reduceIte, hge] at hcf
                              rw [← ok_inj hcf] at hlp; dsimp only at hlp; simp only [ok.injEq, Prod.mk.injEq] at hlp; rw [← hlp.2.2]
                      | succ k ih =>
                          intro a s ok0 c ok' a' sFin hn hh
                          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at hh
                          rw [loop] at hh; rcases ok_bind_elim hh with ⟨cf, hcf, hlp⟩
                          unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
                          cases ok0 with
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte] at hcf
                              rw [← ok_inj hcf] at hlp; dsimp only at hlp; simp only [ok.injEq, Prod.mk.injEq] at hlp; rw [← hlp.2.2]
                          | true =>
                              have hlt : c < moveEnd := by rw [uscalar_lt_iff]; omega
                              simp only [↓reduceIte, hlt] at hcf
                              rcases ok_bind_triple_elim hcf with ⟨am', s', ok2, hst, hcf⟩
                              rcases ok_bind_elim hcf with ⟨c1, hc1, hcf⟩
                              rw [← ok_inj hcf] at hlp; dsimp only at hlp
                              have heq : s'.effects.val.length = s.effects.val.length := by
                                by_cases hg : c ≥ Slice.len prog
                                · simp only [hg, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hst; rw [← hst.2.1]
                                · simp only [hg, ↓reduceIte] at hst
                                  rcases ok_bind_elim hst with ⟨ai, _, hst⟩
                                  rcases ok_bind_triple_elim hst with ⟨_, _, s2, hs, hst⟩
                                  rcases ok_bind_elim hst with ⟨_, _, hst⟩
                                  simp only [ok.injEq, Prod.mk.injEq] at hst; rw [← hst.2.1]
                                  exact congrArg (fun e => e.val.length) (sym_step_instr_effects_eq_of_false hs)
                              rw [ih am' s' ok2 c1 ok' a' sFin (by have := uscalar_add_ok hc1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) hlp, heq]
                    exact hno (moveEnd.val - sliceStart.val) a st true sliceStart true am1 st1 rfl hloop
                  have hsymS := sym_exec_range_spec hFuncsLen hProgLen hlt4G (by omega) hRL hsym
                  simp only [↓reduceIte] at hsymS
                  rw [← hsymS]
                  have hcm := check_locs_match_syms_spec st1 (alloc.vec.Vec.deref abp.param_locs) expectedSyms hb1
                  simp only [vec_deref_eq, vec_slice_val] at hcm
                  rw [h.1] at hcm
                  rw [← h.2]
                  refine ⟨liftSym64Arena am1, ?_, rfl, by rw [← noSym_eq]; exact hltNv⟩
                  have hcm' : checkLocsMatchSyms (liftSymMachState st1) (liftAArch64BlockPlan abp).paramLocs (u32sToNatList expectedSyms.val) = true := hcm.symm
                  simp only [hltNv', decide_true, hcm', Bool.and_self, ↓reduceIte]
                · simp only [hltN, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; exact absurd h.1 Bool.false_ne_true

private theorem validate_func_prologue_loop0_mono (blocks : alloc.vec.Vec magnetite_ir_v2.BlockV2) (startReg : Std.U8) :
    ∀ (n : Nat) (a : RSym64Arena) (regs exp : alloc.vec.Vec Std.U32) (pi : Std.Usize)
      (aF : RSym64Arena) (regsF expF : alloc.vec.Vec Std.U32),
      ∀ b0, blocks.val[0]? = some b0 → b0.params.val.length - pi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 blocks a regs startReg exp pi = ok (aF, regsF, expF) →
      a.nodes.val.length ≤ aF.nodes.val.length ∧ regsF.val.length = regs.val.length := by
  intro n
  induction n with
  | zero =>
      intro a regs exp pi aF regsF expF b0 hb0 hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0.body at hcf
      rcases ok_bind_elim hcf with ⟨bv, hbv, hcf⟩
      have ⟨_, hgb⟩ := vec_index_ok hbv; have h0u : (0#usize).val = 0 := rfl; rw [h0u, hb0] at hgb; cases hgb
      have hge : ¬(pi < alloc.vec.Vec.len b0.params) := by show ¬(pi.val < (alloc.vec.Vec.len b0.params).val); rw [vec_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop
      simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.1, ← hloop.2.1]; exact ⟨Nat.le_refl _, rfl⟩
  | succ k ih =>
      intro a regs exp pi aF regsF expF b0 hb0 hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0.body at hcf
      rcases ok_bind_elim hcf with ⟨bv, hbv, hcf⟩
      have ⟨_, hgb⟩ := vec_index_ok hbv; have h0u : (0#usize).val = 0 := rfl; rw [h0u, hb0] at hgb; cases hgb
      have hlt : pi < alloc.vec.Vec.len b0.params := by show pi.val < (alloc.vec.Vec.len b0.params).val; rw [vec_len_val]; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at hcf
      rcases ok_bind_pair_elim hcf with ⟨pid, am1, hpid, hcf⟩
      rcases ok_bind_elim hcf with ⟨i3, _, hcf⟩
      rcases ok_bind_pair_elim hcf with ⟨_, back, hbm, hcf⟩
      rcases ok_bind_elim hcf with ⟨exp1, _, hcf⟩
      rcases ok_bind_elim hcf with ⟨pi1, hpi1, hcf⟩
      rw [← ok_inj hcf] at hloop; dsimp only at hloop
      have hrec := ih am1 (back pid) exp1 pi1 aF regsF expF b0 hb0 (by have := uscalar_add_ok hpi1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) hloop
      rw [(vec_index_mut_ok hbm).2.2 pid, List.length_set] at hrec
      exact ⟨Nat.le_trans (intern64_mono hpid) hrec.1, hrec.2⟩

private theorem validate_func_prologue_loop0_spec (blocks : alloc.vec.Vec magnetite_ir_v2.BlockV2) (startReg : Std.U8) (b0 : magnetite_ir_v2.BlockV2)
    (hb0 : blocks.val[0]? = some b0) (hPBnd : b0.params.val.length < 4294967296) :
    ∀ (n : Nat) (a : RSym64Arena) (regs exp : alloc.vec.Vec Std.U32) (pi : Std.Usize)
      (aF : RSym64Arena) (regsF expF : alloc.vec.Vec Std.U32),
      b0.params.val.length - pi.val = n →
      aF.nodes.val.length < 4294967296 →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 blocks a regs startReg exp pi = ok (aF, regsF, expF) →
      (liftSym64Arena aF, u32sToNatList regsF.val, u32sToNatList expF.val) =
        initEntryParamsAux startReg.val (liftSym64Arena a) pi.val n (u32sToNatList regs.val) (u32sToNatList exp.val) := by
  intro n
  induction n with
  | zero =>
      intro a regs exp pi aF regsF expF hn _ h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0.body at hcf
      rcases ok_bind_elim hcf with ⟨bv, hbv, hcf⟩
      have ⟨_, hgb⟩ := vec_index_ok hbv; have h0u : (0#usize).val = 0 := rfl; rw [h0u, hb0] at hgb; cases hgb
      have hge : ¬(pi < alloc.vec.Vec.len b0.params) := by show ¬(pi.val < (alloc.vec.Vec.len b0.params).val); rw [vec_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop
      simp only [ok.injEq, Prod.mk.injEq] at hloop; rw [← hloop.1, ← hloop.2.1, ← hloop.2.2]; rfl
  | succ k ih =>
      intro a regs exp pi aF regsF expF hn hBnd h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0.body at hcf
      rcases ok_bind_elim hcf with ⟨bv, hbv, hcf⟩
      have ⟨_, hgb⟩ := vec_index_ok hbv; have h0u : (0#usize).val = 0 := rfl; rw [h0u, hb0] at hgb; cases hgb
      have hlt : pi < alloc.vec.Vec.len b0.params := by show pi.val < (alloc.vec.Vec.len b0.params).val; rw [vec_len_val]; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at hcf
      rcases ok_bind_pair_elim hcf with ⟨pid, am1, hpid, hcf⟩
      rcases ok_bind_elim hcf with ⟨i3, hi3, hcf⟩
      rcases ok_bind_pair_elim hcf with ⟨_, back, hbm, hcf⟩
      rcases ok_bind_elim hcf with ⟨exp1, hexp1, hcf⟩
      rcases ok_bind_elim hcf with ⟨pi1, hpi1, hcf⟩
      rw [← ok_inj hcf] at hloop; dsimp only at hloop
      have hpi1v := uscalar_add_ok hpi1; have h1u : (1#usize).val = 1 := rfl
      have hi3v : i3.val = startReg.val + pi.val := by rw [uscalar_add_ok hi3, u8_cast_usize_val]
      have hrecMono := validate_func_prologue_loop0_mono blocks startReg k am1 (back pid) exp1 pi1 aF regsF expF b0 hb0 (by omega) hloop
      have hin := intern64_spec (Nat.lt_of_le_of_lt hrecMono.1 hBnd) hpid
      simp only [liftSym64, usize_cast_u32_val (show pi.val < 4294967296 by omega)] at hin
      have hrec := ih am1 (back pid) exp1 pi1 aF regsF expF (by omega) hBnd hloop
      rw [hpi1v, h1u] at hrec
      rw [initEntryParamsAux, ← hin, hrec]
      simp [u32sToNatList, (vec_index_mut_ok hbm).2.2 pid, hi3v, vec_push_ok hexp1, List.map_set]

private theorem validate_func_prologue_loop1_eq (blocks : alloc.vec.Vec magnetite_ir_v2.BlockV2) (startReg : Std.U8)
    (a : RSym64Arena) (regs exp : alloc.vec.Vec Std.U32) (pi : Std.Usize) :
    magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop1 blocks a regs startReg exp pi =
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 blocks a regs startReg exp pi := rfl

private theorem validate_func_prologue_spec (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (f : magnetite_ir_v2.FunctionV2)
    (fplan : RA64FuncPlan) (prog : Slice RA64Instr) {res : Bool}
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue m plan f fplan prog = ok res) :
    res = true →
      validateFuncPrologue (liftModuleV2 m) (liftAArch64Plan plan) (liftFunctionV2 f)
        (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) = true := by
  intro hRes; subst hRes
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue at h
  unfold validateFuncPrologue
  by_cases hf1 : fplan.frame_bytes < 16#u32
  · simp only [hf1, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
  · have hf1' : ¬(fplan.frame_bytes.val < 16) := hf1
    simp only [hf1, ↓reduceIte] at h
    by_cases hf2 : fplan.frame_bytes > 2048#u32
    · simp only [hf2, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
    · have hf2' : ¬(fplan.frame_bytes.val > 2048) := hf2
      simp only [hf2, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨frem, hfrem, h⟩
      have hfremv : frem.val = fplan.frame_bytes.val % 16 := by
        simp only [HMod.hMod, UScalar.rem, show ((16#u32).val != 0) = true from rfl, ↓reduceIte, ok.injEq] at hfrem
        rw [← hfrem]; rfl
      by_cases hf3 : frem ≠ 0#u32
      · simp only [hf3, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
      · push Not at hf3
        have hf3' : fplan.frame_bytes.val % 16 = 0 := by rw [← hfremv, hf3]; rfl
        simp only [hf3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨csv, hcsv, h⟩
        have hcsv' := check_saved_regs_valid_spec (alloc.vec.Vec.deref fplan.saved_regs) hcsv
        simp only [vec_deref_eq, vec_slice_val] at hcsv'
        cases csv with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        | true =>
            simp only [↓reduceIte] at h
            have hcsvT : checkSavedRegsValid (u8sToRegList fplan.saved_regs.val) = true := hcsv'.symm
            -- Common tail after checking hasMem && !regInList savedRegs regX28
            have htail : ∀ (hMemX28 : (decide ((liftModuleV2 m).memSize > 0) && !regInList (u8sToRegList fplan.saved_regs.val) regX28) = false),
                ((do
                  let i3 ← fplan.spill_slots + UScalar.cast .U32 (alloc.vec.Vec.len fplan.saved_regs)
                  let i4 ← i3 + 2#u32
                  let min_frame ← i4 * 8#u32
                  if min_frame > fplan.frame_bytes then ok false
                  else if alloc.vec.Vec.len fplan.blocks != alloc.vec.Vec.len f.blocks then ok false
                  else do
                    let b2 ← alloc.vec.Vec.is_empty fplan.blocks
                    if b2 then ok false
                    else do
                      let bv ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice magnetite_ir_v2.BlockV2) f.blocks 0#usize
                      if alloc.vec.Vec.len bv.params >= UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM then ok false
                      else do
                        let max_args ← if m.mem_size > 0#u32 then ok 7#usize else ok 8#usize
                        if alloc.vec.Vec.len bv.params > max_args then ok false
                        else do
                          let entry := UScalar.cast .Usize fplan.entry_idx
                          let abp ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RA64BlockPlan) fplan.blocks 0#usize
                          let b0_start := UScalar.cast .Usize abp.start_idx
                          let fixed_pro_len ← 3#usize + alloc.vec.Vec.len fplan.saved_regs
                          let i11 ← entry + fixed_pro_len
                          if i11 > b0_start then ok false
                          else if b0_start > Slice.len prog then ok false
                          else do
                            let ai ← Slice.index_usize prog entry
                            let i13 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr ai
                            let i15 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.SubImm true magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP (UScalar.cast .U16 fplan.frame_bytes))
                            if i13 != i15 then ok false
                            else do
                              let i16 ← entry + 1#usize
                              let ai1 ← Slice.index_usize prog i16
                              let i17 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr ai1
                              let i18 ← fplan.frame_bytes - 16#u32
                              let i19 ← i18 / 8#u32
                              let i21 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.StrXImm magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_FP magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP (UScalar.cast .U16 i19))
                              if i17 != i21 then ok false
                              else do
                                let i22 ← entry + 2#usize
                                let ai2 ← Slice.index_usize prog i22
                                let i23 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr ai2
                                let i24 ← fplan.frame_bytes - 8#u32
                                let i25 ← i24 / 8#u32
                                let i27 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.encode_a64_instr (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.StrXImm magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_LR magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_SP (UScalar.cast .U16 i25))
                                if i23 != i27 then ok false
                                else do
                                  let i28 ← entry + 3#usize
                                  let b3 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_prologue_saves prog (alloc.vec.Vec.deref fplan.saved_regs) fplan.frame_bytes i28
                                  if b3 then do
                                    let (mb_id, arena) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.intern64 { nodes := alloc.vec.Vec.new RSym64 } magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64.MemBase
                                    let v ← alloc.vec.from_elem_global core.clone.CloneU32 magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM 32#usize
                                    let v1 ← alloc.vec.from_elem_global core.clone.CloneU32 magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM (UScalar.cast .Usize fplan.spill_slots)
                                    let i30 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.choose_u32 (m.mem_size > 0#u32) mb_id magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                    let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0)
                                    let (v2, start_reg) ← if m.mem_size > 0#u32 then ok (index_mut_back i30, magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X1) else ok (index_mut_back i30, magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0)
                                    let (arena1, v3, expected_syms) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_prologue_loop0 f.blocks arena v2 start_reg (alloc.vec.Vec.new Std.U32) 0#usize
                                    let i32 ← entry + fixed_pro_len
                                    let (b4, arena2, st) ← magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range arena1 m plan fplan prog i32 b0_start false true { regs := v3, spills := v1, effects := alloc.vec.Vec.new RA64MachEff, flags := none }
                                    if b4 then
                                      if m.mem_size > 0#u32 then do
                                        let i34 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) st.regs (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X28)
                                        if i34 != mb_id then ok false
                                        else if alloc.vec.Vec.len arena2.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM then do
                                          let abp1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RA64BlockPlan) fplan.blocks 0#usize
                                          magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms st (alloc.vec.Vec.deref abp1.param_locs) (alloc.vec.Vec.deref expected_syms)
                                        else ok false
                                      else if alloc.vec.Vec.len arena2.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM then do
                                        let abp1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RA64BlockPlan) fplan.blocks 0#usize
                                        magnetite_ir_v2.magnetite_v2_validator.aarch64_val.check_locs_match_syms st (alloc.vec.Vec.deref abp1.param_locs) (alloc.vec.Vec.deref expected_syms)
                                      else ok false
                                    else ok false
                                  else ok false) = ok true) →
                validateFuncPrologue (liftModuleV2 m) (liftAArch64Plan plan) (liftFunctionV2 f)
                  (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) = true := by
              intro hMemX28 ht
              unfold validateFuncPrologue; dsimp only
              simp only [liftAArch64FuncPlan, liftFunctionV2, hf1', hf2', hf3', bne_self_eq_false, decide_false,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcsvT, Bool.not_true, hMemX28]
              simp only [] at ht
              rcases ok_bind_elim ht with ⟨i3, hi3, ht⟩
              rcases ok_bind_elim ht with ⟨i4, hi4, ht⟩
              rcases ok_bind_elim ht with ⟨minF, hminF, ht⟩
              have hminFv : minF.val = (fplan.spill_slots.val + fplan.saved_regs.val.length + 2) * 8 := by
                have hminLe : minF.val ≤ fplan.frame_bytes.val := by
                  by_cases hgt : minF > fplan.frame_bytes
                  · simp only [hgt, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                  · exact Nat.le_of_not_lt hgt
                have hcsvLen : fplan.saved_regs.val.length < 4294967296 := by
                  have huniq : ∀ (xs : List Nat), checkSavedRegsValid xs = true → xs.Nodup ∧ ∀ r ∈ xs, r ∈ List.range 32 := by
                    intro xs; induction xs with
                    | nil => intro _; exact ⟨List.nodup_nil, fun _ h => by simp at h⟩
                    | cons x xr ih =>
                        intro hc; unfold checkSavedRegsValid at hc
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                        rcases ih hc.2 with ⟨hnd, hsub⟩
                        have hx19_28 : 19 ≤ x ∧ x ≤ 28 := by
                          unfold isCalleeSavedRegA64 at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
                        exact ⟨List.nodup_cons.mpr ⟨(fun hm => by
                          have hnot := hc.1.2
                          rw [List.contains_iff_mem.mpr hm] at hnot
                          cases hnot), hnd⟩,
                          fun r hr => by
                            rcases List.mem_cons.mp hr with rfl | hrm
                            · exact List.mem_range.mpr (by omega)
                            · exact hsub r hrm⟩
                  rcases huniq (u8sToRegList fplan.saved_regs.val) hcsvT with ⟨hnd, hsub⟩
                  have hlen_le : ∀ {α : Type} [DecidableEq α] (xs ys : List α),
                      xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
                    intro α _ xs
                    induction xs with
                    | nil => intro _ _ _; exact Nat.zero_le _
                    | cons a rest ih =>
                        intro ys hnd' hsub'
                        have ⟨hna, hnda⟩ := List.nodup_cons.mp hnd'
                        have ha : a ∈ ys := hsub' a (List.mem_cons_self ..)
                        have hsub2 : ∀ x ∈ rest, x ∈ ys.erase a := fun x hx =>
                          (List.mem_erase_of_ne (fun e => hna (by rwa [← e]))).mpr (hsub' x (List.mem_cons_of_mem _ hx))
                        have hrec := ih (ys.erase a) hnda hsub2
                        have hlenE := List.length_erase_of_mem ha
                        have hpos : 0 < ys.length := List.length_pos_of_mem ha
                        rw [hlenE] at hrec; simp only [List.length_cons]; omega
                  have hsub19 : ∀ r ∈ u8sToRegList fplan.saved_regs.val, r ∈ List.range' 19 10 := by
                    intro r hr
                    have hlt29 := List.mem_range.mp (hsub r hr)
                    have hge19 : 19 ≤ r ∧ r ≤ 28 := by
                      have hmem : ∀ xs, checkSavedRegsValid xs = true → ∀ y ∈ xs, 19 ≤ y ∧ y ≤ 28 := by
                        intro xs; induction xs with
                        | nil => intro _ _ h; simp at h
                        | cons x xr ih =>
                            intro hc y hy; unfold checkSavedRegsValid at hc
                            simp only [Bool.and_eq_true] at hc
                            rcases List.mem_cons.mp hy with rfl | hyt
                            · unfold isCalleeSavedRegA64 at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1
                            · exact ih hc.2 y hyt
                      exact hmem _ hcsvT r hr
                    exact List.mem_range'_1.mpr ⟨hge19.1, Nat.lt_of_le_of_lt hge19.2 (by decide)⟩
                  have hle := hlen_le (u8sToRegList fplan.saved_regs.val) (List.range' 19 10) hnd hsub19
                  simp only [u8sToRegList, List.length_map, List.length_range'] at hle; omega
                rw [uscalar_mul_ok hminF, uscalar_add_ok hi4, uscalar_add_ok hi3,
                    usize_cast_u32_val (by rw [vec_len_val]; exact hcsvLen), vec_len_val]; rfl
              by_cases hmin : minF > fplan.frame_bytes
              · simp only [hmin, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
              · have hmin' : ¬((fplan.spill_slots.val + fplan.saved_regs.val.length + 2) * 8 > fplan.frame_bytes.val) := by
                  rw [← hminFv]; exact mt (uscalar_lt_iff _ _).mpr hmin
                simp only [hmin, ↓reduceIte] at ht ⊢
                by_cases hbl : alloc.vec.Vec.len fplan.blocks ≠ alloc.vec.Vec.len f.blocks
                · simp only [hbl, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                · push Not at hbl
                  have hbl' : fplan.blocks.val.length = f.blocks.val.length := by have := congrArg UScalar.val hbl; rwa [vec_len_val, vec_len_val] at this
                  simp only [hbl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht ⊢
                  rcases ok_bind_elim ht with ⟨emp, hemp, ht⟩
                  cases emp with
                  | true => simp only [↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                  | false =>
                      have hne : fplan.blocks.val ≠ [] := by
                        rw [alloc.vec.Vec.is_empty] at hemp; simp only [ok.injEq] at hemp
                        exact fun hn => by simp [hn] at hemp
                      have hposP : 0 < fplan.blocks.val.length := List.length_pos_of_ne_nil hne
                      have hposF : 0 < f.blocks.val.length := by omega
                      simp only [Bool.false_eq_true, ↓reduceIte] at ht
                      rcases ok_bind_elim ht with ⟨bv, hbv, ht⟩
                      have ⟨_, hgb0⟩ := vec_index_ok hbv; have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgb0
                      by_cases hpBig : alloc.vec.Vec.len bv.params ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                      · simp only [hpBig, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                      · have hpOk : bv.params.val.length < noSym := by
                          have := Nat.lt_of_not_ge hpBig; rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                        simp only [hpBig, ↓reduceIte] at ht
                        rcases ok_bind_elim ht with ⟨maxA, hmaxA, ht⟩
                        by_cases hpMax : alloc.vec.Vec.len bv.params > maxA
                        · simp only [hpMax, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                        · have hpMax' : ¬(bv.params.val.length > if (liftModuleV2 m).memSize > 0 then 7 else 8) := by
                            have := Nat.le_of_not_lt hpMax; rw [vec_len_val] at this
                            by_cases hm : m.mem_size > 0#u32
                            · simp only [hm, ↓reduceIte, ok.injEq] at hmaxA; subst hmaxA
                              have hm' : (liftModuleV2 m).memSize > 0 := hm
                              simp only [hm', ↓reduceIte]; change bv.params.val.length ≤ 7 at this; omega
                            · simp only [hm, ↓reduceIte, ok.injEq] at hmaxA; subst hmaxA
                              have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                              simp only [hm', ↓reduceIte]; change bv.params.val.length ≤ 8 at this; omega
                          simp only [hpMax, ↓reduceIte] at ht
                          rcases ok_bind_elim ht with ⟨abp, habp, ht⟩
                          have ⟨_, hgp0⟩ := vec_index_ok habp; rw [h0u] at hgp0
                          rcases ok_bind_elim ht with ⟨fpl, hfpl, ht⟩
                          rcases ok_bind_elim ht with ⟨i11, hi11, ht⟩
                          have hproV : fpl.val = 3 + fplan.saved_regs.val.length := by rw [uscalar_add_ok hfpl, vec_len_val]; rfl
                          have hi11v : i11.val = fplan.entry_idx.val + (3 + fplan.saved_regs.val.length) := by rw [uscalar_add_ok hi11, u32_cast_usize_val, hproV]
                          by_cases h11gt : i11 > UScalar.cast .Usize abp.start_idx
                          · simp only [h11gt, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                          · simp only [h11gt, ↓reduceIte] at ht
                            have h11le : fplan.entry_idx.val + (3 + fplan.saved_regs.val.length) ≤ abp.start_idx.val := by
                              have := Nat.le_of_not_lt h11gt; rwa [u32_cast_usize_val, hi11v] at this
                            by_cases hb0gt : UScalar.cast .Usize abp.start_idx > Slice.len prog
                            · simp only [hb0gt, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                            · simp only [hb0gt, ↓reduceIte] at ht
                              have hb0le : abp.start_idx.val ≤ prog.val.length := by
                                have := Nat.le_of_not_lt hb0gt; rwa [slice_len_val, u32_cast_usize_val] at this
                              rw [show (f.blocks.val.map liftBlockV2)[0]? = some (liftBlockV2 bv) from by rw [List.getElem?_map, hgb0]; rfl,
                                  show (fplan.blocks.val.map liftAArch64BlockPlan)[0]? = some (liftAArch64BlockPlan abp) from by rw [List.getElem?_map, hgp0]; rfl]
                              simp only [liftBlockV2, liftAArch64BlockPlan, u32sToNatList, List.length_map,
                                Nat.not_le_of_lt hpOk, hpMax',                                 List.length_map, Nat.not_lt_of_ge hb0le]
                              rcases ok_bind_elim ht with ⟨ai0, hai0, ht⟩
                              rcases ok_bind_elim ht with ⟨enc0, henc0, ht⟩
                              rcases ok_bind_elim ht with ⟨exp0, hexp0, ht⟩
                              by_cases hn0 : enc0 ≠ exp0
                              · simp only [hn0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                              · push Not at hn0; subst hn0; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
                                rcases ok_bind_elim ht with ⟨e1i, he1i, ht⟩
                                rcases ok_bind_elim ht with ⟨ai1, hai1, ht⟩
                                rcases ok_bind_elim ht with ⟨enc1, henc1, ht⟩
                                rcases ok_bind_elim ht with ⟨i18, hi18, ht⟩
                                rcases ok_bind_elim ht with ⟨i19, hi19, ht⟩
                                rcases ok_bind_elim ht with ⟨exp1, hexp1, ht⟩
                                by_cases hn1 : enc1 ≠ exp1
                                · simp only [hn1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                                · push Not at hn1; subst hn1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
                                  rcases ok_bind_elim ht with ⟨e2i, he2i, ht⟩
                                  rcases ok_bind_elim ht with ⟨ai2, hai2, ht⟩
                                  rcases ok_bind_elim ht with ⟨enc2, henc2, ht⟩
                                  rcases ok_bind_elim ht with ⟨i24, hi24, ht⟩
                                  rcases ok_bind_elim ht with ⟨i25, hi25, ht⟩
                                  rcases ok_bind_elim ht with ⟨exp2, hexp2, ht⟩
                                  by_cases hn2 : enc2 ≠ exp2
                                  · simp only [hn2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                                  · push Not at hn2; subst hn2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
                                    rcases ok_bind_elim ht with ⟨e3i, he3i, ht⟩
                                    rcases ok_bind_elim ht with ⟨b3, hb3, ht⟩
                                    cases b3 with
                                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht
                                    | true =>
                                        simp only [↓reduceIte] at ht
                                        have ⟨_, hg0⟩ := slice_index_ok hai0; rw [u32_cast_usize_val] at hg0
                                        have ⟨_, hg1⟩ := slice_index_ok hai1; rw [uscalar_add_ok he1i, show (1#usize).val = 1 from rfl, u32_cast_usize_val] at hg1
                                        have ⟨_, hg2⟩ := slice_index_ok hai2; rw [uscalar_add_ok he2i, show (2#usize).val = 2 from rfl, u32_cast_usize_val] at hg2
                                        rw [show (prog.val.map liftA64Instr)[fplan.entry_idx.val]? = some (liftA64Instr ai0) from by rw [List.getElem?_map, hg0]; rfl,
                                            show (prog.val.map liftA64Instr)[fplan.entry_idx.val + 1]? = some (liftA64Instr ai1) from by rw [List.getElem?_map, hg1]; rfl,
                                            show (prog.val.map liftA64Instr)[fplan.entry_idx.val + 2]? = some (liftA64Instr ai2) from by rw [List.getElem?_map, hg2]; rfl]
                                        have he0Eq : encodeA64Instr (liftA64Instr ai0) = encodeA64Instr (.subImm true regSp regSp (UInt16.ofNat fplan.frame_bytes.val)) := by
                                          rw [← encode_a64_instr_spec ai0 henc0, encode_a64_instr_spec _ hexp0]
                                          simp only [liftA64Instr, reg_sp_val]; congr 1
                                        have he1Eq : encodeA64Instr (liftA64Instr ai1) = encodeA64Instr (.strXImm regFp regSp (UInt16.ofNat ((fplan.frame_bytes.val - 16) / 8))) := by
                                          have h19v : i19.val = (fplan.frame_bytes.val - 16) / 8 := by
                                            have hd := UScalar.div_spec (x := i18) (y := 8#u32) (by decide)
                                            rw [hi19] at hd; rcases hd with ⟨z, hz, hzv⟩; have hz' := ok_inj hz; subst hz'; rw [hzv, (uscalar_sub_ok hi18).2]; rfl
                                          rw [← encode_a64_instr_spec ai1 henc1, encode_a64_instr_spec _ hexp1]
                                          simp only [liftA64Instr, reg_fp_val, reg_sp_val]; congr 2
                                          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                                          show (UScalar.cast .U16 i19).bv.toNat = _
                                          rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]; exact congrArg (· % 2 ^ 16) h19v
                                        have he2Eq : encodeA64Instr (liftA64Instr ai2) = encodeA64Instr (.strXImm regLr regSp (UInt16.ofNat ((fplan.frame_bytes.val - 8) / 8))) := by
                                          have h25v : i25.val = (fplan.frame_bytes.val - 8) / 8 := by
                                            have hd := UScalar.div_spec (x := i24) (y := 8#u32) (by decide)
                                            rw [hi25] at hd; rcases hd with ⟨z, hz, hzv⟩; have hz' := ok_inj hz; subst hz'; rw [hzv, (uscalar_sub_ok hi24).2]; rfl
                                          rw [← encode_a64_instr_spec ai2 henc2, encode_a64_instr_spec _ hexp2]
                                          simp only [liftA64Instr, reg_lr_val, reg_sp_val]; congr 2
                                          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                                          show (UScalar.cast .U16 i25).bv.toNat = _
                                          rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]; exact congrArg (· % 2 ^ 16) h25v
                                        have hb3' := check_prologue_saves_spec prog (alloc.vec.Vec.deref fplan.saved_regs) fplan.frame_bytes e3i hProgLen hb3
                                        simp only [uscalar_add_ok he3i, u32_cast_usize_val] at hb3'
                                        simp only [he0Eq, he1Eq, he2Eq, bne_self_eq_false]
                                        -- Now refine intern64(MemBase), from_elem, choose_u32, loop0, sym_exec_range, check_locs_match_syms
                                        rcases ok_bind_pair_elim ht with ⟨mbId, am0, hmb, ht⟩
                                        rcases ok_bind_elim ht with ⟨v, hv, ht⟩
                                        rcases ok_bind_elim ht with ⟨v1, hv1, ht⟩
                                        rcases ok_bind_elim ht with ⟨i30, hi30, ht⟩
                                        rcases ok_bind_pair_elim ht with ⟨_, back0, hbm0, ht⟩
                                        rcases ok_bind_pair_elim ht with ⟨v2, sr, hv2sr, ht⟩
                                        rcases ok_bind_triple_elim ht with ⟨am1, v3, expSyms, hlp0, ht⟩
                                        rcases ok_bind_elim ht with ⟨i32, hi32, ht⟩
                                        rcases ok_bind_triple_elim ht with ⟨b4, am2, st1, hsym, ht⟩
                                        cases b4 with
                                        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht
                                        | true =>
                                            simp only [↓reduceIte] at ht
                                            have hRegs0Len : v2.val.length = 32 := by
                                              have hvl := vec_from_elem_ok rfl hv
                                              have hbe := (vec_index_mut_ok hbm0).2.2 i30
                                              by_cases hms : m.mem_size > 0#u32
                                              · simp only [hms, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hv2sr; rw [← hv2sr.1, hbe, List.length_set, hvl]; simp
                                              · simp only [hms, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hv2sr; rw [← hv2sr.1, hbe, List.length_set, hvl]; simp
                                            have hlp0m := validate_func_prologue_loop0_mono f.blocks sr bv.params.val.length am0 v2 (alloc.vec.Vec.new Std.U32) 0#usize am1 v3 expSyms bv hgb0 (by change bv.params.val.length - 0 = _; omega) hlp0
                                            have hsymM := sym_exec_range_mono (by rw [hlp0m.2, hRegs0Len]) hsym
                                            have hFinal : am2.nodes.val.length < noSym ∧
                                                (m.mem_size > 0#u32 → ∃ x, st1.regs.val[regX28]? = some x ∧ x = mbId) ∧
                                                checkLocsMatchSyms (liftSymMachState st1) (liftAArch64BlockPlan abp).paramLocs (u32sToNatList expSyms.val) = true := by
                                              by_cases hm : m.mem_size > 0#u32
                                              · simp only [hm, ↓reduceIte] at ht
                                                rcases ok_bind_elim ht with ⟨x28, hx28, ht⟩
                                                by_cases hne28 : x28 ≠ mbId
                                                · simp only [hne28, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                                                · push Not at hne28; subst hne28
                                                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
                                                  by_cases hN : alloc.vec.Vec.len am2.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                                  · simp only [hN, ↓reduceIte] at ht
                                                    rcases ok_bind_elim ht with ⟨abp1, habp1, ht⟩
                                                    have ⟨_, hgp1⟩ := vec_index_ok habp1; rw [h0u, hgp0] at hgp1; cases hgp1
                                                    have hcm := check_locs_match_syms_spec st1 (alloc.vec.Vec.deref abp.param_locs) (alloc.vec.Vec.deref expSyms) ht
                                                    simp only [vec_deref_eq, vec_slice_val] at hcm
                                                    have ⟨_, hg28⟩ := vec_index_ok hx28; rw [u8_cast_usize_val, reg_x28_val] at hg28
                                                    have hNv : am2.nodes.val.length < noSym := by
                                                      have := hN; change (alloc.vec.Vec.len am2.nodes).val < _ at this
                                                      rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                                                    exact ⟨hNv, fun _ => ⟨x28, hg28, rfl⟩, hcm.symm⟩
                                                  · simp only [hN, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                                              · simp only [hm, ↓reduceIte] at ht
                                                by_cases hN : alloc.vec.Vec.len am2.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                                · simp only [hN, ↓reduceIte] at ht
                                                  rcases ok_bind_elim ht with ⟨abp1, habp1, ht⟩
                                                  have ⟨_, hgp1⟩ := vec_index_ok habp1; rw [h0u, hgp0] at hgp1; cases hgp1
                                                  have hcm := check_locs_match_syms_spec st1 (alloc.vec.Vec.deref abp.param_locs) (alloc.vec.Vec.deref expSyms) ht
                                                  simp only [vec_deref_eq, vec_slice_val] at hcm
                                                  have hNv : am2.nodes.val.length < noSym := by
                                                    have := hN; change (alloc.vec.Vec.len am2.nodes).val < _ at this
                                                    rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                                                  exact ⟨hNv, fun h' => absurd h' hm, hcm.symm⟩
                                                · simp only [hN, ↓reduceIte, ok.injEq] at ht; exact absurd ht Bool.false_ne_true
                                            have hN4G : am2.nodes.val.length < 4294967296 := by have := hFinal.1; rw [noSym_eq] at this; omega
                                            have hmbS := intern64_spec (Nat.lt_of_le_of_lt (Nat.le_trans hlp0m.1 hsymM.1) hN4G) hmb
                                            simp only [liftSym64Arena, liftSym64] at hmbS
                                            have hlp0S := validate_func_prologue_loop0_spec f.blocks sr bv hgb0 (by rw [noSym_eq] at hpOk; omega)
                                              bv.params.val.length am0 v2 (alloc.vec.Vec.new Std.U32) 0#usize am1 v3 expSyms
                                              (by change bv.params.val.length - 0 = _; omega) (Nat.lt_of_le_of_lt hsymM.1 hN4G) hlp0
                                            have hEff0 : st1.effects.val.length = 0 := by
                                              have hno : ∀ (n : Nat) (a : RSym64Arena) (s : RA64SymMach) (ok0 : Bool) (c : Std.Usize) (ok' : Bool) (a' : RSym64Arena) (sFin : RA64SymMach),
                                                  abp.start_idx.val - c.val = n →
                                                  magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop a m plan fplan prog (UScalar.cast .Usize abp.start_idx) false true s ok0 c = ok (ok', a', sFin) →
                                                  sFin.effects.val.length = s.effects.val.length := by
                                                intro n; induction n with
                                                | zero =>
                                                    intro a s ok0 c ok' a' sFin hn hh
                                                    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at hh
                                                    rw [loop] at hh; rcases ok_bind_elim hh with ⟨cf, hcf, hlp⟩
                                                    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
                                                    cases ok0 with
                                                    | false =>
                                                        simp only [Bool.false_eq_true, ↓reduceIte] at hcf
                                                        rw [← ok_inj hcf] at hlp; dsimp only at hlp; simp only [ok.injEq, Prod.mk.injEq] at hlp; rw [← hlp.2.2]
                                                    | true =>
                                                        have hge : ¬(c < UScalar.cast .Usize abp.start_idx) := by rw [uscalar_lt_iff, u32_cast_usize_val]; omega
                                                        simp only [↓reduceIte, hge] at hcf
                                                        rw [← ok_inj hcf] at hlp; dsimp only at hlp; simp only [ok.injEq, Prod.mk.injEq] at hlp; rw [← hlp.2.2]
                                                | succ k ih =>
                                                    intro a s ok0 c ok' a' sFin hn hh
                                                    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop at hh
                                                    rw [loop] at hh; rcases ok_bind_elim hh with ⟨cf, hcf, hlp⟩
                                                    unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.sym_exec_range_loop.body at hcf
                                                    cases ok0 with
                                                    | false =>
                                                        simp only [Bool.false_eq_true, ↓reduceIte] at hcf
                                                        rw [← ok_inj hcf] at hlp; dsimp only at hlp; simp only [ok.injEq, Prod.mk.injEq] at hlp; rw [← hlp.2.2]
                                                    | true =>
                                                        have hlt : c < UScalar.cast .Usize abp.start_idx := by rw [uscalar_lt_iff, u32_cast_usize_val]; omega
                                                        simp only [↓reduceIte, hlt] at hcf
                                                        rcases ok_bind_triple_elim hcf with ⟨am', s', ok2, hst, hcf⟩
                                                        rcases ok_bind_elim hcf with ⟨c1, hc1, hcf⟩
                                                        rw [← ok_inj hcf] at hlp; dsimp only at hlp
                                                        have heq : s'.effects.val.length = s.effects.val.length := by
                                                          by_cases hg : c ≥ Slice.len prog
                                                          · simp only [hg, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hst; rw [← hst.2.1]
                                                          · simp only [hg, ↓reduceIte] at hst
                                                            rcases ok_bind_elim hst with ⟨ai, _, hst⟩
                                                            rcases ok_bind_triple_elim hst with ⟨_, _, s2, hs, hst⟩
                                                            rcases ok_bind_elim hst with ⟨_, _, hst⟩
                                                            simp only [ok.injEq, Prod.mk.injEq] at hst; rw [← hst.2.1]
                                                            exact congrArg (fun e => e.val.length) (sym_step_instr_effects_eq_of_false hs)
                                                        rw [ih am' s' ok2 c1 ok' a' sFin (by have := uscalar_add_ok hc1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) hlp, heq]
                                              exact hno (abp.start_idx.val - i32.val) am1 _ true i32 true am2 st1 rfl hsym
                                            have hsymS := sym_exec_range_spec hFuncsLen hProgLen hN4G (by omega) (by rw [hlp0m.2, hRegs0Len]) hsym
                                            simp only [↓reduceIte, uscalar_add_ok hi32, u32_cast_usize_val, hproV] at hsymS
                                            have hsrEq : sr.val = if (liftModuleV2 m).memSize > 0 then regX1 else regX0 := by
                                              by_cases hm : m.mem_size > 0#u32
                                              · simp only [hm, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hv2sr
                                                have hm' : (liftModuleV2 m).memSize > 0 := hm
                                                rw [← hv2sr.2, reg_x1_val]; simp [hm']
                                              · simp only [hm, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hv2sr
                                                have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                                                rw [← hv2sr.2, reg_x0_val]; simp [hm']
                                            have hv2Eq : u32sToNatList v2.val = (List.replicate 32 noSym).set regX0 (if (liftModuleV2 m).memSize > 0 then mbId.val else noSym) := by
                                              have hfe := vec_from_elem_ok rfl hv
                                              have hbe := (vec_index_mut_ok hbm0).2.2 i30
                                              have hch := choose_u32_spec _ _ _ hi30
                                              have hv2' : v2 = back0 i30 := by
                                                by_cases hm : m.mem_size > 0#u32 <;> (simp only [hm, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hv2sr; exact hv2sr.1.symm)
                                              rw [hv2', hbe, hch, u32sToNatList, List.map_set, u8_cast_usize_val, reg_x0_val, hfe]
                                              simp only [List.map_replicate, no_sym_val, noSym_eq]
                                              by_cases hm : m.mem_size > 0#u32
                                              · have hm' : (liftModuleV2 m).memSize > 0 := hm
                                                simp [hm, hm']
                                              · have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                                                simp [hm, hm', no_sym_val]
                                            have hv1Eq : u32sToNatList v1.val = List.replicate fplan.spill_slots.val noSym := by
                                              have hfe := vec_from_elem_ok rfl hv1
                                              rw [u32sToNatList, hfe, List.map_replicate, u32_cast_usize_val, no_sym_val, noSym_eq]
                                            have hmbS' : (liftSym64Arena am0, mbId.val) = intern64 [] .memBase := by
                                              exact hmbS
                                            rw [← hmbS']
                                            have h0u' : (0#usize).val = 0 := rfl
                                            rw [h0u', hsrEq, hv2Eq] at hlp0S
                                            have hnilExp : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                                            rw [hnilExp] at hlp0S
                                            rw [← hlp0S]
                                            simp only [liftSymMachState, hv1Eq, show (alloc.vec.Vec.new RA64MachEff).val = [] from rfl, List.map_nil, Option.map_none] at hsymS
                                            have hstEq : ({ regs := u32sToNatList v3.val, spills := List.replicate fplan.spill_slots.val noSym, effects := [], flags := none } : SymMachState) =
                                                liftSymMachState { regs := v3, spills := v1, effects := alloc.vec.Vec.new RA64MachEff, flags := none } := by
                                              simp [liftSymMachState, hv1Eq, show (alloc.vec.Vec.new RA64MachEff).val = [] from rfl]
                                            have hbt : checkPrologueSaves (List.map liftA64Instr prog.val) (u8sToRegList fplan.saved_regs.val) fplan.frame_bytes.val (fplan.entry_idx.val + 3) = true := by
                                              simpa [vec_deref_eq, vec_slice_val] using hb3'.symm
                                            rw [hbt]
                                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                              show (u8sToRegList fplan.saved_regs.val).length = fplan.saved_regs.val.length from by simp [u8sToRegList],
                                              hmin', hbl', bne_self_eq_false, Nat.not_lt_of_ge h11le,
                                              decide_false, Bool.or_self]
                                            simp only [liftAArch64FuncPlan] at hsymS
                                            rw [← hsymS]
                                            have hx28Ok : (decide ((liftModuleV2 m).memSize > 0) && (u32sToNatList st1.regs.val)[regX28]? != some mbId.val) = false := by
                                              by_cases hm : m.mem_size > 0#u32
                                              · rcases hFinal.2.1 hm with ⟨x, hgx, hxe⟩; subst hxe
                                                simp [u32sToNatList, List.getElem?_map, hgx]
                                              · have hm' : ¬((liftModuleV2 m).memSize > 0) := fun h' => hm ((uscalar_lt_iff _ _).mpr h')
                                                simp [hm']
                                            dsimp only
                                            rw [hx28Ok]
                                            simp only [Bool.false_eq_true, ↓reduceIte,
                                              show (liftSym64Arena am2).length < noSym from by simpa [liftSym64Arena] using hFinal.1,
                                              decide_true, Bool.true_and]
                                            simpa [liftSymMachState, liftAArch64BlockPlan, u32sToNatList] using hFinal.2.2
            by_cases hm : m.mem_size > 0#u32
            · conv at h => lhs; rw [show (if m.mem_size > 0#u32 then _ else _) = _ from ite_eq_left hm]
              rcases ok_bind_elim h with ⟨b1, hb1, h⟩
              have hb1' := reg_in_list_spec (alloc.vec.Vec.deref fplan.saved_regs) _ hb1
              simp only [vec_deref_eq, vec_slice_val, reg_x28_val] at hb1'
              cases b1 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
              | true =>
                  conv at h => lhs; rw [show (if true = true then _ else _) = _ from ite_eq_left rfl]
                  simp only [lift, bind_ok] at h
                  exact htail (by simp [← hb1']) h
            · conv at h => lhs; rw [show (if m.mem_size > 0#u32 then _ else _) = _ from ite_eq_right hm]
              have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
              simp only [lift, bind_ok] at h
              exact htail (by simp [hm']) h

private theorem validate_single_aarch64_block_spec (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (f : magnetite_ir_v2.FunctionV2)
    (fplan : RA64FuncPlan) (prog : Slice RA64Instr) (bi : Std.Usize) {res : Bool}
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_single_aarch64_block m plan f fplan prog bi = ok res) :
    res = true →
      validateSingleAArch64Block (liftModuleV2 m) (liftAArch64Plan plan) (liftFunctionV2 f)
        (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) bi.val = true := by
  intro hRes; subst hRes
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_single_aarch64_block at h
  unfold validateSingleAArch64Block
  rcases ok_bind_elim h with ⟨block, hblk, h⟩
  rcases ok_bind_elim h with ⟨bplan, hbp, h⟩
  have ⟨_, hgb⟩ := vec_index_ok hblk
  have ⟨_, hgp⟩ := vec_index_ok hbp
  rw [show (liftFunctionV2 f).blocks[bi.val]? = some (liftBlockV2 block) from by simp only [liftFunctionV2, List.getElem?_map, hgb]; rfl,
      show (liftAArch64FuncPlan fplan).blocks[bi.val]? = some (liftAArch64BlockPlan bplan) from by simp only [liftAArch64FuncPlan, List.getElem?_map, hgp]; rfl]
  simp only [lift, bind_ok] at h
  by_cases h1 : UScalar.cast .Usize bplan.start_idx > UScalar.cast .Usize bplan.end_idx
  · simp only [h1, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
  · have h1' : ¬(bplan.start_idx.val > bplan.end_idx.val) := by
      intro hc; apply h1; show (UScalar.cast .Usize bplan.start_idx).val > (UScalar.cast .Usize bplan.end_idx).val
      rwa [u32_cast_usize_val, u32_cast_usize_val]
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : UScalar.cast .Usize bplan.end_idx > Slice.len prog
    · simp only [h2, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
    · have h2' : ¬(bplan.end_idx.val > (prog.val.map liftA64Instr).length) := by
        simp only [List.length_map]; intro hc; apply h2
        show (Slice.len prog).val < (UScalar.cast .Usize bplan.end_idx).val; rwa [slice_len_val, u32_cast_usize_val]
      simp only [h2, ↓reduceIte] at h
      by_cases h3 : alloc.vec.Vec.len bplan.param_locs ≠ alloc.vec.Vec.len block.params
      · simp only [h3, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
      · push Not at h3
        have h3' : bplan.param_locs.val.length = block.params.val.length := by have := congrArg UScalar.val h3; rwa [vec_len_val, vec_len_val] at this
        simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : alloc.vec.Vec.len block.params ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
        · simp only [h4, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
        · have h4' : block.params.val.length < noSym := by
            have := Nat.lt_of_not_ge h4; rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
          simp only [h4, ↓reduceIte] at h
          rcases ok_bind_pair_elim h with ⟨oIr, am0, hoIr, h⟩
          cases oIr with
          | none => simp only [ok.injEq] at h; exact absurd h Bool.false_ne_true
          | some irSym =>
              by_cases h5 : alloc.vec.Vec.len irSym.effects ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
              · simp only [h5, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
              · have h5' : irSym.effects.val.length < noSym := by
                  have := Nat.lt_of_not_ge h5; rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                have hEff4G : irSym.effects.val.length < 4294967296 := by rw [noSym_eq] at h5'; omega
                simp only [h5, ↓reduceIte] at h
                rcases ok_bind_pair_elim h with ⟨mbId, am1, hmb, h⟩
                rcases ok_bind_elim h with ⟨v, hv, h⟩
                rcases ok_bind_elim h with ⟨v1, hv1, h⟩
                rcases ok_bind_elim h with ⟨i8, hi8, h⟩
                rcases ok_bind_pair_elim h with ⟨_, back, hbm, h⟩
                rcases ok_bind_triple_elim h with ⟨bInit, am2, st0, hinit, h⟩
                cases bInit with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                | true =>
                    simp only [↓reduceIte] at h
                    have hVLen : (back i8).val.length = 32 := by
                      rw [(vec_index_mut_ok hbm).2.2 i8, List.length_set, vec_from_elem_ok rfl hv, List.length_replicate]; rfl
                    have hInitM := init_param_locs_mono hinit
                    have hRL0 : st0.regs.val.length ≤ 32 := by rw [hInitM.2.1, hVLen]
                    have hEff0 : st0.effects.val.length = 0 := by rw [hInitM.2.2]; rfl
                    have hTermOk : am2.nodes.val.length < 4294967296 ∧
                        (match block.term with
                        | magnetite_ir_v2.TermV2.Trap =>
                            let start := bplan.start_idx.val; let endIdx := bplan.end_idx.val
                            if endIdx ≤ start then false
                            else
                              let trapIdx := endIdx - 1
                              match symExecRange (liftSym64Arena am2) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) start trapIdx true false (liftSymMachState st0) with
                              | none => false
                              | some (n3, st2) =>
                                  if st2.effects != (liftIrBlockSym irSym).effects then false
                                  else match (prog.val.map liftA64Instr)[trapIdx]? with
                                  | some ins => n3.length < noSym && encodeA64Instr ins == encodeA64Instr (.b 0)
                                  | none => false
                        | magnetite_ir_v2.TermV2.Return _ =>
                            let start := bplan.start_idx.val; let endIdx := bplan.end_idx.val
                            let epLen := fplan.saved_regs.val.length + 4
                            if endIdx < start + epLen then false
                            else
                              let epStart := endIdx - epLen
                              match symExecRange (liftSym64Arena am2) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) start epStart true false (liftSymMachState st0) with
                              | none => false
                              | some (n3, st2) =>
                                  if st2.effects != (liftIrBlockSym irSym).effects then false
                                  else match readSymReg n3 st2 regX0 with
                                  | none => false
                                  | some (n4, rv) =>
                                      if rv != (liftIrBlockSym irSym).retSym then false
                                      else if !checkEpilogueRestores (prog.val.map liftA64Instr) (u8sToRegList fplan.saved_regs.val) fplan.frame_bytes.val epStart then false
                                      else
                                        let fpIdx := epStart + fplan.saved_regs.val.length
                                        match (prog.val.map liftA64Instr)[fpIdx]?, (prog.val.map liftA64Instr)[fpIdx + 1]?, (prog.val.map liftA64Instr)[fpIdx + 2]?, (prog.val.map liftA64Instr)[fpIdx + 3]? with
                                        | some i0, some i1, some i2, some i3 =>
                                            n4.length < noSym &&
                                            encodeA64Instr i0 == encodeA64Instr (.ldrXImm regFp regSp (UInt16.ofNat ((fplan.frame_bytes.val - 16) / 8))) &&
                                            encodeA64Instr i1 == encodeA64Instr (.ldrXImm regLr regSp (UInt16.ofNat ((fplan.frame_bytes.val - 8) / 8))) &&
                                            encodeA64Instr i2 == encodeA64Instr (.addImm true regSp regSp (UInt16.ofNat fplan.frame_bytes.val)) &&
                                            encodeA64Instr i3 == encodeA64Instr .ret
                                        | _, _, _, _ => false
                        | magnetite_ir_v2.TermV2.Jump target _ =>
                            match (liftAArch64FuncPlan fplan).blocks[target.val]? with
                            | none => false
                            | some tbp =>
                                let (bodyEnd, jumpOk) := checkEdgeJump (prog.val.map liftA64Instr) bplan.start_idx.val bplan.end_idx.val tbp.startIdx
                                if !jumpOk then false
                                else match symExecRange (liftSym64Arena am2) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) bplan.start_idx.val bodyEnd true false (liftSymMachState st0) with
                                | none => false
                                | some (n3, st2) =>
                                    st2.effects == (liftIrBlockSym irSym).effects && n3.length < noSym && checkLocsMatchSyms st2 tbp.paramLocs (liftIrBlockSym irSym).edge1Syms
                        | magnetite_ir_v2.TermV2.BrIf cond thenTarget _ elseTarget _ =>
                            let brIdx := bplan.br_idx.val; let stub2 := bplan.else_stub_idx.val
                            if brIdx < bplan.start_idx.val ∨ brIdx + 1 > stub2 ∨ stub2 > bplan.end_idx.val then false
                            else match (liftFunctionV2 f).valueTypes[cond.val]? with
                            | none => false
                            | some condTy =>
                                match symExecRange (liftSym64Arena am2) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) bplan.start_idx.val brIdx true false (liftSymMachState st0) with
                                | none => false
                                | some (n3, st2) =>
                                    if st2.effects != (liftIrBlockSym irSym).effects then false
                                    else match (prog.val.map liftA64Instr)[brIdx]? with
                                    | none => false
                                    | some brIns =>
                                        match asCbzOrCbnz brIns with
                                        | none => false
                                        | some (isCbnz, sf, rt, imm19) =>
                                            if sf != condTy.is64 then false
                                            else match readSymReg n3 st2 rt with
                                            | none => false
                                            | some (n4, cv) =>
                                                if cv != (liftIrBlockSym irSym).condSym then false
                                                else if (UInt64.ofNat brIdx + sext19 imm19).toNat != stub2 then false
                                                else
                                                  let stSecond : SymMachState := { st2 with effects := [] }
                                                  if !isCbnz then
                                                    match validateEdgeSlice n4 (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) (brIdx + 1) stub2 thenTarget.val (liftIrBlockSym irSym).edge1Syms st2 with
                                                    | none => false
                                                    | some n5 => (validateEdgeSlice n5 (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) stub2 bplan.end_idx.val elseTarget.val (liftIrBlockSym irSym).edge2Syms stSecond).isSome
                                                  else
                                                    match validateEdgeSlice n4 (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) (brIdx + 1) stub2 elseTarget.val (liftIrBlockSym irSym).edge2Syms st2 with
                                                    | none => false
                                                    | some n5 => (validateEdgeSlice n5 (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) stub2 bplan.end_idx.val thenTarget.val (liftIrBlockSym irSym).edge1Syms stSecond).isSome) = true := by
                      cases hterm : block.term with
                      | Trap =>
                          simp only [hterm] at h ⊢
                          by_cases he : UScalar.cast .Usize bplan.end_idx ≤ UScalar.cast .Usize bplan.start_idx
                          · simp only [he, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                          · have he' : ¬(bplan.end_idx.val ≤ bplan.start_idx.val) := by
                              intro hc; apply he; show (UScalar.cast .Usize bplan.end_idx).val ≤ (UScalar.cast .Usize bplan.start_idx).val; rwa [u32_cast_usize_val, u32_cast_usize_val]
                            simp only [he, he', ↓reduceIte] at h ⊢
                            rcases ok_bind_elim h with ⟨ti, hti, h⟩
                            rcases ok_bind_triple_elim h with ⟨b1, am3, st1, hsym, h⟩
                            cases b1 with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                            | true =>
                                simp only [↓reduceIte] at h
                                rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                                cases b2 with
                                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                | true =>
                                    simp only [↓reduceIte] at h
                                    by_cases hN : alloc.vec.Vec.len am3.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                    · simp only [hN, ↓reduceIte] at h
                                      rcases ok_bind_elim h with ⟨ai, hai, h⟩
                                      rcases ok_bind_elim h with ⟨e1, he1, h⟩
                                      rcases ok_bind_elim h with ⟨e2, he2, h⟩
                                      simp only [ok.injEq, decide_eq_true_eq] at h
                                      have hNv : am3.nodes.val.length < noSym := by
                                        have := hN; change (alloc.vec.Vec.len am3.nodes).val < _ at this
                                        rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                                      have hN4G : am3.nodes.val.length < 4294967296 := by rw [noSym_eq] at hNv; omega
                                      have hmeq := mach_effects_eq_spec (alloc.vec.Vec.deref st1.effects) (alloc.vec.Vec.deref irSym.effects) hb2
                                      simp only [vec_deref_eq, vec_slice_val] at hmeq
                                      have hEffEq : st1.effects.val.map liftA64MachEffect = irSym.effects.val.map liftA64MachEffect := beq_iff_eq.mp hmeq.symm
                                      have hEffLen : st1.effects.val.length < 4294967296 := by
                                        have := congrArg List.length hEffEq; simp only [List.length_map] at this; omega
                                      have hsymS := sym_exec_range_spec hFuncsLen hProgLen hN4G hEffLen hRL0 hsym
                                      have htiv : ti.val = bplan.end_idx.val - 1 := by rw [(uscalar_sub_ok hti).2, u32_cast_usize_val]; rfl
                                      simp only [↓reduceIte, u32_cast_usize_val, htiv] at hsymS
                                      have ⟨_, hg⟩ := slice_index_ok hai; rw [htiv] at hg
                                      have heEnc : encodeA64Instr (liftA64Instr ai) = encodeA64Instr (.b 0) := by
                                        have h1' := encode_a64_instr_spec ai he1
                                        have h2' := encode_a64_instr_spec (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.B 0#u32) he2
                                        rw [← h1', h, h2']; rfl
                                      refine ⟨Nat.lt_of_le_of_lt (sym_exec_range_mono hRL0 hsym).1 hN4G, ?_⟩
                                      rw [← hsymS]
                                      rw [show (prog.val.map liftA64Instr)[bplan.end_idx.val - 1]? = some (liftA64Instr ai) from by rw [List.getElem?_map, hg]; rfl]
                                      simp only [liftSymMachState, liftIrBlockSym, hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, show (liftSym64Arena am3).length < noSym from by simpa [liftSym64Arena] using hNv, decide_true, heEnc, beq_self_eq_true, Bool.and_self]
                                    · simp only [hN, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                      | Return _ =>
                          simp only [hterm] at h ⊢
                          rcases ok_bind_elim h with ⟨epLen, hepLen, h⟩
                          rcases ok_bind_elim h with ⟨i11, hi11, h⟩
                          have hepLenV : epLen.val = fplan.saved_regs.val.length + 4 := by rw [uscalar_add_ok hepLen, vec_len_val]; rfl
                          have hi11v : i11.val = bplan.start_idx.val + (fplan.saved_regs.val.length + 4) := by rw [uscalar_add_ok hi11, u32_cast_usize_val, hepLenV]
                          by_cases he : UScalar.cast .Usize bplan.end_idx < i11
                          · simp only [he, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                          · have he' : ¬(bplan.end_idx.val < bplan.start_idx.val + (fplan.saved_regs.val.length + 4)) := by
                              intro hc; apply he; show (UScalar.cast .Usize bplan.end_idx).val < i11.val; rwa [u32_cast_usize_val, hi11v]
                            simp only [he, he', ↓reduceIte] at h ⊢
                            rcases ok_bind_elim h with ⟨epS, hepS, h⟩
                            have hepSv : epS.val = bplan.end_idx.val - (fplan.saved_regs.val.length + 4) := by rw [(uscalar_sub_ok hepS).2, u32_cast_usize_val, hepLenV]
                            rcases ok_bind_triple_elim h with ⟨b1, am3, st1, hsym, h⟩
                            cases b1 with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                            | true =>
                                simp only [↓reduceIte] at h
                                rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                                cases b2 with
                                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                | true =>
                                    simp only [↓reduceIte] at h
                                    rcases ok_bind_pair_elim h with ⟨o1, am4, ho1, h⟩
                                    rcases ok_bind_elim h with ⟨b3, hb3, h⟩
                                    cases b3 with
                                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                    | true =>
                                        simp only [↓reduceIte] at h
                                        rcases ok_bind_elim h with ⟨b4, hb4, h⟩
                                        cases b4 with
                                        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                        | true =>
                                            simp only [↓reduceIte] at h
                                            rcases ok_bind_elim h with ⟨fpI, hfpI, h⟩
                                            rcases ok_bind_elim h with ⟨ai0, hai0, h⟩; rcases ok_bind_elim h with ⟨ec0, hec0, h⟩
                                            rcases ok_bind_elim h with ⟨i14, hi14, h⟩; rcases ok_bind_elim h with ⟨i15, hi15, h⟩; rcases ok_bind_elim h with ⟨ex0, hex0, h⟩
                                            by_cases hn0 : ec0 ≠ ex0
                                            · simp only [hn0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                                            · push Not at hn0; subst hn0; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                                              rcases ok_bind_elim h with ⟨f1i, hf1i, h⟩
                                              rcases ok_bind_elim h with ⟨ai1, hai1, h⟩; rcases ok_bind_elim h with ⟨ec1, hec1, h⟩
                                              rcases ok_bind_elim h with ⟨i20, hi20, h⟩; rcases ok_bind_elim h with ⟨i21, hi21, h⟩; rcases ok_bind_elim h with ⟨ex1, hex1, h⟩
                                              by_cases hn1 : ec1 ≠ ex1
                                              · simp only [hn1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                                              · push Not at hn1; subst hn1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                                                rcases ok_bind_elim h with ⟨f2i, hf2i, h⟩
                                                rcases ok_bind_elim h with ⟨ai2, hai2, h⟩; rcases ok_bind_elim h with ⟨ec2, hec2, h⟩
                                                rcases ok_bind_elim h with ⟨ex2, hex2, h⟩
                                                by_cases hn2 : ec2 ≠ ex2
                                                · simp only [hn2, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                                                · push Not at hn2; subst hn2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                                                  by_cases hN : alloc.vec.Vec.len am4.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                                  · simp only [hN, ↓reduceIte] at h
                                                    rcases ok_bind_elim h with ⟨f3i, hf3i, h⟩
                                                    rcases ok_bind_elim h with ⟨ai3, hai3, h⟩; rcases ok_bind_elim h with ⟨ec3, hec3, h⟩
                                                    rcases ok_bind_elim h with ⟨ex3, hex3, h⟩
                                                    simp only [ok.injEq, decide_eq_true_eq] at h
                                                    have hNv : am4.nodes.val.length < noSym := by
                                                      have := hN; change (alloc.vec.Vec.len am4.nodes).val < _ at this
                                                      rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                                                    have hN4G : am4.nodes.val.length < 4294967296 := by rw [noSym_eq] at hNv; omega
                                                    have hmR := read_sym_reg_mono ho1
                                                    have hmS := sym_exec_range_mono hRL0 hsym
                                                    have hmeq := mach_effects_eq_spec (alloc.vec.Vec.deref st1.effects) (alloc.vec.Vec.deref irSym.effects) hb2
                                                    simp only [vec_deref_eq, vec_slice_val] at hmeq
                                                    have hEffEq : st1.effects.val.map liftA64MachEffect = irSym.effects.val.map liftA64MachEffect := beq_iff_eq.mp hmeq.symm
                                                    have hEffLen : st1.effects.val.length < 4294967296 := by
                                                      have := congrArg List.length hEffEq; simp only [List.length_map] at this; omega
                                                    have hsymS := sym_exec_range_spec hFuncsLen hProgLen (Nat.lt_of_le_of_lt hmR hN4G) hEffLen hRL0 hsym
                                                    simp only [↓reduceIte, u32_cast_usize_val, hepSv] at hsymS
                                                    have hro := read_sym_reg_spec hN4G ho1
                                                    rw [reg_x0_val] at hro
                                                    have hopt := opt_u32_eq_spec o1 irSym.ret_sym hb3
                                                    have ho1Eq : o1 = some irSym.ret_sym := by
                                                      cases o1 with
                                                      | none => simp at hopt
                                                      | some v =>
                                                          simp only [Option.map_some] at hopt
                                                          exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj (by
                                                            have := beq_iff_eq.mp hopt.symm; exact this)))
                                                    rw [ho1Eq] at hro; simp only [Option.map_some] at hro
                                                    have hb4' := check_epilogue_restores_spec prog (alloc.vec.Vec.deref fplan.saved_regs) fplan.frame_bytes epS hProgLen hb4
                                                    simp only [vec_deref_eq, vec_slice_val, hepSv] at hb4'
                                                    have hfpIv : fpI.val = bplan.end_idx.val - (fplan.saved_regs.val.length + 4) + fplan.saved_regs.val.length := by rw [uscalar_add_ok hfpI, hepSv, vec_len_val]
                                                    have ⟨_, hg0⟩ := slice_index_ok hai0; rw [hfpIv] at hg0
                                                    have ⟨_, hg1⟩ := slice_index_ok hai1; rw [uscalar_add_ok hf1i, show (1#usize).val = 1 from rfl, hfpIv] at hg1
                                                    have ⟨_, hg2⟩ := slice_index_ok hai2; rw [uscalar_add_ok hf2i, show (2#usize).val = 2 from rfl, hfpIv] at hg2
                                                    have ⟨_, hg3⟩ := slice_index_ok hai3; rw [uscalar_add_ok hf3i, show (3#usize).val = 3 from rfl, hfpIv] at hg3
                                                    have he0 : encodeA64Instr (liftA64Instr ai0) = encodeA64Instr (.ldrXImm regFp regSp (UInt16.ofNat ((fplan.frame_bytes.val - 16) / 8))) := by
                                                      have h15v : i15.val = (fplan.frame_bytes.val - 16) / 8 := by
                                                        have hd := UScalar.div_spec (x := i14) (y := 8#u32) (by decide)
                                                        rw [hi15] at hd; rcases hd with ⟨z, hz, hzv⟩; have hz' := ok_inj hz; subst hz'; rw [hzv, (uscalar_sub_ok hi14).2]; rfl
                                                      rw [← encode_a64_instr_spec ai0 hec0, encode_a64_instr_spec _ hex0]
                                                      simp only [liftA64Instr, reg_fp_val, reg_sp_val]; congr 2
                                                      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                                                      show (UScalar.cast .U16 i15).bv.toNat = _
                                                      rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]; exact congrArg (· % 2 ^ 16) h15v
                                                    have he1 : encodeA64Instr (liftA64Instr ai1) = encodeA64Instr (.ldrXImm regLr regSp (UInt16.ofNat ((fplan.frame_bytes.val - 8) / 8))) := by
                                                      have h21v : i21.val = (fplan.frame_bytes.val - 8) / 8 := by
                                                        have hd := UScalar.div_spec (x := i20) (y := 8#u32) (by decide)
                                                        rw [hi21] at hd; rcases hd with ⟨z, hz, hzv⟩; have hz' := ok_inj hz; subst hz'; rw [hzv, (uscalar_sub_ok hi20).2]; rfl
                                                      rw [← encode_a64_instr_spec ai1 hec1, encode_a64_instr_spec _ hex1]
                                                      simp only [liftA64Instr, reg_lr_val, reg_sp_val]; congr 2
                                                      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                                                      show (UScalar.cast .U16 i21).bv.toNat = _
                                                      rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]; exact congrArg (· % 2 ^ 16) h21v
                                                    have he2 : encodeA64Instr (liftA64Instr ai2) = encodeA64Instr (.addImm true regSp regSp (UInt16.ofNat fplan.frame_bytes.val)) := by
                                                      rw [← encode_a64_instr_spec ai2 hec2, encode_a64_instr_spec _ hex2]
                                                      simp only [liftA64Instr, reg_sp_val]; congr 1
                                                    have he3 : encodeA64Instr (liftA64Instr ai3) = encodeA64Instr .ret := by
                                                      have h1' := encode_a64_instr_spec ai3 hec3
                                                      have h2' := encode_a64_instr_spec magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Ret hex3
                                                      rw [← h1', h, h2']; rfl
                                                    refine ⟨Nat.lt_of_le_of_lt (Nat.le_trans hmS.1 hmR) hN4G, ?_⟩
                                                    rw [← hsymS]
                                                    simp only [liftSymMachState, liftIrBlockSym, hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                                    rw [show readSymReg (liftSym64Arena am3) { regs := u32sToNatList st1.regs.val, spills := u32sToNatList st1.spills.val, effects := irSym.effects.val.map liftA64MachEffect, flags := st1.flags.map liftCmpState } regX0 = some (liftSym64Arena am4, irSym.ret_sym.val) from hro.symm, hb4'.symm]
                                                    simp only [bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
                                                    rw [show (prog.val.map liftA64Instr)[bplan.end_idx.val - (fplan.saved_regs.val.length + 4) + fplan.saved_regs.val.length]? = some (liftA64Instr ai0) from by rw [List.getElem?_map, hg0]; rfl,
                                                        show (prog.val.map liftA64Instr)[bplan.end_idx.val - (fplan.saved_regs.val.length + 4) + fplan.saved_regs.val.length + 1]? = some (liftA64Instr ai1) from by rw [List.getElem?_map, hg1]; rfl,
                                                        show (prog.val.map liftA64Instr)[bplan.end_idx.val - (fplan.saved_regs.val.length + 4) + fplan.saved_regs.val.length + 2]? = some (liftA64Instr ai2) from by rw [List.getElem?_map, hg2]; rfl,
                                                        show (prog.val.map liftA64Instr)[bplan.end_idx.val - (fplan.saved_regs.val.length + 4) + fplan.saved_regs.val.length + 3]? = some (liftA64Instr ai3) from by rw [List.getElem?_map, hg3]; rfl]
                                                    simp only [show (liftSym64Arena am4).length < noSym from by simpa [liftSym64Arena] using hNv,
                                                      decide_true, he0, he1, he2, he3, beq_self_eq_true, Bool.and_self]
                                                  · simp only [hN, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                      | Jump target _ =>
                          simp only [hterm] at h ⊢
                          by_cases hge : UScalar.cast .Usize target ≥ alloc.vec.Vec.len fplan.blocks
                          · simp only [hge, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                          · simp only [hge, ↓reduceIte] at h
                            rcases ok_bind_elim h with ⟨abp, habp, h⟩
                            have ⟨_, hgt⟩ := vec_index_ok habp; rw [u32_cast_usize_val] at hgt
                            rw [show (liftAArch64FuncPlan fplan).blocks[target.val]? = some (liftAArch64BlockPlan abp) from by simp only [liftAArch64FuncPlan, List.getElem?_map, hgt]; rfl]
                            dsimp only
                            rcases ok_bind_pair_elim h with ⟨bodyEnd, jumpOk, hjmp, h⟩
                            have hj' := check_edge_jump_spec prog (UScalar.cast .Usize bplan.start_idx) (UScalar.cast .Usize bplan.end_idx) (UScalar.cast .Usize abp.start_idx) hjmp
                            simp only [u32_cast_usize_val] at hj'
                            rw [show (liftAArch64BlockPlan abp).startIdx = abp.start_idx.val from rfl, ← hj']
                            cases jumpOk with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                            | true =>
                                simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
                                rcases ok_bind_triple_elim h with ⟨b1, am3, st1, hsym, h⟩
                                cases b1 with
                                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                | true =>
                                    simp only [↓reduceIte] at h
                                    rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                                    cases b2 with
                                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                    | true =>
                                        simp only [↓reduceIte] at h
                                        by_cases hN : alloc.vec.Vec.len am3.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                        · simp only [hN, ↓reduceIte] at h
                                          have hcm := check_locs_match_syms_spec st1 (alloc.vec.Vec.deref abp.param_locs) (alloc.vec.Vec.deref irSym.edge1_syms) h
                                          simp only [vec_deref_eq, vec_slice_val] at hcm
                                          have hNv : am3.nodes.val.length < noSym := by
                                            have := hN; change (alloc.vec.Vec.len am3.nodes).val < _ at this
                                            rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
                                          have hN4G : am3.nodes.val.length < 4294967296 := by rw [noSym_eq] at hNv; omega
                                          have hmeq := mach_effects_eq_spec (alloc.vec.Vec.deref st1.effects) (alloc.vec.Vec.deref irSym.effects) hb2
                                          simp only [vec_deref_eq, vec_slice_val] at hmeq
                                          have hEffEq : st1.effects.val.map liftA64MachEffect = irSym.effects.val.map liftA64MachEffect := beq_iff_eq.mp hmeq.symm
                                          have hEffLen : st1.effects.val.length < 4294967296 := by
                                            have := congrArg List.length hEffEq; simp only [List.length_map] at this; omega
                                          have hsymS := sym_exec_range_spec hFuncsLen hProgLen hN4G hEffLen hRL0 hsym
                                          simp only [↓reduceIte, u32_cast_usize_val] at hsymS
                                          refine ⟨Nat.lt_of_le_of_lt (sym_exec_range_mono hRL0 hsym).1 hN4G, ?_⟩
                                          rw [← hsymS]
                                          simp only [liftSymMachState, liftIrBlockSym, hEffEq, beq_self_eq_true,
                                            show (liftSym64Arena am3).length < noSym from by simpa [liftSym64Arena] using hNv,
                                            decide_true, Bool.true_and]
                                          have hcmEff : ∀ (e1 e2 : List A64MachEffect) (s : SymMachState) (locs : List AArch64ValLoc) (syms : List Nat),
                                              checkLocsMatchSyms { s with effects := e1 } locs syms = checkLocsMatchSyms { s with effects := e2 } locs syms := by
                                            intro e1 e2 s locs syms; induction locs generalizing syms with
                                            | nil => cases syms <;> rfl
                                            | cons l ls ih =>
                                                cases syms with
                                                | nil => rfl
                                                | cons y ys => cases l <;> simp only [checkLocsMatchSyms, checkLocMatchesSym, ih]
                                          have hcmE := hcmEff (irSym.effects.val.map liftA64MachEffect) (st1.effects.val.map liftA64MachEffect) (liftSymMachState st1) (liftAArch64BlockPlan abp).paramLocs (u32sToNatList irSym.edge1_syms.val)
                                          exact hcmE.trans hcm.symm
                                        · simp only [hN, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                      | BrIf cond thenTarget _ elseTarget _ =>
                          simp only [hterm] at h ⊢
                          by_cases hc1 : UScalar.cast .Usize bplan.br_idx < UScalar.cast .Usize bplan.start_idx
                          · simp only [hc1, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                          · have hc1' : ¬(bplan.br_idx.val < bplan.start_idx.val) := by
                              intro hc; apply hc1; show (UScalar.cast .Usize bplan.br_idx).val < (UScalar.cast .Usize bplan.start_idx).val; rwa [u32_cast_usize_val, u32_cast_usize_val]
                            simp only [hc1, ↓reduceIte] at h
                            rcases ok_bind_elim h with ⟨i10, hi10, h⟩
                            have hi10v : i10.val = bplan.br_idx.val + 1 := by rw [uscalar_add_ok hi10, u32_cast_usize_val]; rfl
                            by_cases hc2 : i10 > UScalar.cast .Usize bplan.else_stub_idx
                            · simp only [hc2, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                            · have hc2' : ¬(bplan.br_idx.val + 1 > bplan.else_stub_idx.val) := by
                                intro hc; apply hc2; show (UScalar.cast .Usize bplan.else_stub_idx).val < i10.val; rwa [u32_cast_usize_val, hi10v]
                              simp only [hc2, ↓reduceIte] at h
                              by_cases hc3 : UScalar.cast .Usize bplan.else_stub_idx > UScalar.cast .Usize bplan.end_idx
                              · simp only [hc3, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                              · have hc3' : ¬(bplan.else_stub_idx.val > bplan.end_idx.val) := by
                                  intro hc; apply hc3; show (UScalar.cast .Usize bplan.end_idx).val < (UScalar.cast .Usize bplan.else_stub_idx).val; rwa [u32_cast_usize_val, u32_cast_usize_val]
                                simp only [hc3, ↓reduceIte] at h
                                rw [ite_eq_right (by simp [hc1', hc2', hc3'])]
                                by_cases hc4 : UScalar.cast .Usize cond ≥ alloc.vec.Vec.len f.value_types
                                · simp only [hc4, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                                · simp only [hc4, ↓reduceIte] at h
                                  rcases ok_bind_elim h with ⟨it, hit, h⟩
                                  rcases ok_bind_elim h with ⟨esf, hesf, h⟩
                                  have ⟨_, hgty⟩ := vec_index_ok hit; rw [u32_cast_usize_val] at hgty
                                  have hesf' : esf = (liftIntTy it).is64 := by
                                    cases it <;> (simp [magnetite_ir_v2.IntTy.is_64, liftIntTy, IntTy.is64] at hesf ⊢; exact hesf)
                                  rw [show (liftFunctionV2 f).valueTypes[cond.val]? = some (liftIntTy it) from by simp only [liftFunctionV2, List.getElem?_map, hgty]; rfl]
                                  dsimp only
                                  rcases ok_bind_triple_elim h with ⟨b1, am3, st1, hsym, h⟩
                                  cases b1 with
                                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                  | true =>
                                      simp only [↓reduceIte] at h
                                      rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                                      cases b2 with
                                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                      | true =>
                                          simp only [↓reduceIte] at h
                                          rcases ok_bind_elim h with ⟨brIns, hbrI, h⟩
                                          rcases ok_bind_elim h with ⟨o1, ho1, h⟩
                                          have ⟨_, hgbI⟩ := slice_index_ok hbrI; rw [u32_cast_usize_val] at hgbI
                                          have ho1' := as_cbz_or_cbnz_spec brIns ho1
                                          cases o1 with
                                          | none => simp only [ok.injEq] at h; exact absurd h Bool.false_ne_true
                                          | some info =>
                                              rcases info with ⟨isCbnz, sf, rt, imm19⟩
                                              rcases ok_bind_elim h with ⟨b3, hb3, h⟩
                                              cases b3 with
                                              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                              | true =>
                                                  simp only [↓reduceIte] at h
                                                  have hsfEq : sf = (liftIntTy it).is64 := by
                                                    have hb3' := bool_eq_spec _ _ hb3
                                                    rw [hesf'] at hb3'; exact beq_iff_eq.mp hb3'.symm
                                                  rcases ok_bind_pair_elim h with ⟨o2, am4, ho2, h⟩
                                                  rcases ok_bind_elim h with ⟨b4, hb4, h⟩
                                                  cases b4 with
                                                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                                  | true =>
                                                      simp only [↓reduceIte] at h
                                                      rcases ok_bind_elim h with ⟨s19, hs19, h⟩
                                                      by_cases hdst : core.num.U64.wrapping_add (UScalar.cast .U64 (UScalar.cast .Usize bplan.br_idx)) s19 ≠ UScalar.cast .U64 (UScalar.cast .Usize bplan.else_stub_idx)
                                                      · simp only [hdst, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
                                                      · have hdst' : core.num.U64.wrapping_add (UScalar.cast .U64 (UScalar.cast .Usize bplan.br_idx)) s19 = UScalar.cast .U64 (UScalar.cast .Usize bplan.else_stub_idx) := Decidable.of_not_not hdst
                                                        rw [ite_eq_right (by simp [hdst'])] at h
                                                        rcases ok_bind_elim h with ⟨stSec, hstSec, h⟩
                                                        have hstSecS := clone_sym_mach_state_no_effects_spec hstSec
                                                        have hEdgeBoth : ∃ (am5 : RSym64Arena) (n5 : List Sym64),
                                                            am4.nodes.val.length ≤ am5.nodes.val.length ∧ am5.nodes.val.length < 4294967295 ∧
                                                            (if !isCbnz then
                                                              match validateEdgeSlice (liftSym64Arena am4) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) (bplan.br_idx.val + 1) bplan.else_stub_idx.val thenTarget.val (liftIrBlockSym irSym).edge1Syms (liftSymMachState st1) with
                                                              | none => false
                                                              | some n5' => (validateEdgeSlice n5' (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) bplan.else_stub_idx.val bplan.end_idx.val elseTarget.val (liftIrBlockSym irSym).edge2Syms { liftSymMachState st1 with effects := [] }).isSome
                                                            else
                                                              match validateEdgeSlice (liftSym64Arena am4) (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) (bplan.br_idx.val + 1) bplan.else_stub_idx.val elseTarget.val (liftIrBlockSym irSym).edge2Syms (liftSymMachState st1) with
                                                              | none => false
                                                              | some n5' => (validateEdgeSlice n5' (liftModuleV2 m) (liftAArch64Plan plan) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) bplan.else_stub_idx.val bplan.end_idx.val thenTarget.val (liftIrBlockSym irSym).edge1Syms { liftSymMachState st1 with effects := [] }).isSome) = true := by
                                                          have hmeq := mach_effects_eq_spec (alloc.vec.Vec.deref st1.effects) (alloc.vec.Vec.deref irSym.effects) hb2
                                                          simp only [vec_deref_eq, vec_slice_val] at hmeq
                                                          have hEffEq : st1.effects.val.map liftA64MachEffect = irSym.effects.val.map liftA64MachEffect := beq_iff_eq.mp hmeq.symm
                                                          have hEffLen : st1.effects.val.length < 4294967296 := by
                                                            have := congrArg List.length hEffEq; simp only [List.length_map] at this; omega
                                                          have hRL1 : st1.regs.val.length ≤ 32 := by rw [(sym_exec_range_mono hRL0 hsym).2]; exact hRL0
                                                          have hRL2 : stSec.regs.val.length ≤ 32 := by rw [hstSecS.1]; exact hRL1
                                                          have hEffSec : stSec.effects.val.length < 4294967296 := by rw [hstSecS.2.2.1]; simp
                                                          have hstSecLift : liftSymMachState stSec = { liftSymMachState st1 with effects := [] } := by
                                                            simp [liftSymMachState, hstSecS.1, hstSecS.2.1, hstSecS.2.2.1, hstSecS.2.2.2]
                                                          have hEdgeMono : ∀ {s0 s1 : Std.Usize} {tgt : Std.U32} {exp : Slice Std.U32} {stm : RA64SymMach} {amX : RSym64Arena},
                                                              stm.regs.val.length ≤ 32 →
                                                              magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_edge_slice am4 m plan fplan prog s0 s1 tgt exp stm = ok (true, amX) →
                                                              am4.nodes.val.length ≤ amX.nodes.val.length := by
                                                            intro s0 s1 tgt exp stm amX hRLx he
                                                            unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_edge_slice at he
                                                            simp only [lift, bind_ok] at he
                                                            by_cases h1 : UScalar.cast .Usize tgt ≥ alloc.vec.Vec.len fplan.blocks
                                                            · rw [ite_eq_left h1] at he; exact absurd (Prod.mk.inj (ok_inj he)).1 Bool.false_ne_true
                                                            · rw [ite_eq_right h1] at he
                                                              by_cases h2 : s0 > s1
                                                              · rw [ite_eq_left h2] at he; exact absurd (Prod.mk.inj (ok_inj he)).1 Bool.false_ne_true
                                                              · rw [ite_eq_right h2] at he
                                                                by_cases h3 : s1 > Slice.len prog
                                                                · rw [ite_eq_left h3] at he; exact absurd (Prod.mk.inj (ok_inj he)).1 Bool.false_ne_true
                                                                · rw [ite_eq_right h3] at he
                                                                  rcases ok_bind_elim he with ⟨_, _, he⟩
                                                                  rcases ok_bind_pair_elim he with ⟨_, jok, _, he⟩
                                                                  cases jok with
                                                                  | false => exact absurd (Prod.mk.inj (ok_inj he)).1 Bool.false_ne_true
                                                                  | true =>
                                                                      simp only [↓reduceIte] at he
                                                                      rcases ok_bind_triple_elim he with ⟨b', am', _, hs', he⟩
                                                                      cases b' with
                                                                      | false => exact absurd (Prod.mk.inj (ok_inj he)).1 Bool.false_ne_true
                                                                      | true =>
                                                                          simp only [↓reduceIte] at he
                                                                          by_cases h4 : alloc.vec.Vec.len am'.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
                                                                          · rw [ite_eq_left h4] at he
                                                                            rcases ok_bind_elim he with ⟨_, _, he⟩
                                                                            rw [← (Prod.mk.inj (ok_inj he)).2]
                                                                            exact (sym_exec_range_mono hRLx hs').1
                                                                          · rw [ite_eq_right h4] at he
                                                                            exact absurd (Prod.mk.inj (ok_inj he)).1 Bool.false_ne_true
                                                          cases isCbnz with
                                                          | true =>
                                                              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
                                                              rcases ok_bind_pair_elim h with ⟨b5, am5, hb5, h⟩
                                                              cases b5 with
                                                              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                                              | true =>
                                                                  simp only [↓reduceIte] at h
                                                                  rcases ok_bind_pair_elim h with ⟨b6, am6, hb6, h⟩
                                                                  simp only [ok.injEq] at h; subst h
                                                                  rcases validate_edge_slice_spec hFuncsLen hProgLen hRL1 hEffLen hb5 rfl with ⟨n5, hn5, hn5eq, hN5⟩
                                                                  rcases validate_edge_slice_spec hFuncsLen hProgLen hRL2 hEffSec hb6 rfl with ⟨n6, hn6, _, _⟩
                                                                  have hm45 := hEdgeMono hRL1 hb5
                                                                  refine ⟨am5, n5, hm45, hN5, ?_⟩
                                                                  simp only [hi10v, u32_cast_usize_val, liftIrBlockSym] at hn5 hn6 ⊢
                                                                  simp only [vec_deref_eq, vec_slice_val, u32sToNatList] at hn5 hn6 ⊢
                                                                  rw [show validateEdgeSlice _ _ _ _ _ _ _ _ (List.map (fun x => x.val) irSym.edge2_syms.val) _ = some n5 from hn5]
                                                                  dsimp only; rw [← hn5eq, hstSecLift] at hn6
                                                                  simp only [liftSymMachState, u32sToNatList] at hn6 ⊢
                                                                  rw [hn6]; rfl
                                                          | false =>
                                                              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
                                                              rcases ok_bind_pair_elim h with ⟨b5, am5, hb5, h⟩
                                                              cases b5 with
                                                              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                                              | true =>
                                                                  simp only [↓reduceIte] at h
                                                                  rcases ok_bind_pair_elim h with ⟨b6, am6, hb6, h⟩
                                                                  simp only [ok.injEq] at h; subst h
                                                                  rcases validate_edge_slice_spec hFuncsLen hProgLen hRL1 hEffLen hb5 rfl with ⟨n5, hn5, hn5eq, hN5⟩
                                                                  rcases validate_edge_slice_spec hFuncsLen hProgLen hRL2 hEffSec hb6 rfl with ⟨n6, hn6, _, _⟩
                                                                  have hm45 := hEdgeMono hRL1 hb5
                                                                  refine ⟨am5, n5, hm45, hN5, ?_⟩
                                                                  simp only [hi10v, u32_cast_usize_val, liftIrBlockSym] at hn5 hn6 ⊢
                                                                  simp only [vec_deref_eq, vec_slice_val, u32sToNatList] at hn5 hn6 ⊢
                                                                  rw [show validateEdgeSlice _ _ _ _ _ _ _ _ (List.map (fun x => x.val) irSym.edge1_syms.val) _ = some n5 from hn5]
                                                                  dsimp only; rw [← hn5eq, hstSecLift] at hn6
                                                                  simp only [liftSymMachState, u32sToNatList] at hn6 ⊢
                                                                  rw [hn6]; rfl
                                                        rcases hEdgeBoth with ⟨am5, n5, hm45, hN5, hEdges⟩
                                                        have hN4G : am4.nodes.val.length < 4294967296 := by omega
                                                        have hmR := read_sym_reg_mono ho2
                                                        have hmS := sym_exec_range_mono hRL0 hsym
                                                        have hmeq := mach_effects_eq_spec (alloc.vec.Vec.deref st1.effects) (alloc.vec.Vec.deref irSym.effects) hb2
                                                        simp only [vec_deref_eq, vec_slice_val] at hmeq
                                                        have hEffEq : st1.effects.val.map liftA64MachEffect = irSym.effects.val.map liftA64MachEffect := beq_iff_eq.mp hmeq.symm
                                                        have hEffLen : st1.effects.val.length < 4294967296 := by
                                                          have := congrArg List.length hEffEq; simp only [List.length_map] at this; omega
                                                        have hsymS := sym_exec_range_spec hFuncsLen hProgLen (Nat.lt_of_le_of_lt hmR hN4G) hEffLen hRL0 hsym
                                                        simp only [↓reduceIte, u32_cast_usize_val] at hsymS
                                                        have hro := read_sym_reg_spec hN4G ho2
                                                        have hopt := opt_u32_eq_spec o2 irSym.cond_sym hb4
                                                        have ho2Eq : o2 = some irSym.cond_sym := by
                                                          cases o2 with
                                                          | none => simp at hopt
                                                          | some v =>
                                                              simp only [Option.map_some] at hopt
                                                              exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj (beq_iff_eq.mp hopt.symm)))
                                                        rw [ho2Eq] at hro; simp only [Option.map_some] at hro
                                                        have hdstEq : (UInt64.ofNat bplan.br_idx.val + sext19 (u32ToUInt32 imm19)).toNat = bplan.else_stub_idx.val := by
                                                          have he := congrArg (fun x => (u64ToUInt64 x).toNat) hdst'
                                                          rw [u64ToUInt64_wrapping_add, u64ToUInt64_cast_usize, u32_cast_usize_val, sext19_spec imm19 hs19, u64ToUInt64_cast_usize, u32_cast_usize_val] at he
                                                          have hstb : bplan.else_stub_idx.val < 2 ^ 64 := Nat.lt_trans bplan.else_stub_idx.hBounds (by decide)
                                                          rwa [u64_ofNat_toNat_eq hstb] at he
                                                        refine ⟨Nat.lt_of_le_of_lt (Nat.le_trans hmS.1 hmR) hN4G, ?_⟩
                                                        rw [← hsymS]
                                                        simp only [liftSymMachState, liftIrBlockSym, hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                                        rw [show (prog.val.map liftA64Instr)[bplan.br_idx.val]? = some (liftA64Instr brIns) from by rw [List.getElem?_map, hgbI]; rfl]
                                                        dsimp only
                                                        rw [show asCbzOrCbnz (liftA64Instr brIns) = some (isCbnz, (liftIntTy it).is64, rt.val, u32ToUInt32 imm19) from by rw [← ho1']; simp [hsfEq]]
                                                        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                                        rw [← hEffEq]
                                                        rw [show ({ regs := u32sToNatList st1.regs.val, spills := u32sToNatList st1.spills.val, effects := st1.effects.val.map liftA64MachEffect, flags := st1.flags.map liftCmpState } : SymMachState) = liftSymMachState st1 from rfl, ← hro]
                                                        simp only [bne_self_eq_false, Bool.false_eq_true, hdstEq, ↓reduceIte]
                                                        exact hEdges
                    -- Assemble the full validateSingleAArch64Block equality
                    have hN4G := hTermOk.1
                    have hInit4G : am2.nodes.val.length < 4294967296 := hN4G
                    have hMb4G : am1.nodes.val.length < 4294967296 := Nat.lt_of_le_of_lt hInitM.1 hInit4G
                    have hIr4G : am0.nodes.val.length < 4294967296 := Nat.lt_of_le_of_lt (intern64_mono hmb) hMb4G
                    have hIrS := lower_ir_block_sym_a64_spec hIr4G (by rw [noSym_eq] at h4'; omega) (by rw [noSym_eq] at h5'; omega) hoIr
                    simp only [liftSym64Arena, show (alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.aarch64_val.Sym64).val = [] from rfl, List.map_nil] at hIrS
                    have hmbS := intern64_spec hMb4G hmb
                    simp only [liftSym64] at hmbS
                    have hinitS := init_param_locs_spec (by rw [noSym_eq] at h4'; simpa [liftBlockV2, vec_deref_eq, vec_slice_val] using (Nat.lt_trans h4' (by decide))) hInit4G hinit
                    simp only [↓reduceIte] at hinitS
                    have hfeV := vec_from_elem_ok rfl hv
                    have hfeV1 := vec_from_elem_ok rfl hv1
                    have hch := choose_u32_spec _ _ _ hi8
                    have hst0Eq : liftSymMachState { regs := back i8, spills := v1, effects := alloc.vec.Vec.new RA64MachEff, flags := none } =
                        { regs := (List.replicate 32 noSym).set regX28 (if (liftModuleV2 m).memSize > 0 then mbId.val else noSym),
                          spills := List.replicate fplan.spill_slots.val noSym,
                          effects := [], flags := none } := by
                      simp only [liftSymMachState, u32sToNatList, (vec_index_mut_ok hbm).2.2 i8, hfeV, hfeV1,
                        List.map_set, List.map_replicate, u8_cast_usize_val, reg_x28_val, u32_cast_usize_val, no_sym_val, noSym_eq,
                        show (32#usize).val = 32 from rfl,
                        show (alloc.vec.Vec.new RA64MachEff).val = [] from rfl, List.map_nil, Option.map_none]
                      by_cases hm : m.mem_size > 0#u32
                      · have hm' : (liftModuleV2 m).memSize > 0 := hm
                        have hch' : i8 = mbId := by rw [hch]; exact ite_eq_left (by simp [hm])
                        rw [hch', ite_eq_left hm']
                      · have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                        have hch' : i8 = magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM := by rw [hch]; exact ite_eq_right (by simp [hm])
                        rw [hch', ite_eq_right hm', no_sym_val]
                    have hIrEq' : lowerIrBlockSymA64 [] (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 block) =
                        some (liftSym64Arena am0, liftIrBlockSym irSym) := hIrS
                    simp only [liftAArch64BlockPlan, liftAArch64FuncPlan, liftBlockV2, u32sToNatList, List.length_map, h1', h3',
                      bne_self_eq_false, Nat.not_le_of_lt h4', decide_false, Bool.false_or]
                    rw [show (decide (bplan.end_idx.val > prog.val.length) || false || false) = false from by
                      have h2'' : ¬(bplan.end_idx.val > prog.val.length) := by simpa [List.length_map] using h2'
                      simp [h2'']]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    simp only [liftBlockV2, u32sToNatList] at hIrEq'
                    rw [hIrEq']
                    have h5'' : ¬((liftIrBlockSym irSym).effects.length ≥ noSym) := by simp [liftIrBlockSym]; omega
                    simp only [h5'', ↓reduceIte]
                    rw [← hmbS]; dsimp only
                    have hmemEq' : decide (m.mem_size > 0#u32) = decide ((liftModuleV2 m).memSize > 0) := by
                      simp [liftModuleV2]
                    simp only [liftAArch64FuncPlan, vec_deref_eq, vec_slice_val, u32sToNatList, hmemEq'] at hinitS
                    rw [← hst0Eq, ← hinitS]; dsimp only
                    have hTerm2 := hTermOk.2
                    cases ht : block.term <;>
                      simp only [ht, liftTermV2, liftAArch64FuncPlan, u32sToNatList,                         show (u8sToRegList fplan.saved_regs.val).length = fplan.saved_regs.val.length from by simp [u8sToRegList]] at hTerm2 ⊢
                    · exact hTerm2
                    · by_cases ha1 : bplan.br_idx.val < bplan.start_idx.val
                      · simp only [ha1, true_or, ↓reduceIte] at hTerm2; exact absurd hTerm2 Bool.false_ne_true
                      · by_cases ha2 : bplan.br_idx.val + 1 > bplan.else_stub_idx.val
                        · simp only [ha1, ha2, true_or, or_true, ↓reduceIte] at hTerm2; exact absurd hTerm2 Bool.false_ne_true
                        · by_cases ha3 : bplan.else_stub_idx.val > bplan.end_idx.val
                          · simp only [ha1, ha2, ha3, or_true, ↓reduceIte] at hTerm2; exact absurd hTerm2 Bool.false_ne_true
                          · simp only [ha1, ha2, ha3, or_self, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hTerm2 ⊢
                            convert hTerm2 using 2
                            rfl
                    · exact hTerm2
                    · exact hTerm2

private theorem validate_func_blocks_a64_at_spec (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (f : magnetite_ir_v2.FunctionV2)
    (fplan : RA64FuncPlan) (prog : Slice RA64Instr)
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296) :
    ∀ (n : Nat) (bi : Std.Usize) (res : Bool),
      f.blocks.val.length - bi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_blocks_a64_at m plan f fplan prog bi = ok res →
      res = true →
      validateFuncBlocksA64Aux (liftModuleV2 m) (liftAArch64Plan plan) (liftFunctionV2 f)
        (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) n bi.val = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
      intro bi res hn h hRes; subst hRes
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_func_blocks_a64_at at h
      have hlt : ¬(bi ≥ alloc.vec.Vec.len f.blocks) := by show ¬((alloc.vec.Vec.len f.blocks).val ≤ bi.val); rw [vec_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b, hb, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨bi1, hbi1, h⟩
          have h1 := validate_single_aarch64_block_spec m plan f fplan prog bi hFuncsLen hProgLen hb rfl
          have h2 := ih bi1 true (by have := uscalar_add_ok hbi1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) h rfl
          rw [uscalar_add_ok hbi1, show (1#usize).val = 1 from rfl] at h2
          simp only [validateFuncBlocksA64Aux, h1, h2, Bool.and_self]

private theorem validate_plan_funcs_a64_at_spec (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (prog : Slice RA64Instr)
    (hFuncsLen : plan.funcs.val.length < 4294967296)
    (hProgLen : prog.val.length < 4294967296) :
    ∀ (n : Nat) (fi : Std.Usize) (res : Bool),
      m.functions.val.length - fi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_plan_funcs_a64_at m plan prog fi = ok res →
      res = true →
      validatePlanFuncsA64Aux (liftModuleV2 m) (liftAArch64Plan plan) (prog.val.map liftA64Instr) n fi.val = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
      intro fi res hn h hRes; subst hRes
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_plan_funcs_a64_at at h
      have hlt1 : ¬(fi ≥ alloc.vec.Vec.len m.functions) := by show ¬((alloc.vec.Vec.len m.functions).val ≤ fi.val); rw [vec_len_val]; omega
      simp only [hlt1, ↓reduceIte] at h
      by_cases hge2 : fi ≥ alloc.vec.Vec.len plan.funcs
      · simp only [hge2, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
      · simp only [hge2, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨f, hf, h⟩
        rcases ok_bind_elim h with ⟨fplan, hfp, h⟩
        rcases ok_bind_elim h with ⟨b, hb, h⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        | true =>
            simp only [↓reduceIte] at h
            rcases ok_bind_elim h with ⟨b1, hb1, h⟩
            cases b1 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
            | true =>
                simp only [↓reduceIte] at h
                rcases ok_bind_elim h with ⟨fi1, hfi1, h⟩
                have ⟨_, hgf⟩ := vec_index_ok hf
                have ⟨_, hgp⟩ := vec_index_ok hfp
                have hPro := validate_func_prologue_spec m plan f fplan prog hFuncsLen hProgLen hb rfl
                have hBlk := validate_func_blocks_a64_at_spec m plan f fplan prog hFuncsLen hProgLen f.blocks.val.length 0#usize true
                  (by change f.blocks.val.length - 0 = _; omega) hb1 rfl
                have hRec := ih fi1 true (by have := uscalar_add_ok hfi1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) h rfl
                rw [uscalar_add_ok hfi1, show (1#usize).val = 1 from rfl] at hRec
                have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hBlk
                rw [show validatePlanFuncsA64Aux (liftModuleV2 m) (liftAArch64Plan plan) (prog.val.map liftA64Instr) (k + 1) fi.val =
                  (validateFuncPrologue (liftModuleV2 m) (liftAArch64Plan plan) (liftFunctionV2 f) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) &&
                   validateFuncBlocksA64Aux (liftModuleV2 m) (liftAArch64Plan plan) (liftFunctionV2 f) (liftAArch64FuncPlan fplan) (prog.val.map liftA64Instr) (liftFunctionV2 f).blocks.length 0 &&
                   validatePlanFuncsA64Aux (liftModuleV2 m) (liftAArch64Plan plan) (prog.val.map liftA64Instr) k (fi.val + 1)) from by
                    simp [validatePlanFuncsA64Aux, liftModuleV2, liftAArch64Plan, List.getElem?_map, hgf, hgp]]
                rw [hPro, show (liftFunctionV2 f).blocks.length = f.blocks.val.length from by simp [liftFunctionV2], hBlk, hRec]; rfl

/-- **Refinement of Rust Gate 2 (`validate_aarch64_v2`) to Pure Lean `validateAArch64V2`.** -/
theorem validate_aarch64_v2_refines
    (m : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_aarch64_v2 m plan codeBytes = ok true) :
    validateAArch64V2 (liftModuleV2 m) (liftAArch64Plan plan) (bytesToList codeBytes.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_val.validate_aarch64_v2 at h
  unfold validateAArch64V2
  rcases ok_bind_elim h with ⟨bv, hbv, h⟩
  cases bv with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
  | true =>
      simp only [↓reduceIte] at h
      have hModOk : validateModuleV2 (liftModuleV2 m) = true :=
        (validate_v2_module_spec m true hbv).symm
      by_cases hfl : alloc.vec.Vec.len plan.funcs ≠ alloc.vec.Vec.len m.functions
      · simp only [hfl, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
      · push Not at hfl
        have hfl' : plan.funcs.val.length = m.functions.val.length := by have := congrArg UScalar.val hfl; rwa [vec_len_val, vec_len_val] at this
        simp only [hfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        simp only [lift, bind_ok] at h
        by_cases hfb : alloc.vec.Vec.len m.functions ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.aarch64_val.NO_SYM
        · rw [ite_eq_left hfb] at h; cases ok_inj h
        · have hfb' : m.functions.val.length < noSym := by
            have := Nat.lt_of_not_ge hfb; rwa [vec_len_val, u32_cast_usize_val, no_sym_val, ← noSym_eq] at this
          have hFuncsLen : plan.funcs.val.length < 4294967296 := by rw [noSym_eq] at hfb'; omega
          rw [ite_eq_right hfb] at h
          by_cases hcb : Slice.len codeBytes > 65536#usize
          · simp only [hcb, ↓reduceIte, ok.injEq] at h; exact absurd h Bool.false_ne_true
          · have hcb' : codeBytes.val.length ≤ 65536 := by
              have := Nat.le_of_not_lt hcb; rwa [slice_len_val] at this
            simp only [hcb, ↓reduceIte] at h
            rcases ok_bind_elim h with ⟨o, ho, h⟩
            cases o with
            | none => simp only [ok.injEq] at h; exact absurd h Bool.false_ne_true
            | some prog =>
                have hdec := decode_a64_bytes_spec codeBytes ho
                simp only [Option.map_some] at hdec
                have hProgLen : prog.val.length < 4294967296 := by
                  have hmul : prog.val.length * 4 = codeBytes.val.length := by
                    have h := hdec.symm
                    unfold decodeA64Bytes at h
                    by_cases he : (bytesToList codeBytes.val).isEmpty
                    · simp [he] at h
                    · have hlenAux : ∀ (n : Nat) (bs : List UInt8) (ps : List A64Instr),
                          bs.length = n → decodeA64BytesAux bs = some ps → ps.length * 4 = bs.length := by
                        intro n; induction n using Nat.strongRecOn with
                        | ind n ih =>
                            intro bs ps hlen hd
                            match bs with
                            | [] => simp [decodeA64BytesAux] at hd; subst hd; simp
                            | [b0] => simp [decodeA64BytesAux] at hd
                            | [b0, b1] => simp [decodeA64BytesAux] at hd
                            | [b0, b1, b2] => simp [decodeA64BytesAux] at hd
                            | b0 :: b1 :: b2 :: b3 :: rest =>
                                simp only [decodeA64BytesAux] at hd
                                cases hd1 : decodeA64Word (bytes4ToWordLE b0 b1 b2 b3) with
                                | none => simp [hd1] at hd
                                | some ins =>
                                    simp only [hd1] at hd
                                    cases hd2 : decodeA64BytesAux rest with
                                    | none => simp [hd2] at hd
                                    | some tail =>
                                        simp only [hd2, Option.some.injEq] at hd; subst hd
                                        have := ih rest.length (by simp [← hlen]; omega) rest tail rfl hd2
                                        simp [List.length_cons]; omega
                      simp only [he, Bool.false_eq_true, ↓reduceIte] at h
                      simpa [bytesToList] using hlenAux _ _ _ rfl h
                  omega
                have hPF := validate_plan_funcs_a64_at_spec m plan (alloc.vec.Vec.deref prog) hFuncsLen (by simpa [vec_deref_eq, vec_slice_val] using hProgLen)
                  m.functions.val.length 0#usize true (by change m.functions.val.length - 0 = _; omega) h rfl
                simp only [vec_deref_eq, vec_slice_val] at hPF
                have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hPF
                rw [hModOk]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hfl'' : (liftAArch64Plan plan).funcs.length = (liftModuleV2 m).functions.length := by simp [liftAArch64Plan, liftModuleV2, hfl']
                have hfb'' : ¬((liftModuleV2 m).functions.length ≥ noSym) := by simpa [liftModuleV2] using Nat.not_le_of_lt hfb'
                have hcb'' : ¬((bytesToList codeBytes.val).length > 65536) := by simpa [bytesToList] using (show ¬(codeBytes.val.length > 65536) by omega)
                simp only [hfl'', bne_self_eq_false, hfb'', decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcb'']
                rw [← hdec]; dsimp only; simpa [liftModuleV2] using hPF

/-- **Refinement of the Composed Rust Two-Gate AArch64 Pipeline (`validate_v2_aarch64_pipeline`).** -/
theorem validate_v2_aarch64_pipeline_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true) :
    validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) = true ∧
    validateAArch64V2 (liftModuleV2 opt) (liftAArch64Plan plan) (bytesToList codeBytes.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline at h
  rcases ok_bind_elim h with ⟨b, hb, h⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
  | true =>
      simp only [↓reduceIte] at h
      exact ⟨V2IrOptRefinement.validate_ir_opt_refines orig opt cert hb,
             validate_aarch64_v2_refines opt plan codeBytes h⟩

/-! ## Section 6: Bootable AArch64 Flat Image Builder Refinement -/

private theorem max_u32_spec (a b : Std.U32) {res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.max_u32 a b = ok res) :
    res.val = max a.val b.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.max_u32 at h
  by_cases hge : a ≥ b
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h; exact (Nat.max_eq_left hge).symm
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h; exact (Nat.max_eq_right (Nat.le_of_not_ge hge)).symm

private theorem static_peak_stack_aux_spec (orig : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) :
    ∀ (l : Nat) (limit fi : Std.Usize) (res : Option Std.U32),
      limit.val = l →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_stack_aux orig plan limit fi = ok res →
      res.map (·.val) = staticPeakStackA64Aux (liftModuleV2 orig) (liftAArch64Plan plan) l fi.val := by
  intro l
  induction l with
  | zero =>
      intro limit fi res hl h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_stack_aux at h
      have h0 : limit = 0#usize := UScalar.eq_of_val_eq hl
      simp only [h0, ↓reduceIte, ok.injEq] at h; rw [← h]; simp [staticPeakStackA64Aux]
  | succ k ih =>
      intro limit fi res hl h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_stack_aux at h
      have hne0 : limit ≠ 0#usize := fun e => by have := congrArg UScalar.val e; change limit.val = 0 at this; omega
      simp only [hne0, ↓reduceIte] at h
      by_cases hfi1 : fi ≥ alloc.vec.Vec.len orig.functions
      · have hge : orig.functions.val.length ≤ fi.val := by have : (alloc.vec.Vec.len orig.functions).val ≤ fi.val := hfi1; rwa [vec_len_val] at this
        simp only [hfi1, ↓reduceIte, ok.injEq] at h; rw [← h]
        simp [staticPeakStackA64Aux, liftModuleV2, List.getElem?_eq_none (show (orig.functions.val.map liftFunctionV2).length ≤ fi.val by simp; exact hge)]
      · simp only [hfi1, ↓reduceIte] at h
        by_cases hfi2 : fi ≥ alloc.vec.Vec.len plan.funcs
        · have hge : plan.funcs.val.length ≤ fi.val := by have : (alloc.vec.Vec.len plan.funcs).val ≤ fi.val := hfi2; rwa [vec_len_val] at this
          simp only [hfi2, ↓reduceIte, ok.injEq] at h; rw [← h]
          simp [staticPeakStackA64Aux, liftAArch64Plan, List.getElem?_eq_none (show (plan.funcs.val.map liftAArch64FuncPlan).length ≤ fi.val by simp; exact hge)]
        · simp only [hfi2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨f, hf, h⟩
          rcases ok_bind_elim h with ⟨afp, hafp, h⟩
          rcases ok_bind_elim h with ⟨lim1, hlim1, h⟩
          have hlim1v : lim1.val = k := by rw [(uscalar_sub_ok hlim1).2, hl]; rfl
          have hInstrs : ∀ (instrs : Slice magnetite_ir_v2.InstrV2) (m : Nat) (i : Std.Usize) (o : Option Std.U32),
              instrs.val.length - i.val = m →
              magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_instrs_at orig plan lim1 instrs i = ok o →
              o.map (·.val) = staticPeakInstrsA64 (liftModuleV2 orig) (liftAArch64Plan plan) k ((instrs.val.map liftInstrV2).drop i.val) := by
            intro instrs m; induction m with
            | zero =>
                intro i o hm hi
                unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_instrs_at at hi
                have hge : i ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
                simp only [hge, ↓reduceIte, ok.injEq] at hi; rw [← hi, List.drop_of_length_le (by simp; omega)]; simp [staticPeakInstrsA64, staticPeakInstrsA64Step]
            | succ m' ihm =>
                intro i o hm hi
                unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_instrs_at at hi
                have hlt : ¬(i ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
                simp only [hlt, ↓reduceIte] at hi
                rcases ok_bind_elim hi with ⟨i2, hi2, hi⟩
                rcases ok_bind_elim hi with ⟨orest, horest, hi⟩
                have hi2v := uscalar_add_ok hi2; have h1u : (1#usize).val = 1 := rfl
                have hrest := ihm i2 orest (by omega) horest
                rw [hi2v, h1u] at hrest
                cases orest with
                | none =>
                    simp only [ok.injEq] at hi; rw [← hi]
                    have hltI : i.val < instrs.val.length := by omega
                    rw [list_drop_cons (show (instrs.val.map liftInstrV2)[i.val]? = some (liftInstrV2 (instrs.val[i.val]'hltI)) from by rw [List.getElem?_map, List.getElem?_eq_getElem hltI]; rfl),
                        staticPeakInstrsA64, staticPeakInstrsA64Step]
                    rw [show staticPeakInstrsA64Step (staticPeakStackA64Aux (liftModuleV2 orig) (liftAArch64Plan plan) k) ((instrs.val.map liftInstrV2).drop (i.val + 1)) = none from hrest.symm]; rfl
                | some restMax =>
                    rcases ok_bind_elim hi with ⟨iv, hiv, hi⟩
                    have ⟨_, hgI⟩ := slice_index_ok hiv
                    rw [list_drop_cons (show (instrs.val.map liftInstrV2)[i.val]? = some (liftInstrV2 iv) from by rw [List.getElem?_map, hgI]; rfl),
                        staticPeakInstrsA64, staticPeakInstrsA64Step]
                    rw [show staticPeakInstrsA64Step (staticPeakStackA64Aux (liftModuleV2 orig) (liftAArch64Plan plan) k) ((instrs.val.map liftInstrV2).drop (i.val + 1)) = some restMax.val from hrest.symm]
                    cases iv with
                    | Call _ callee _ =>
                        simp only [liftInstrV2, lift, bind_ok] at hi ⊢
                        rcases ok_bind_elim hi with ⟨oc, hoc, hi⟩
                        have hc := ih lim1 (UScalar.cast .Usize callee) oc hlim1v hoc
                        rw [u32_cast_usize_val] at hc; rw [← hc]
                        cases oc with
                        | none => simp only [Option.map_none, ok.injEq] at hi ⊢; rw [← hi]; rfl
                        | some cPeak =>
                            simp only [Option.map_some] at hi ⊢
                            rcases ok_bind_elim hi with ⟨mx, hmx, hi⟩
                            simp only [ok.injEq] at hi; rw [← hi]; exact congrArg some (max_u32_spec cPeak restMax hmx)
                    | _ => simp only [liftInstrV2, ok.injEq] at hi ⊢; rw [← hi]; rfl
          have hBlocks : ∀ (blocks : Slice magnetite_ir_v2.BlockV2) (m : Nat) (bi : Std.Usize) (o : Option Std.U32),
              blocks.val.length - bi.val = m →
              magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_blocks_at orig plan lim1 blocks bi = ok o →
              o.map (·.val) = staticPeakBlocksA64 (liftModuleV2 orig) (liftAArch64Plan plan) k ((blocks.val.map liftBlockV2).drop bi.val) := by
            intro blocks m; induction m with
            | zero =>
                intro bi o hm hb
                unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_blocks_at at hb
                have hge : bi ≥ Slice.len blocks := by show (Slice.len blocks).val ≤ bi.val; rw [slice_len_val]; omega
                simp only [hge, ↓reduceIte, ok.injEq] at hb; rw [← hb, List.drop_of_length_le (by simp; omega)]; simp [staticPeakBlocksA64, staticPeakBlocksA64Step]
            | succ m' ihm =>
                intro bi o hm hb
                unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.static_peak_blocks_at at hb
                have hlt : ¬(bi ≥ Slice.len blocks) := by show ¬((Slice.len blocks).val ≤ bi.val); rw [slice_len_val]; omega
                simp only [hlt, ↓reduceIte] at hb
                rcases ok_bind_elim hb with ⟨bv, hbv, hb⟩
                rcases ok_bind_elim hb with ⟨ob, hob, hb⟩
                have ⟨_, hgB⟩ := slice_index_ok hbv
                have hbi := hInstrs (alloc.vec.Vec.deref bv.instrs) bv.instrs.val.length 0#usize ob (by simp [vec_deref_eq]) hob
                have h0u : (0#usize).val = 0 := rfl; rw [h0u, List.drop_zero] at hbi
                simp only [vec_deref_eq, vec_slice_val] at hbi
                rw [list_drop_cons (show (blocks.val.map liftBlockV2)[bi.val]? = some (liftBlockV2 bv) from by rw [List.getElem?_map, hgB]; rfl),
                    staticPeakBlocksA64, staticPeakBlocksA64Step, show (liftBlockV2 bv).instrs = bv.instrs.val.map liftInstrV2 from rfl]
                rw [show staticPeakInstrsA64Step (staticPeakStackA64Aux (liftModuleV2 orig) (liftAArch64Plan plan) k) (bv.instrs.val.map liftInstrV2) = ob.map (·.val) from hbi.symm]
                cases ob with
                | none => simp only [Option.map_none, ok.injEq] at hb ⊢; rw [← hb]; rfl
                | some bMax =>
                    simp only [Option.map_some] at hb ⊢
                    rcases ok_bind_elim hb with ⟨bi1, hbi1, hb⟩
                    rcases ok_bind_elim hb with ⟨orest, horest, hb⟩
                    have hrest := ihm bi1 orest (by have := uscalar_add_ok hbi1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) horest
                    rw [uscalar_add_ok hbi1, show (1#usize).val = 1 from rfl] at hrest
                    rw [show staticPeakBlocksA64Step (staticPeakStackA64Aux (liftModuleV2 orig) (liftAArch64Plan plan) k) ((blocks.val.map liftBlockV2).drop (bi.val + 1)) = orest.map (·.val) from hrest.symm]
                    cases orest with
                    | none => simp only [Option.map_none, ok.injEq] at hb ⊢; rw [← hb]; rfl
                    | some restMax =>
                        simp only [Option.map_some] at hb ⊢
                        rcases ok_bind_elim hb with ⟨mx, hmx, hb⟩
                        simp only [ok.injEq] at hb; rw [← hb]; exact congrArg some (max_u32_spec bMax restMax hmx)
          rcases ok_bind_elim h with ⟨osub, hosub, h⟩
          have ⟨_, hgf⟩ := vec_index_ok hf
          have ⟨_, hgp⟩ := vec_index_ok hafp
          have hsub := hBlocks (alloc.vec.Vec.deref f.blocks) f.blocks.val.length 0#usize osub (by simp [vec_deref_eq]) hosub
          have h0u : (0#usize).val = 0 := rfl; rw [h0u, List.drop_zero] at hsub
          simp only [vec_deref_eq, vec_slice_val] at hsub
          rw [staticPeakStackA64Aux,
              show (liftModuleV2 orig).functions[fi.val]? = some (liftFunctionV2 f) from by simp [liftModuleV2, hgf],
              show (liftAArch64Plan plan).funcs[fi.val]? = some (liftAArch64FuncPlan afp) from by simp [liftAArch64Plan, hgp]]
          dsimp only [liftFunctionV2, liftAArch64FuncPlan]
          rw [show staticPeakBlocksA64Step (staticPeakStackA64Aux (liftModuleV2 orig) (liftAArch64Plan plan) k) (f.blocks.val.map liftBlockV2) = osub.map (·.val) from hsub.symm]
          cases osub with
          | none => simp only [Option.map_none, ok.injEq] at h ⊢; rw [← h]; rfl
          | some subMax =>
              simp only [Option.map_some] at h ⊢
              rcases ok_bind_elim h with ⟨i3, hi3, h⟩
              have h3v : i3.val = u32Max - afp.frame_bytes.val := (uscalar_sub_ok hi3).2
              by_cases hgt : subMax > i3
              · have hgt' : afp.frame_bytes.val + subMax.val > u32Max := by
                  have hsub : i3.val < subMax.val := hgt
                  rw [h3v] at hsub
                  have hfb : afp.frame_bytes.val < 2 ^ 32 := afp.frame_bytes.hBounds
                  unfold u32Max at hsub ⊢; omega
                simp only [hgt, hgt', ↓reduceIte, ok.injEq] at h ⊢; rw [← h]; rfl
              · have hle : ¬(afp.frame_bytes.val + subMax.val > u32Max) := by
                  have hsub : subMax.val ≤ i3.val := Nat.le_of_not_lt hgt
                  rw [h3v] at hsub
                  have hfb : afp.frame_bytes.val < 2 ^ 32 := afp.frame_bytes.hBounds
                  unfold u32Max at hsub ⊢; omega
                simp only [hgt, hle, ↓reduceIte] at h ⊢
                rcases ok_bind_elim h with ⟨sum, hsum, h⟩
                simp only [ok.injEq] at h; rw [← h]; exact congrArg some (uscalar_add_ok hsum)

private theorem aarch64_static_peak_stack_v2_spec (orig : magnetite_ir_v2.ModuleV2) (plan : RA64Plan) (fi : Std.Usize)
    {res : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.aarch64_static_peak_stack_v2 orig plan fi = ok res) :
    res.map (·.val) = aarch64StaticPeakStackV2 (liftModuleV2 orig) (liftAArch64Plan plan) fi.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.aarch64_static_peak_stack_v2 at h
  have := static_peak_stack_aux_spec orig plan orig.functions.val.length (alloc.vec.Vec.len orig.functions) fi res (vec_len_val _) h
  simpa [aarch64StaticPeakStackV2, liftModuleV2] using this

private theorem regions_disjoint_spec (lo1 hi1 lo2 hi2 : Std.U64) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.regions_disjoint lo1 hi1 lo2 hi2 = ok res) :
    res = regionsDisjoint lo1.val hi1.val lo2.val hi2.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.regions_disjoint at h
  unfold regionsDisjoint
  by_cases h1 : lo1 = hi1
  · simp only [h1, ↓reduceIte, ok.injEq, beq_self_eq_true, Bool.true_or] at h ⊢; exact h.symm
  · have h1' : (lo1.val == hi1.val) = false := beq_eq_false_iff_ne.mpr (fun e => h1 (UScalar.eq_of_val_eq e))
    simp only [h1, h1', ↓reduceIte, Bool.false_or] at h ⊢
    by_cases h2 : lo2 = hi2
    · simp only [h2, ↓reduceIte, ok.injEq, beq_self_eq_true, Bool.true_or] at h ⊢; exact h.symm
    · have h2' : (lo2.val == hi2.val) = false := beq_eq_false_iff_ne.mpr (fun e => h2 (UScalar.eq_of_val_eq e))
      simp only [h2, h2', ↓reduceIte, Bool.false_or] at h ⊢
      by_cases h3 : hi1 ≤ lo2
      · simp only [h3, ↓reduceIte, ok.injEq, show hi1.val ≤ lo2.val from h3, decide_true, Bool.true_or] at h ⊢; exact h.symm
      · have h3' : ¬(hi1.val ≤ lo2.val) := h3
        simp only [h3, h3', ↓reduceIte, decide_false, Bool.false_or, ok.injEq] at h ⊢
        rw [← h]; exact Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq])

private theorem emit_word_le_spec (out : alloc.vec.Vec Std.U8) (w : Std.U32) {res : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_word_le out w = ok res) :
    bytesToList res.val = bytesToList out.val ++ wordToBytes4LE (u32ToUInt32 w) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_word_le at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
  rcases ok_bind_elim h with ⟨i2, hi2, h⟩
  rcases ok_bind_elim h with ⟨out2, hout2, h⟩
  rcases ok_bind_elim h with ⟨i5, hi5, h⟩
  rcases ok_bind_elim h with ⟨out3, hout3, h⟩
  rcases ok_bind_elim h with ⟨i8, hi8, h⟩
  have hbyte : ∀ (x : Std.U32),
      u8ToUInt8 (UScalar.cast .U8 (x &&& 255#u32)) = (u32ToUInt32 x &&& 0xFF).toUInt8 := fun x => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [u8ToUInt8, u32ToUInt32, UScalar.cast_bv_eq, BitVec.toNat_setWidth, BitVec.toNat_and]
  have hres := vec_push_ok h
  rw [hres, vec_push_ok hout3, vec_push_ok hout2, vec_push_ok hout1]
  simp only [bytesToList, List.map_append, List.append_assoc, List.cons_append, List.nil_append,
    wordToBytes4LE]
  have h2 := (u32_shr_i32_eq hi2).2.2
  have h5 := (u32_shr_i32_eq hi5).2.2
  have h8 := (u32_shr_i32_eq hi8).2.2
  simp only [List.map_cons, List.map_nil, hbyte, h2, h5, h8]; rfl

private theorem emit_a64_bytes_spec (out : alloc.vec.Vec Std.U8) (ins : RA64Instr) {res : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_a64_bytes out ins = ok res) :
    bytesToList res.val = bytesToList out.val ++ encodeA64Bytes [liftA64Instr ins] := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_a64_bytes at h
  rcases ok_bind_elim h with ⟨w, hw, h⟩
  rw [emit_word_le_spec out w h, encode_a64_instr_spec ins hw]
  simp [encodeA64Bytes]

private theorem emit_const64_fixed_spec (out : alloc.vec.Vec Std.U8) (rd : Std.U8) (val : Std.U64)
    {res : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_const64_fixed out rd val = ok res) :
    bytesToList res.val = bytesToList out.val ++ encodeA64Bytes (emitConst64FixedInstrs rd.val (u64ToUInt64 val)) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_const64_fixed at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
  rcases ok_bind_elim h with ⟨i2, hi2, h⟩
  rcases ok_bind_elim h with ⟨out2, hout2, h⟩
  rcases ok_bind_elim h with ⟨i5, hi5, h⟩
  rcases ok_bind_elim h with ⟨out3, hout3, h⟩
  rcases ok_bind_elim h with ⟨i8, hi8, h⟩
  have hu16 : ∀ (x : Std.U64),
      u16ToUInt16 (UScalar.cast .U16 (x &&& 65535#u64)) = (u64ToUInt64 x &&& 0xFFFF).toUInt16 := fun x => by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [u16ToUInt16, u64ToUInt64, UScalar.cast_bv_eq, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [emit_a64_bytes_spec _ _ h, emit_a64_bytes_spec _ _ hout3,
      emit_a64_bytes_spec _ _ hout2, emit_a64_bytes_spec _ _ hout1]
  have h2 := (u64_shr_i32_eq hi2).2.2
  have h5 := (u64_shr_i32_eq hi5).2.2
  have h8 := (u64_shr_i32_eq hi8).2.2
  simp only [emitConst64FixedInstrs, encodeA64Bytes,     liftA64Instr, hu16, h2, h5, h8, List.append_assoc, List.append_nil]; rfl

private theorem append_bytes_loop_spec (src : Slice Std.U8) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U8) (i : Std.Usize) (res : alloc.vec.Vec Std.U8),
      src.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_image.append_bytes_loop out src i = ok res →
      bytesToList res.val = bytesToList out.val ++ (bytesToList src.val).drop i.val := by
  intro n
  induction n with
  | zero =>
      intro out i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.append_bytes_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.append_bytes_loop.body at hcf
      have hge : ¬(i < Slice.len src) := by show ¬(i.val < (Slice.len src).val); rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop
      simp only [ok.injEq] at hloop; subst hloop
      rw [List.drop_of_length_le (by simp [bytesToList]; omega), List.append_nil]
  | succ k ih =>
      intro out i res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.append_bytes_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.append_bytes_loop.body at hcf
      have hlt : i < Slice.len src := by show i.val < (Slice.len src).val; rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨b, hb, hcf⟩
      rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i3, hi3, hcf⟩
      rw [← ok_inj hcf] at hloop; dsimp only at hloop
      have ⟨_, hgb⟩ := slice_index_ok hb
      have hStep := ih out1 i3 res (by have := uscalar_add_ok hi3; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at this; omega) hloop
      rw [uscalar_add_ok hi3, show (1#usize).val = 1 from rfl, show bytesToList out1.val = bytesToList out.val ++ [u8ToUInt8 b] from by simp [bytesToList, vec_push_ok hout1]] at hStep
      have hd := list_drop_cons (show (bytesToList src.val)[i.val]? = some (u8ToUInt8 b) from by simp [bytesToList, List.getElem?_map, hgb])
      rw [hStep, hd, List.append_assoc]; rfl

private theorem append_bytes_spec (out : alloc.vec.Vec Std.U8) (src : Slice Std.U8) {res : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.append_bytes out src = ok res) :
    bytesToList res.val = bytesToList out.val ++ bytesToList src.val := by
  have hStep := append_bytes_loop_spec src src.val.length out 0#usize res (by change src.val.length - 0 = _; omega) h
  have h0u : (0#usize).val = 0 := rfl; rw [h0u, List.drop_zero] at hStep; exact hStep

private theorem boot_setup_instr_count_spec (hasMem : Bool) (argCount : Std.U32) {res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.boot_setup_instr_count hasMem argCount = ok res) :
    res.val = bootSetupInstrCountA64 hasMem argCount.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.boot_setup_instr_count at h
  unfold bootSetupInstrCountA64
  rcases ok_bind_elim h with ⟨ai, hai, h⟩
  rcases ok_bind_elim h with ⟨mi, hmi, h⟩
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  have hres := uscalar_add_ok h
  rw [hres, uscalar_add_ok hi]
  have hmiV : mi.val = if hasMem then 4 else 0 := by cases hasMem <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at hmi <;> subst hmi <;> rfl
  have haiV : ai.val = if argCount.val > 0 then 4 + argCount.val else 0 := by
    by_cases hgt : argCount > 0#u32
    · simp only [hgt, ↓reduceIte] at hai; rw [uscalar_add_ok hai]; simp [show argCount.val > 0 from hgt]
    · simp only [hgt, ↓reduceIte, ok.injEq] at hai; subst hai; simp [show ¬(argCount.val > 0) from hgt]
  rw [hmiV, haiV]; rfl

private theorem emit_aarch64_boot_stub_bytes_loop_spec (argCount : Std.U32) (startReg : Std.U8)
    (hOv : startReg.val + argCount.val < 256) (hArg16 : argCount.val < 65536) :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U8) (k : Std.U32) (res : alloc.vec.Vec Std.U8),
      argCount.val - k.val = n →
      magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes_loop argCount out startReg k = ok res →
      bytesToList res.val = bytesToList out.val ++ encodeA64Bytes (emitLoadArgsA64Instrs startReg.val k.val n) := by
  intro n
  induction n with
  | zero =>
      intro out k res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes_loop.body at hcf
      have hge : ¬(k < argCount) := by rw [uscalar_lt_iff]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at hcf; rw [← hcf] at hloop; dsimp only at hloop
      simp only [ok.injEq] at hloop; subst hloop; simp [emitLoadArgsA64Instrs, encodeA64Bytes]
  | succ m ih =>
      intro out k res hn h
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes_loop at h
      rw [loop] at h; rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes_loop.body at hcf
      have hlt : k < argCount := by rw [uscalar_lt_iff]; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at hcf
      rcases ok_bind_elim hcf with ⟨r, hr, hcf⟩
      rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
      rcases ok_bind_elim hcf with ⟨k1, hk1, hcf⟩
      rw [← ok_inj hcf] at hloop; dsimp only at hloop
      have hk8 : (UScalar.cast .U8 k).val = k.val := by
        change (UScalar.cast .U8 k).bv.toNat = k.bv.toNat
        rw [UScalar.cast_bv_eq .U8, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (show k.val < 256 by omega)
      have hk16 : u16ToUInt16 (UScalar.cast .U16 k) = UInt16.ofNat k.val := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        show (UScalar.cast .U16 k).bv.toNat = k.val % 2 ^ 16
        rw [UScalar.cast_bv_eq .U16, BitVec.toNat_setWidth]; rfl
      have hrv : r.val = startReg.val + k.val := by rw [uscalar_add_ok hr, hk8]
      have hStep := ih out1 k1 res (by have := uscalar_add_ok hk1; have h1u : (1#u32).val = 1 := rfl; rw [h1u] at this; omega) hloop
      rw [uscalar_add_ok hk1, show (1#u32).val = 1 from rfl, emit_a64_bytes_spec out _ hout1] at hStep
      simp only [liftA64Instr, hrv, reg_x9_val, hk16] at hStep
      simp only [emitLoadArgsA64Instrs, encodeA64Bytes, List.append_nil] at hStep ⊢
      rw [hStep, List.append_assoc]

private theorem emit_aarch64_boot_stub_bytes_spec (cfg : RA64BootConfig) (entryIdx : Std.U32)
    (hasMem : Bool) (argCount : Std.U32) (hArgMax : argCount.val ≤ 8) (hEntryMax : entryIdx.val < 4294967294)
    {res : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes cfg entryIdx hasMem argCount = ok res) :
    bytesToList res.val = emitAArch64BootStubBytes (liftAArch64BootImageConfig cfg) entryIdx.val hasMem argCount.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_aarch64_boot_stub_bytes at h
  unfold emitAArch64BootStubBytes emitAArch64BootStubInstrs
  rcases ok_bind_elim h with ⟨out, hout, h⟩
  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
  have hEncApp : ∀ (xs ys : List A64Instr), encodeA64Bytes xs ++ encodeA64Bytes ys = encodeA64Bytes (xs ++ ys) := fun xs ys => by
    induction xs with
    | nil => rfl
    | cons x xr ih => simp only [encodeA64Bytes, List.cons_append, List.append_assoc, ih]
  have hsp : bytesToList out1.val = encodeA64Bytes (emitConst64FixedInstrs regX9 (u64ToUInt64 cfg.stack_top) ++ [.addImm true regSp regX9 0]) := by
    rw [emit_a64_bytes_spec out _ hout1, emit_const64_fixed_spec _ _ _ hout]
    have hnil : bytesToList (alloc.vec.Vec.new Std.U8).val = [] := rfl
    rw [hnil, List.nil_append, hEncApp]
    simp only [reg_x9_val, reg_sp_val, liftA64Instr, u16ToUInt16]
    exact congrArg (fun x => encodeA64Bytes (emitConst64FixedInstrs regX9 (u64ToUInt64 cfg.stack_top) ++ [x])) (by simp [])
  have hEnd : ∀ (o : alloc.vec.Vec Std.U8) (instrs : List A64Instr),
      bytesToList o.val = encodeA64Bytes instrs →
      ((do
        let om ← if hasMem then magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_const64_fixed o magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.REG_X0 cfg.mem_base else ok o
        let i ← 2#u32 + entryIdx
        let o5 ← magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_a64_bytes om (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.Bl i)
        magnetite_ir_v2.magnetite_v2_validator.aarch64_image.emit_a64_bytes o5 (magnetite_ir_v2.magnetite_v2_validator.aarch64_isa.A64Instr.B 0#u32)) = ok res) →
      bytesToList res.val = encodeA64Bytes (instrs ++ (if hasMem then emitConst64FixedInstrs regX0 (u64ToUInt64 cfg.mem_base) else []) ++ [.bl (UInt32.ofNat (2 + entryIdx.val)), .b 0]) := by
    intro o instrs ho ht
    rcases ok_bind_elim ht with ⟨om, hom, ht⟩
    rcases ok_bind_elim ht with ⟨bi, hbi, ht⟩
    rcases ok_bind_elim ht with ⟨o5, ho5, ht⟩
    have homB : bytesToList om.val = encodeA64Bytes (instrs ++ (if hasMem then emitConst64FixedInstrs regX0 (u64ToUInt64 cfg.mem_base) else [])) := by
      cases hasMem with
      | true => simp only [↓reduceIte] at hom ⊢; rw [emit_const64_fixed_spec _ _ _ hom, ho, reg_x0_val, hEncApp]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hom ⊢; rw [← hom, ho, List.append_nil]
    have hbiEq : u32ToUInt32 bi = UInt32.ofNat (2 + entryIdx.val) := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show bi.val = (2 + entryIdx.val) % 2 ^ 32
      rw [uscalar_add_ok hbi]; exact (Nat.mod_eq_of_lt (show 2 + entryIdx.val < 2 ^ 32 by omega)).symm
    rw [emit_a64_bytes_spec _ _ ht, emit_a64_bytes_spec _ _ ho5, homB, hEncApp, hEncApp]
    simp only [liftA64Instr, hbiEq, show u32ToUInt32 0#u32 = 0 from rfl, List.append_assoc, List.singleton_append]
  by_cases hgt : argCount > 0#u32
  · have hgt' : argCount.val > 0 := hgt
    simp only [hgt, hgt', ↓reduceIte] at h ⊢
    rcases ok_bind_elim h with ⟨out2, hout2, h⟩
    rcases ok_bind_elim h with ⟨sr, hsr, h⟩
    rcases ok_bind_elim h with ⟨out3, hout3, h⟩
    have hsrEq : sr.val = if hasMem then regX1 else regX0 := by
      cases hasMem <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at hsr <;> rw [← hsr] <;> simp [reg_x1_val, reg_x0_val]
    have hOv : sr.val + argCount.val < 256 := by cases hasMem <;> simp [hsrEq, regX1, regX0] <;> omega
    have hloopS := emit_aarch64_boot_stub_bytes_loop_spec argCount sr hOv (by omega) argCount.val out2 0#u32 out3
      (by change argCount.val - 0 = _; omega) hout3
    have h0u : (0#u32).val = 0 := rfl; rw [h0u, hsrEq] at hloopS
    have h3B : bytesToList out3.val = encodeA64Bytes (
        (emitConst64FixedInstrs regX9 (u64ToUInt64 cfg.stack_top) ++ [.addImm true regSp regX9 0]) ++
        (emitConst64FixedInstrs regX9 (u64ToUInt64 cfg.args_base) ++ emitLoadArgsA64Instrs (if hasMem then regX1 else regX0) 0 argCount.val)) := by
      rw [hloopS, emit_const64_fixed_spec _ _ _ hout2, hsp, reg_x9_val, hEncApp, hEncApp]
      exact congrArg encodeA64Bytes (by simp only [List.append_assoc])
    simpa [liftAArch64BootImageConfig] using hEnd out3 _ h3B h
  · have hgt' : ¬(argCount.val > 0) := hgt
    simp only [hgt, hgt', ↓reduceIte] at h ⊢
    simpa [liftAArch64BootImageConfig, List.append_nil] using hEnd out1 _ hsp h

/-- **Refinement of the Rust AArch64 Boot-Image Builder (`build_aarch64_v2_boot_image`) to Pure Lean `buildAArch64V2BootImage`.** -/
theorem build_aarch64_v2_boot_image_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (cfg : RA64BootConfig) (rustImg : RA64BootImage)
    (h : magnetite_ir_v2.magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image orig opt cert plan codeBytes cfg = ok (some rustImg)) :
    buildAArch64V2BootImage (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (liftAArch64Plan plan) (bytesToList codeBytes.val) (liftAArch64BootImageConfig cfg) =
      some (liftAArch64BootImage rustImg) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.aarch64_image.build_aarch64_v2_boot_image at h
  unfold buildAArch64V2BootImage
  rcases ok_bind_elim h with ⟨b, hb, h⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
  | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      have ⟨hIr, hA64⟩ := validate_v2_aarch64_pipeline_refines orig opt cert plan codeBytes hb
      simp only [hIr, hA64, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hfiV := u32_cast_usize_val orig.entry_func
      by_cases h1 : UScalar.cast .Usize orig.entry_func ≥ alloc.vec.Vec.len orig.functions
      · simp only [h1, ↓reduceIte, ok.injEq] at h; cases h
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : UScalar.cast .Usize orig.entry_func ≥ alloc.vec.Vec.len plan.funcs
        · simp only [h2, ↓reduceIte, ok.injEq] at h; cases h
        · simp only [h2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨fv, hfv, h⟩
          rcases ok_bind_elim h with ⟨emp, hemp, h⟩
          cases emp with
          | true => simp only [↓reduceIte, ok.injEq] at h; cases h
          | false =>
              have hne : fv.blocks.val ≠ [] := by
                rw [alloc.vec.Vec.is_empty] at hemp; simp only [ok.injEq] at hemp
                exact fun hn => by simp [hn] at hemp
              have hpos : 0 < fv.blocks.val.length := List.length_pos_of_ne_nil hne
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨afp, hafp, h⟩
              rcases ok_bind_elim h with ⟨i3, hi3, h⟩
              have ⟨_, hgf⟩ := vec_index_ok hfv; rw [hfiV] at hgf
              have ⟨_, hgp⟩ := vec_index_ok hafp; rw [hfiV] at hgp
              have hgb0 : fv.blocks.val[0]? = some (fv.blocks.val[0]'hpos) := List.getElem?_eq_getElem hpos
              have h0u : (0#usize).val = 0 := rfl
              have hi3v : i3.val = afp.entry_idx.val * 4 := by rw [uscalar_mul_ok hi3, u64_val_cast_u64]; rfl
              by_cases hgeC : i3 ≥ UScalar.cast .U64 (Slice.len codeBytes)
              · simp only [hgeC, ↓reduceIte, ok.injEq] at h; cases h
              · simp only [hgeC, ↓reduceIte] at h
                have hentLtCode : ¬(afp.entry_idx.val * 4 ≥ codeBytes.val.length) := by
                  have := Nat.lt_of_not_ge hgeC; rw [hi3v, u64_cast_usize_val, slice_len_val] at this; omega
                by_cases hgeE : afp.entry_idx ≥ 33554430#u32
                · simp only [hgeE, ↓reduceIte, ok.injEq] at h; cases h
                · simp only [hgeE, ↓reduceIte] at h
                  have hentLtMax : ¬(afp.entry_idx.val ≥ 0x01FFFFFE) := by
                    have : afp.entry_idx.val < 33554430 := Nat.lt_of_not_ge hgeE; omega
                  rcases ok_bind_elim h with ⟨bv, hbv, h⟩
                  have ⟨_, hgbv⟩ := vec_index_ok hbv; rw [h0u, hgb0] at hgbv
                  have hbvEq : bv = fv.blocks.val[0]'hpos := Option.some.inj hgbv.symm
                  rw [hbvEq] at h
                  rcases ok_bind_elim h with ⟨maxA, hmaxA, h⟩
                  have hmaxAV : maxA.val = if orig.mem_size.val > 0 then 7 else 8 := by
                    by_cases hm : orig.mem_size > 0#u32
                    · have hm' : orig.mem_size.val > 0 := hm
                      simp only [hm, ↓reduceIte, ok.injEq] at hmaxA; subst hmaxA; simp [hm']
                    · have hm' : ¬(orig.mem_size.val > 0) := hm
                      simp only [hm, ↓reduceIte, ok.injEq] at hmaxA; subst hmaxA; simp [hm']
                  by_cases hargGt : UScalar.cast .U32 (alloc.vec.Vec.len (fv.blocks.val[0]'hpos).params) > maxA
                  · rw [ite_eq_left hargGt] at h; exact absurd h (by simp)
                  · rw [ite_eq_right hargGt] at h
                    have hargBnd : (fv.blocks.val[0]'hpos).params.val.length ≤ 8 := by
                      have hSame : (fv.blocks.val[0]'hpos).params.val.length ≤ if orig.mem_size.val > 0 then 7 else 8 := by
                        have hfiLtO : orig.entry_func.val < (liftModuleV2 orig).functions.length := by
                          simpa [liftModuleV2] using (List.getElem?_eq_some_iff.mp hgf).1
                        unfold validateIrOpt at hIr
                        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hIr
                        rcases hIr with ⟨⟨⟨⟨⟨⟨_, _⟩, hMemEq⟩, _⟩, hFL⟩, hCL⟩, hFAll⟩
                        have hfiLtP : orig.entry_func.val < (liftModuleV2 opt).functions.length := by omega
                        have hfiLtC : orig.entry_func.val < (liftOptCert cert).funcs.length := by omega
                        have hfoEq : (liftModuleV2 orig).functions[orig.entry_func.val]'hfiLtO = liftFunctionV2 fv := by
                          have hg := List.getElem?_eq_getElem hfiLtO
                          have hgf' : (liftModuleV2 orig).functions[orig.entry_func.val]? = some (liftFunctionV2 fv) := by
                            simp [liftModuleV2, List.getElem?_map, hgf]
                          rw [hgf'] at hg; exact (Option.some.inj hg).symm
                        have hmemF : ((liftFunctionV2 fv, (liftModuleV2 opt).functions[orig.entry_func.val]'hfiLtP), (liftOptCert cert).funcs[orig.entry_func.val]'hfiLtC) ∈
                            ((liftModuleV2 orig).functions.zip (liftModuleV2 opt).functions).zip (liftOptCert cert).funcs := by
                          rw [List.mem_iff_getElem]; refine ⟨orig.entry_func.val, by simp; omega, ?_⟩
                          simp [List.getElem_zip, hfoEq]
                        have hfp' := hFAll _ hmemF; dsimp only at hfp'
                        rcases hfp' with ⟨⟨⟨⟨⟨⟨_, _⟩, hBL⟩, _⟩, _⟩, hEnt⟩, hBAll⟩
                        cases hcs : ((liftOptCert cert).funcs[orig.entry_func.val]'hfiLtC).blocks with
                        | nil =>
                            rw [hcs] at hBL
                            have hbl0 : (liftFunctionV2 fv).blocks.length = 0 := hBL.symm
                            simp only [liftFunctionV2, List.length_map] at hbl0
                            exact absurd hbl0 (Nat.ne_of_gt hpos)
                        | cons r0 rs =>
                            rw [hcs] at hEnt hBAll; simp only [List.getElem?_cons_zero] at hEnt
                            cases r0 with
                            | dead => simp [isEntryRuleOk] at hEnt
                            | foldedTrampoline => simp [isEntryRuleOk] at hEnt
                            | live ob _ _ =>
                                simp only [isEntryRuleOk, beq_iff_eq] at hEnt; subst hEnt
                                unfold validateOptBlocksAt at hBAll; simp only [Bool.and_eq_true] at hBAll
                                have hr0 := hBAll.1; unfold validateOptBlockRule at hr0; dsimp only at hr0
                                rw [show (liftFunctionV2 fv).blocks[0]? = some (liftBlockV2 (fv.blocks.val[0]'hpos)) from by simp [liftFunctionV2, List.getElem?_map, hgb0]] at hr0
                                dsimp only at hr0; unfold validateOptLiveBlock at hr0
                                cases hbo : ((liftModuleV2 opt).functions[orig.entry_func.val]'hfiLtP).blocks[0]? with
                                | none => rw [hbo] at hr0; simp at hr0
                                | some bOpt =>
                                    rw [hbo] at hr0; dsimp only at hr0
                                    have hpt : paramTypesMatch (liftFunctionV2 fv) (liftBlockV2 (fv.blocks.val[0]'hpos)).params ((liftModuleV2 opt).functions[orig.entry_func.val]'hfiLtP) bOpt.params = true := by
                                      cases hh : paramTypesMatch (liftFunctionV2 fv) (liftBlockV2 (fv.blocks.val[0]'hpos)).params ((liftModuleV2 opt).functions[orig.entry_func.val]'hfiLtP) bOpt.params
                                      · rw [hh] at hr0; simp at hr0
                                      · rfl
                                    have hlenP : (fv.blocks.val[0]'hpos).params.val.length = bOpt.params.length := by
                                      unfold paramTypesMatch at hpt; simp only [Bool.and_eq_true, beq_iff_eq] at hpt
                                      simpa [liftBlockV2, u32sToNatList] using hpt.1
                                    have hMemEq' : orig.mem_size.val = (liftModuleV2 opt).memSize := hMemEq
                                    rw [hlenP, hMemEq']
                                    unfold validateAArch64V2 at hA64
                                    cases hvo : validateModuleV2 (liftModuleV2 opt) with
                                    | false => simp [hvo] at hA64
                                    | true =>
                                        simp only [hvo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA64
                                        split at hA64; · simp at hA64
                                        split at hA64; · simp at hA64
                                        cases hd : decodeA64Bytes (bytesToList codeBytes.val) with
                                        | none => rw [hd] at hA64; simp at hA64
                                        | some prog =>
                                            rw [hd] at hA64
                                            have hProAt : ∀ (k fi : Nat),
                                                validatePlanFuncsA64Aux (liftModuleV2 opt) (liftAArch64Plan plan) prog k fi = true →
                                                ∀ idx, fi ≤ idx → idx < fi + k →
                                                  ∃ fo fpo, (liftModuleV2 opt).functions[idx]? = some fo ∧ (liftAArch64Plan plan).funcs[idx]? = some fpo ∧
                                                    validateFuncPrologue (liftModuleV2 opt) (liftAArch64Plan plan) fo fpo prog = true := by
                                              intro k; induction k with
                                              | zero => intro fi _ idx h1 h2; omega
                                              | succ k ih =>
                                                  intro fi hv idx h1 h2
                                                  unfold validatePlanFuncsA64Aux at hv
                                                  cases h1' : (liftModuleV2 opt).functions[fi]? with
                                                  | none => rw [h1'] at hv; simp at hv
                                                  | some fo =>
                                                      cases h2' : (liftAArch64Plan plan).funcs[fi]? with
                                                      | none => rw [h1', h2'] at hv; simp at hv
                                                      | some fpo =>
                                                          rw [h1', h2'] at hv; simp only [Bool.and_eq_true] at hv
                                                          by_cases he : idx = fi
                                                          · subst he; exact ⟨fo, fpo, h1', h2', hv.1.1⟩
                                                          · exact ih (fi + 1) hv.2 idx (by omega) (by omega)
                                            rcases hProAt _ _ hA64 orig.entry_func.val (Nat.zero_le _) (by omega) with ⟨fo, fpo, hfo, _, hpro⟩
                                            rw [List.getElem?_eq_getElem hfiLtP] at hfo; cases hfo
                                            unfold validateFuncPrologue at hpro
                                            dsimp only at hpro
                                            cases hc1 : (decide (fpo.frameBytes < 16) || decide (fpo.frameBytes > 2048) || fpo.frameBytes % 16 != 0) <;>
                                              simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hpro
                                            · cases hc2 : (!checkSavedRegsValid fpo.savedRegs) <;>
                                                simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hpro
                                              · cases hc3 : (decide ((liftModuleV2 opt).memSize > 0) && !regInList fpo.savedRegs regX28) <;>
                                                  simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hpro
                                                · by_cases hc4 : (fpo.spillSlots + fpo.savedRegs.length + 2) * 8 > fpo.frameBytes
                                                  · simp only [hc4, ↓reduceIte] at hpro; exact absurd hpro Bool.false_ne_true
                                                  · simp only [hc4, ↓reduceIte] at hpro
                                                    by_cases hfl : (fpo.blocks.length != (liftModuleV2 opt).functions[orig.entry_func.val].blocks.length) = true
                                                    · simp only [hfl, ↓reduceIte] at hpro; exact absurd hpro Bool.false_ne_true
                                                    · simp only [hfl] at hpro
                                                      rw [hbo] at hpro
                                                      cases hbp0 : fpo.blocks[0]? with
                                                      | none => rw [hbp0] at hpro; exact absurd hpro Bool.false_ne_true
                                                      | some bp0 =>
                                                          rw [hbp0] at hpro; dsimp only at hpro
                                                          by_cases hgt' : bOpt.params.length > (if (liftModuleV2 opt).memSize > 0 then 7 else 8)
                                                          · simp only [hgt', decide_true, Bool.or_true, ↓reduceIte] at hpro; exact absurd hpro Bool.false_ne_true
                                                          · omega
                      by_cases hm : orig.mem_size.val > 0 <;> simp [hm] at hSame <;> omega
                    have hargCast : (UScalar.cast .U32 (alloc.vec.Vec.len (fv.blocks.val[0]'hpos).params)).val = (fv.blocks.val[0]'hpos).params.val.length := by
                      rw [usize_cast_u32_val (by rw [vec_len_val]; omega), vec_len_val]
                    have hargLe : ¬((fv.blocks.val[0]'hpos).params.val.length > if orig.mem_size.val > 0 then 7 else 8) := by
                      have hle := Nat.le_of_not_lt hargGt; rw [hargCast, hmaxAV] at hle
                      by_cases hm : orig.mem_size.val > 0 <;> simp only [hm, ↓reduceIte] at hle ⊢ <;> omega
                    rcases ok_bind_elim h with ⟨oPeak, hoPeak, h⟩
                    have hPeakS := aarch64_static_peak_stack_v2_spec orig plan (UScalar.cast .Usize orig.entry_func) hoPeak
                    rw [hfiV] at hPeakS
                    cases oPeak with
                    | none => simp only [ok.injEq] at h; cases h
                    | some p =>
                        simp only [Option.map_some] at hPeakS
                        by_cases hpkGt : UScalar.cast .U64 p > cfg.stack_budget
                        · simp only [hpkGt, ↓reduceIte, ok.injEq] at h; cases h
                        · have hpkLe : ¬(p.val > cfg.stack_budget.val) := by
                            have := Nat.le_of_not_lt hpkGt; rw [u64_val_cast_u64] at this; omega
                          simp only [hpkGt, ↓reduceIte] at h
                          rcases ok_bind_elim h with ⟨i8, hi8, h⟩
                          by_cases hi8n : i8 ≠ 0#u64
                          · simp only [hi8n, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                          · push Not at hi8n
                            have hImgAl : cfg.image_base.val % 4 = 0 := by
                              simp only [HMod.hMod, UScalar.rem, show ((4#u64).val != 0) = true from rfl, ↓reduceIte, ok.injEq] at hi8
                              rw [hi8n] at hi8; have := congrArg UScalar.val hi8; exact this
                            simp only [hi8n, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                            rcases ok_bind_elim h with ⟨i9, hi9, h⟩
                            by_cases hi9n : i9 ≠ 0#u64
                            · simp only [hi9n, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                            · push Not at hi9n
                              have hStkAl : cfg.stack_top.val % 16 = 0 := by
                                simp only [HMod.hMod, UScalar.rem, show ((16#u64).val != 0) = true from rfl, ↓reduceIte, ok.injEq] at hi9
                                rw [hi9n] at hi9; have := congrArg UScalar.val hi9; exact this
                              simp only [hi9n, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                              rcases ok_bind_elim h with ⟨i10, hi10, h⟩
                              by_cases hi10n : i10 ≠ 0#u64
                              · simp only [hi10n, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                              · push Not at hi10n
                                have hMemAl : cfg.mem_base.val % 8 = 0 := by
                                  simp only [HMod.hMod, UScalar.rem, show ((8#u64).val != 0) = true from rfl, ↓reduceIte, ok.injEq] at hi10
                                  rw [hi10n] at hi10; have := congrArg UScalar.val hi10; exact this
                                simp only [hi10n, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                                rcases ok_bind_elim h with ⟨i11, hi11, h⟩
                                by_cases hi11n : i11 ≠ 0#u64
                                · simp only [hi11n, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                · push Not at hi11n
                                  have hArgAl : cfg.args_base.val % 8 = 0 := by
                                    simp only [HMod.hMod, UScalar.rem, show ((8#u64).val != 0) = true from rfl, ↓reduceIte, ok.injEq] at hi11
                                    rw [hi11n] at hi11; have := congrArg UScalar.val hi11; exact this
                                  simp only [hi11n, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                                  by_cases hsbGt : cfg.stack_budget > cfg.stack_top
                                  · simp only [hsbGt, ↓reduceIte, ok.injEq] at h; cases h
                                  · have hsbLe : ¬(cfg.stack_budget.val > cfg.stack_top.val) := hsbGt
                                    simp only [hsbGt, ↓reduceIte] at h
                                    rcases ok_bind_elim h with ⟨setupI, hsetupI, h⟩
                                    rcases ok_bind_elim h with ⟨i12, hi12, h⟩
                                    rcases ok_bind_elim h with ⟨haltOff, hhaltOff, h⟩
                                    rcases ok_bind_elim h with ⟨i13, hi13, h⟩
                                    rcases ok_bind_elim h with ⟨stubLen, hstubLen, h⟩
                                    rcases ok_bind_elim h with ⟨imgSize, himgSize, h⟩
                                    rcases ok_bind_elim h with ⟨i17, hi17, h⟩
                                    have hsetupV := boot_setup_instr_count_spec _ _ hsetupI
                                    rw [hargCast] at hsetupV
                                    have hhaltV : haltOff.val = (bootSetupInstrCountA64 (decide (orig.mem_size > 0#u32)) (fv.blocks.val[0]'hpos).params.val.length + 1) * 4 := by
                                      rw [uscalar_mul_ok hhaltOff, uscalar_add_ok hi12, hsetupV]; rfl
                                    have hstubV : stubLen.val = (bootSetupInstrCountA64 (decide (orig.mem_size > 0#u32)) (fv.blocks.val[0]'hpos).params.val.length + 2) * 4 := by
                                      rw [uscalar_mul_ok hstubLen, uscalar_add_ok hi13, hsetupV]; rfl
                                    have himgSizeV : imgSize.val = stubLen.val + codeBytes.val.length := by
                                      rw [uscalar_add_ok himgSize, u64_val_cast_u64, u64_cast_usize_val, slice_len_val]
                                    by_cases h17 : imgSize > i17
                                    · simp only [h17, ↓reduceIte, ok.injEq] at h; cases h
                                    · simp only [h17, ↓reduceIte] at h
                                      rcases ok_bind_elim h with ⟨imgHi, himgHi, h⟩
                                      rcases ok_bind_elim h with ⟨stkLo, hstkLo, h⟩
                                      rcases ok_bind_elim h with ⟨i18, hi18, h⟩
                                      by_cases h18 : UScalar.cast .U64 orig.mem_size > i18
                                      · simp only [h18, ↓reduceIte, ok.injEq] at h; cases h
                                      · simp only [h18, ↓reduceIte] at h
                                        rcases ok_bind_elim h with ⟨memHi, hmemHi, h⟩
                                        rcases ok_bind_elim h with ⟨argBytes, hargBytes, h⟩
                                        rcases ok_bind_elim h with ⟨i20, hi20, h⟩
                                        by_cases h20 : argBytes > i20
                                        · simp only [h20, ↓reduceIte, ok.injEq] at h; cases h
                                        · simp only [h20, ↓reduceIte] at h
                                          rcases ok_bind_elim h with ⟨argHi, hargHi, h⟩
                                          rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                                          cases b2 with
                                          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                          | true =>
                                              simp only [↓reduceIte] at h
                                              rcases ok_bind_elim h with ⟨b3, hb3, h⟩
                                              cases b3 with
                                              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                              | true =>
                                                  simp only [↓reduceIte] at h
                                                  rcases ok_bind_elim h with ⟨b4, hb4, h⟩
                                                  cases b4 with
                                                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                                  | true =>
                                                      simp only [↓reduceIte] at h
                                                      rcases ok_bind_elim h with ⟨b5, hb5, h⟩
                                                      cases b5 with
                                                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                                      | true =>
                                                          simp only [↓reduceIte] at h
                                                          rcases ok_bind_elim h with ⟨b6, hb6, h⟩
                                                          cases b6 with
                                                          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                                          | true =>
                                                              simp only [↓reduceIte] at h
                                                              rcases ok_bind_elim h with ⟨b7, hb7, h⟩
                                                              cases b7 with
                                                              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; cases h
                                                              | true =>
                                                                  simp only [↓reduceIte] at h
                                                                  rcases ok_bind_elim h with ⟨stubOut, hstubOut, h⟩
                                                                  rcases ok_bind_elim h with ⟨imgOut, himgOut, h⟩
                                                                  simp only [ok.injEq, Option.some.injEq] at h; subst h
                                                                  have himgHiV : imgHi.val = cfg.image_base.val + stubLen.val + codeBytes.val.length := by
                                                                    rw [uscalar_add_ok himgHi, himgSizeV]; omega
                                                                  have hstkLoV : stkLo.val = cfg.stack_top.val - cfg.stack_budget.val := (uscalar_sub_ok hstkLo).2
                                                                  have hmemHiV : memHi.val = cfg.mem_base.val + orig.mem_size.val := by rw [uscalar_add_ok hmemHi, u64_val_cast_u64]
                                                                  have hargHiV : argHi.val = cfg.args_base.val + (fv.blocks.val[0]'hpos).params.val.length * 8 := by
                                                                    rw [uscalar_add_ok hargHi, uscalar_mul_ok hargBytes, u64_val_cast_u64, hargCast]; rfl
                                                                  have hmaxEq : core.num.U64.MAX.val = u64Max := by decide
                                                                  have hnoOv1 : ¬(cfg.image_base.val + stubLen.val + codeBytes.val.length > u64Max) := by
                                                                    have : imgSize.val ≤ i17.val := Nat.le_of_not_lt h17
                                                                    rw [himgSizeV, (uscalar_sub_ok hi17).2, hmaxEq] at this; omega
                                                                  have hnoOv2 : ¬(cfg.mem_base.val + orig.mem_size.val > u64Max) := by
                                                                    have : (UScalar.cast .U64 orig.mem_size).val ≤ i18.val := Nat.le_of_not_lt h18
                                                                    have h18le : orig.mem_size.val ≤ u64Max - cfg.mem_base.val := by
                                                                      rw [u64_val_cast_u64, (uscalar_sub_ok hi18).2, hmaxEq] at this; exact this
                                                                    have := (uscalar_sub_ok hi18).1; omega
                                                                  have hnoOv3 : ¬(cfg.args_base.val + (fv.blocks.val[0]'hpos).params.val.length * 8 > u64Max) := by
                                                                    have : argBytes.val ≤ i20.val := Nat.le_of_not_lt h20
                                                                    have h20le : (fv.blocks.val[0]'hpos).params.val.length * 8 ≤ u64Max - cfg.args_base.val := by
                                                                      rw [uscalar_mul_ok hargBytes, u64_val_cast_u64, hargCast, (uscalar_sub_ok hi20).2, hmaxEq] at this; exact this
                                                                    have := (uscalar_sub_ok hi20).1; omega
                                                                  have hmemD : decide (orig.mem_size > 0#u32) = decide (orig.mem_size.val > 0) :=
                                                                    Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq])
                                                                  have hstubS := emit_aarch64_boot_stub_bytes_spec cfg afp.entry_idx (decide (orig.mem_size > 0#u32)) _
                                                                    (by rw [hargCast]; exact hargBnd) (by have := Nat.lt_of_not_ge hgeE; omega) hstubOut
                                                                  rw [hargCast, hmemD] at hstubS
                                                                  have happS := append_bytes_spec stubOut codeBytes himgOut
                                                                  rw [show aarch64StaticPeakStackV2 (liftModuleV2 orig) (liftAArch64Plan plan) (liftModuleV2 orig).entryFunc =
                                                                      some p.val from hPeakS.symm]
                                                                  simp only [liftModuleV2, liftAArch64Plan, liftAArch64BootImageConfig, liftAArch64BootImage,
                                                                    List.getElem?_map, hgf, hgp, Option.map_some, liftFunctionV2, liftAArch64FuncPlan,
                                                                    hgb0, liftBlockV2, u32sToNatList, List.length_map,
                                                                    show (bytesToList codeBytes.val).length = codeBytes.val.length from by simp [bytesToList],
                                                                    hentLtCode, hentLtMax, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                                                                  simp only [hpkLe, show (u64ToUInt64 cfg.image_base).toNat = cfg.image_base.val from rfl,
                                                                    show (u64ToUInt64 cfg.stack_top).toNat = cfg.stack_top.val from rfl,
                                                                    show (u64ToUInt64 cfg.stack_budget).toNat = cfg.stack_budget.val from rfl,
                                                                    show (u64ToUInt64 cfg.mem_base).toNat = cfg.mem_base.val from rfl,
                                                                    show (u64ToUInt64 cfg.args_base).toNat = cfg.args_base.val from rfl,
                                                                    hImgAl, hStkAl, hMemAl, hArgAl, bne_self_eq_false, ↓reduceIte, hsbLe]
                                                                  have hhaltV' : haltOff.val = (bootSetupInstrCountA64 (decide (orig.mem_size.val > 0)) (fv.blocks.val[0]'hpos).params.val.length + 1) * 4 := by rwa [← hmemD]
                                                                  have hstubV' : stubLen.val = (bootSetupInstrCountA64 (decide (orig.mem_size.val > 0)) (fv.blocks.val[0]'hpos).params.val.length + 2) * 4 := by rwa [← hmemD]
                                                                  have hd2 : regionsDisjoint cfg.image_base.val imgHi.val stkLo.val cfg.stack_top.val = true := (regions_disjoint_spec _ _ _ _ hb2).symm
                                                                  have hd3 : regionsDisjoint cfg.image_base.val imgHi.val cfg.mem_base.val memHi.val = true := (regions_disjoint_spec _ _ _ _ hb3).symm
                                                                  have hd4 : regionsDisjoint cfg.mem_base.val memHi.val stkLo.val cfg.stack_top.val = true := (regions_disjoint_spec _ _ _ _ hb4).symm
                                                                  have hd5 : regionsDisjoint cfg.args_base.val argHi.val cfg.image_base.val imgHi.val = true := (regions_disjoint_spec _ _ _ _ hb5).symm
                                                                  have hd6 : regionsDisjoint cfg.args_base.val argHi.val stkLo.val cfg.stack_top.val = true := (regions_disjoint_spec _ _ _ _ hb6).symm
                                                                  have hd7 : regionsDisjoint cfg.args_base.val argHi.val cfg.mem_base.val memHi.val = true := (regions_disjoint_spec _ _ _ _ hb7).symm
                                                                  rw [himgHiV] at hd2 hd3 hd5
                                                                  rw [hstkLoV] at hd2 hd4 hd6
                                                                  rw [hmemHiV] at hd3 hd4 hd7
                                                                  rw [hargHiV] at hd5 hd6 hd7
                                                                  by_cases hm : orig.mem_size.val > 0 <;>
                                                                    simp only [hm, ↓reduceIte] at hargLe hhaltV' hstubV' hstubS ⊢ <;>
                                                                    rw [ite_eq_right hargLe, ← hhaltV', ← hstubV'] <;>
                                                                    simp only [hnoOv1, hnoOv2, hnoOv3, Bool.or_self, Bool.false_eq_true, decide_false, decide_true, ↓reduceIte,
                                                                      hd2, hd3, hd4, hd5, hd6, hd7, Bool.not_true, happS, hstubS, hargCast, liftAArch64BootImageConfig]

end Magnetite.Proofs.AArch64V2Refinement
