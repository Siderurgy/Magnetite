import Magnetite.Proofs.Rv32iEncodeRoundTrip
import Magnetite.Proofs.Rv32iV2Lowering

/-!
# Soundness Proof for Gate 2 (`validateRv32iV2`) on Raw `.text` Machine-Code Bytes

Proves that whenever `validateRv32iV2 m plan codeBytes = true` (Gate 2 accepts an
untrusted compiler's raw RV32I `.text` byte sequence and verification plan), executing
those exact bytes directly under unified von Neumann RV32I operational semantics
(`runUntilPcUnified`, where instruction fetch and data loads/stores share the same
mutable byte-addressed memory `st.mem`) preserves `MiniIR v2` semantics (`evalModuleV2`)
for every admitted input, with:
* arbitrary multi-function calls (including recursion) and arbitrary CFG loops,
* full 8/16/32/64-bit signed/unsigned arithmetic, bitwise, shift, comparison, and cast ops,
* byte/half/word/dword little-endian linear memory reads and writes,
* strict isolation of `.text`, stack `[initSp - stackBudget, initSp)`, and linear memory
  `[memBase, memBase + m.memSize)`,
* ILP32 calling-convention preservation (`sp`, `ra`, `s0..s11`),
* zero traps, zero `sorry`, zero `bv_decide`, and standard Lean axioms only.
-/

namespace Magnetite.Proofs.Rv32iV2Validator

open Magnetite.MiniIRv2
open Magnetite.Rv32i (Instr Reg sext12 sext13 sext21)
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Proofs.Rv32iEncodeRoundTrip
open Magnetite.Proofs.Rv32iV2SymAlg
open Magnetite.Proofs.Rv32iV2Lowering

/-! ## 1. Binary Decoding Well-Formedness & Unified Von Neumann Stepping -/

private theorem u32_and_mask_lt (x : UInt32) (k : Nat) (hk : k < 32) :
    (x &&& UInt32.ofNat (2 ^ k - 1)).toNat < 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by omega) hk)
  have h1 : (x &&& UInt32.ofNat (2 ^ k - 1)).toNat = x.toNat &&& (2 ^ k - 1) := by
    change (x.toNat &&& ((2 ^ k - 1) % 2 ^ 32)) = _
    rw [Nat.mod_eq_of_lt hlt]
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

private theorem u32_and_0x1F_lt (x : UInt32) : (x &&& 0x1F).toNat < 32 :=
  u32_and_mask_lt x 5 (by omega)

private theorem u32_and_0xFFF_lt (x : UInt32) : (x &&& 0xFFF).toNat < 4096 :=
  u32_and_mask_lt x 12 (by omega)

private theorem u32_and_0xFFFFF000_mod (x : UInt32) :
    (x &&& (0xFFFFF000 : UInt32)).toNat % 4096 = 0 := by
  have h : ∀ i < 12, (x &&& (0xFFFFF000 : UInt32)).toBitVec.getLsbD i = false := by
    intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have hm : ∀ k < 12, (0xFFFFF000 : UInt32).toBitVec.getLsbD k = false := by decide
    rw [hm i hi, Bool.and_false]
  have hmod : (x &&& (0xFFFFF000 : UInt32)).toNat % 2 ^ 12 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 12
    · simp only [hi, decide_true, Bool.true_and]
      exact h i hi
    · simp [hi]
  exact hmod

private theorem decode_immS_lt (w : UInt32) :
    ((((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F)).toNat < 4096 := by
  have hbit : ∀ i, 12 ≤ i → ((((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F)).toNat.testBit i = false := by
    intro i hi
    by_cases h32 : i < 32
    · show ((((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F)).toBitVec.getLsbD i = false
      rw [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ i h32]
      have h5 : (5 : UInt32).toNat % 32 = 5 := rfl
      rw [h5, UInt32.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and]
      have h7f : ∀ k < 32, 7 ≤ k → (0x7F : UInt32).toBitVec.getLsbD k = false := by decide
      have h1f : ∀ k < 32, 5 ≤ k → (0x1F : UInt32).toBitVec.getLsbD k = false := by decide
      simp only [show 5 ≤ i by omega, ↓reduceIte, h7f (i - 5) (by omega) (by omega),
        h1f i h32 (by omega), Bool.and_false, Bool.or_self]
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toBitVec _).isLt
        (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ i)))
  have hmod : ((((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F)).toNat % 2 ^ 12 =
      ((((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F)).toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 12
    · simp [hi]
    · rw [hbit i (by omega)]; simp [hi]
  rw [← hmod]; exact Nat.mod_lt _ (by decide)

private theorem decode_immB_wf (w : UInt32) :
    let immB :=
      (((w >>> 31) &&& 0x1) <<< 12) |||
      (((w >>> 7) &&& 0x1) <<< 11) |||
      (((w >>> 25) &&& 0x3F) <<< 5) |||
      (((w >>> 8) &&& 0xF) <<< 1)
    immB.toNat < 8192 ∧ immB.toNat % 2 = 0 := by
  dsimp only
  have hhi : ∀ i, 13 ≤ i →
      ((((w >>> 31) &&& 0x1) <<< 12) ||| (((w >>> 7) &&& 0x1) <<< 11) |||
       (((w >>> 25) &&& 0x3F) <<< 5) ||| (((w >>> 8) &&& 0xF) <<< 1)).toNat.testBit i = false := by
    intro i hi
    by_cases h32 : i < 32
    · show (_ : UInt32).toBitVec.getLsbD i = false
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ i h32]
      have hs12 : (12 : UInt32).toNat % 32 = 12 := rfl
      have hs11 : (11 : UInt32).toNat % 32 = 11 := rfl
      have hs5 : (5 : UInt32).toNat % 32 = 5 := rfl
      have hs1 : (1 : UInt32).toNat % 32 = 1 := rfl
      rw [hs12, hs11, hs5, hs1]
      simp only [show 12 ≤ i by omega, show 11 ≤ i by omega, show 5 ≤ i by omega, show 1 ≤ i by omega,
        ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and]
      have h1 : ∀ k < 32, 1 ≤ k → (0x1 : UInt32).toBitVec.getLsbD k = false := by decide
      have h3f : ∀ k < 32, 6 ≤ k → (0x3F : UInt32).toBitVec.getLsbD k = false := by decide
      have hf : ∀ k < 32, 4 ≤ k → (0xF : UInt32).toBitVec.getLsbD k = false := by decide
      rw [h1 (i - 12) (by omega) (by omega), h1 (i - 11) (by omega) (by omega),
        h3f (i - 5) (by omega) (by omega), hf (i - 1) (by omega) (by omega)]
      simp
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toBitVec _).isLt
        (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ i)))
  have hbit0 :
      ((((w >>> 31) &&& 0x1) <<< 12) ||| (((w >>> 7) &&& 0x1) <<< 11) |||
       (((w >>> 25) &&& 0x3F) <<< 5) ||| (((w >>> 8) &&& 0xF) <<< 1)).toNat.testBit 0 = false := by
    show (_ : UInt32).toBitVec.getLsbD 0 = false
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ 0 (by omega)]
    rfl
  constructor
  · have hmod : ((((w >>> 31) &&& 0x1) <<< 12) ||| (((w >>> 7) &&& 0x1) <<< 11) |||
       (((w >>> 25) &&& 0x3F) <<< 5) ||| (((w >>> 8) &&& 0xF) <<< 1)).toNat % 2 ^ 13 =
       ((((w >>> 31) &&& 0x1) <<< 12) ||| (((w >>> 7) &&& 0x1) <<< 11) |||
       (((w >>> 25) &&& 0x3F) <<< 5) ||| (((w >>> 8) &&& 0xF) <<< 1)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 13
      · simp [hi]
      · rw [hhi i (by omega)]; simp [hi]
    rw [← hmod]; exact Nat.mod_lt _ (by decide)
  · rw [Nat.testBit_zero, decide_eq_false_iff_not] at hbit0; omega

private theorem decode_immJ_wf (w : UInt32) :
    let immJ :=
      (((w >>> 31) &&& 0x1) <<< 20) |||
      (((w >>> 12) &&& 0xFF) <<< 12) |||
      (((w >>> 20) &&& 0x1) <<< 11) |||
      (((w >>> 21) &&& 0x3FF) <<< 1)
    immJ.toNat < 2097152 ∧ immJ.toNat % 2 = 0 := by
  dsimp only
  have hhi : ∀ i, 21 ≤ i →
      ((((w >>> 31) &&& 0x1) <<< 20) ||| (((w >>> 12) &&& 0xFF) <<< 12) |||
       (((w >>> 20) &&& 0x1) <<< 11) ||| (((w >>> 21) &&& 0x3FF) <<< 1)).toNat.testBit i = false := by
    intro i hi
    by_cases h32 : i < 32
    · show (_ : UInt32).toBitVec.getLsbD i = false
      simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ i h32]
      have hs20 : (20 : UInt32).toNat % 32 = 20 := rfl
      have hs12 : (12 : UInt32).toNat % 32 = 12 := rfl
      have hs11 : (11 : UInt32).toNat % 32 = 11 := rfl
      have hs1 : (1 : UInt32).toNat % 32 = 1 := rfl
      rw [hs20, hs12, hs11, hs1]
      simp only [show 20 ≤ i by omega, show 12 ≤ i by omega, show 11 ≤ i by omega, show 1 ≤ i by omega,
        ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and]
      have h1 : ∀ k < 32, 1 ≤ k → (0x1 : UInt32).toBitVec.getLsbD k = false := by decide
      have hff : ∀ k < 32, 8 ≤ k → (0xFF : UInt32).toBitVec.getLsbD k = false := by decide
      have h3ff : ∀ k < 32, 10 ≤ k → (0x3FF : UInt32).toBitVec.getLsbD k = false := by decide
      rw [h1 (i - 20) (by omega) (by omega), hff (i - 12) (by omega) (by omega),
        h1 (i - 11) (by omega) (by omega), h3ff (i - 1) (by omega) (by omega)]
      simp
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toBitVec _).isLt
        (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ i)))
  have hbit0 :
      ((((w >>> 31) &&& 0x1) <<< 20) ||| (((w >>> 12) &&& 0xFF) <<< 12) |||
       (((w >>> 20) &&& 0x1) <<< 11) ||| (((w >>> 21) &&& 0x3FF) <<< 1)).toNat.testBit 0 = false := by
    show (_ : UInt32).toBitVec.getLsbD 0 = false
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ 0 (by omega)]
    rfl
  constructor
  · have hmod : ((((w >>> 31) &&& 0x1) <<< 20) ||| (((w >>> 12) &&& 0xFF) <<< 12) |||
       (((w >>> 20) &&& 0x1) <<< 11) ||| (((w >>> 21) &&& 0x3FF) <<< 1)).toNat % 2 ^ 21 =
       ((((w >>> 31) &&& 0x1) <<< 20) ||| (((w >>> 12) &&& 0xFF) <<< 12) |||
       (((w >>> 20) &&& 0x1) <<< 11) ||| (((w >>> 21) &&& 0x3FF) <<< 1)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 21
      · simp [hi]
      · rw [hhi i (by omega)]; simp [hi]
    rw [← hmod]; exact Nat.mod_lt _ (by decide)
  · rw [Nat.testBit_zero, decide_eq_false_iff_not] at hbit0; omega

private theorem split_ite_some {α : Type} {c : Bool} {a b : Option α} {x : α} {P : Prop}
    (h : (if c = true then a else b) = some x)
    (ht : a = some x → P) (hf : b = some x → P) : P := by
  cases c with
  | true => exact ht h
  | false => exact hf h

private theorem decodeInstr_wf_aux
    (opcode funct3 funct7 : UInt32) (rd rs1 rs2 : Nat)
    (immI immS immB immU immJ : UInt32) {ins : Instr}
    (hrd : rd < 32) (hrs1 : rs1 < 32) (hrs2 : rs2 < 32)
    (himmI : immI.toNat < 4096) (himmS : immS.toNat < 4096)
    (himmB : immB.toNat < 8192 ∧ immB.toNat % 2 = 0)
    (himmU : immU.toNat % 4096 = 0)
    (himmJ : immJ.toNat < 2097152 ∧ immJ.toNat % 2 = 0)
    (h : (if opcode == opReg then
            if funct3 == f3AddSub && funct7 == f7Base then some (.add rd rs1 rs2)
            else if funct3 == f3AddSub && funct7 == f7Alt then some (.sub rd rs1 rs2)
            else if funct3 == f3Sll && funct7 == f7Base then some (.sll rd rs1 rs2)
            else if funct3 == f3Slt && funct7 == f7Base then some (.slt rd rs1 rs2)
            else if funct3 == f3Sltu && funct7 == f7Base then some (.sltu rd rs1 rs2)
            else if funct3 == f3Xor && funct7 == f7Base then some (.xor rd rs1 rs2)
            else if funct3 == f3SrlSra && funct7 == f7Base then some (.srl rd rs1 rs2)
            else if funct3 == f3SrlSra && funct7 == f7Alt then some (.sra rd rs1 rs2)
            else if funct3 == f3Or && funct7 == f7Base then some (.or rd rs1 rs2)
            else if funct3 == f3And && funct7 == f7Base then some (.and rd rs1 rs2)
            else none
          else if opcode == opImm then
            if funct3 == f3AddSub then some (.addi rd rs1 immI)
            else if funct3 == f3Sll && funct7 == f7Base then some (.slli rd rs1 rs2)
            else if funct3 == f3Slt then some (.slti rd rs1 immI)
            else if funct3 == f3Sltu then some (.sltiu rd rs1 immI)
            else if funct3 == f3Xor then some (.xori rd rs1 immI)
            else if funct3 == f3SrlSra && funct7 == f7Base then some (.srli rd rs1 rs2)
            else if funct3 == f3SrlSra && funct7 == f7Alt then some (.srai rd rs1 rs2)
            else if funct3 == f3Or then some (.ori rd rs1 immI)
            else if funct3 == f3And then some (.andi rd rs1 immI)
            else none
          else if opcode == opLoad then
            if funct3 == f3Byte then some (.lb rd rs1 immI)
            else if funct3 == f3Half then some (.lh rd rs1 immI)
            else if funct3 == f3Word then some (.lw rd rs1 immI)
            else if funct3 == f3ByteU then some (.lbu rd rs1 immI)
            else if funct3 == f3HalfU then some (.lhu rd rs1 immI)
            else none
          else if opcode == opJalr then
            if funct3 == f3Jalr then some (.jalr rd rs1 immI) else none
          else if opcode == opStore then
            if funct3 == f3Byte then some (.sb rs1 rs2 immS)
            else if funct3 == f3Half then some (.sh rs1 rs2 immS)
            else if funct3 == f3Word then some (.sw rs1 rs2 immS)
            else none
          else if opcode == opBranch then
            if funct3 == f3Beq then some (.beq rs1 rs2 immB)
            else if funct3 == f3Bne then some (.bne rs1 rs2 immB)
            else if funct3 == f3Blt then some (.blt rs1 rs2 immB)
            else if funct3 == f3Bge then some (.bge rs1 rs2 immB)
            else if funct3 == f3Bltu then some (.bltu rs1 rs2 immB)
            else if funct3 == f3Bgeu then some (.bgeu rs1 rs2 immB)
            else none
          else if opcode == opLui then
            some (.lui rd immU)
          else if opcode == opAuipc then
            some (.auipc rd immU)
          else if opcode == opJal then
            some (.jal rd immJ)
          else
            none) = some ins) : ins.wf := by
  repeat (first
    | (apply split_ite_some h <;> (clear h; intro h))
    | (cases h; exact ⟨hrd, hrs1, hrs2⟩)
    | (cases h; exact ⟨hrd, hrs1, himmI⟩)
    | (cases h; exact ⟨hrs1, hrs2, himmS⟩)
    | (cases h; exact ⟨hrs1, hrs2, himmB.1, himmB.2⟩)
    | (cases h; exact ⟨hrd, himmU⟩)
    | (cases h; exact ⟨hrd, himmJ.1, himmJ.2⟩)
    | cases h)

/-- Every instruction returned by `decodeInstr` is canonically well-formed (`ins.wf`). -/
theorem decodeInstr_wf {w : UInt32} {ins : Instr} (h : decodeInstr w = some ins) : ins.wf :=
  decodeInstr_wf_aux _ _ _ _ _ _ _ _ _ _ _
    (u32_and_0x1F_lt (w >>> 7))
    (u32_and_0x1F_lt (w >>> 15))
    (u32_and_0x1F_lt (w >>> 20))
    (u32_and_0xFFF_lt (w >>> 20))
    (decode_immS_lt w)
    (decode_immB_wf w)
    (u32_and_0xFFFFF000_mod w)
    (decode_immJ_wf w) h

/-- Two well-formed instructions with equal 32-bit encodings are identical. -/
theorem instr_eq_of_encode_eq {ins expected : Instr}
    (hw1 : ins.wf) (hw2 : expected.wf) (hEnc : encodeInstr ins = encodeInstr expected) :
    ins = expected := by
  have h1 := decodeInstr_encodeInstr ins hw1
  have h2 := decodeInstr_encodeInstr expected hw2
  rw [hEnc] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Relating `decodeProgram codeBytes = some prog` to byte length and indexed word decoding. -/
theorem decodeProgram_spec :
    ∀ (codeBytes : List UInt8) (prog : List Instr),
      decodeProgram codeBytes = some prog →
      codeBytes.length = prog.length * 4 ∧
      ∀ (idx : Nat) (ins : Instr), prog[idx]? = some ins →
        ins.wf ∧ 4 * idx + 3 < codeBytes.length ∧
        ∀ (h0 : 4 * idx < codeBytes.length) (h1 : 4 * idx + 1 < codeBytes.length)
          (h2 : 4 * idx + 2 < codeBytes.length) (h3 : 4 * idx + 3 < codeBytes.length),
          decodeInstr (bytes4ToWordLE codeBytes[4 * idx] codeBytes[4 * idx + 1]
            codeBytes[4 * idx + 2] codeBytes[4 * idx + 3]) = some ins
  | [], prog, h => by
      simp only [decodeProgram, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun idx ins hi => by simp at hi⟩
  | [b0], _, h => by simp [decodeProgram] at h
  | [b0, b1], _, h => by simp [decodeProgram] at h
  | [b0, b1, b2], _, h => by simp [decodeProgram] at h
  | b0 :: b1 :: b2 :: b3 :: rest, prog, h => by
      simp only [decodeProgram] at h
      cases hd : decodeInstr (bytes4ToWordLE b0 b1 b2 b3) with
      | none => simp [hd] at h
      | some i0 =>
          simp only [hd] at h
          cases hr : decodeProgram rest with
          | none => simp [hr] at h
          | some irest =>
              simp only [hr, Option.some.injEq] at h; subst h
              have ih := decodeProgram_spec rest irest hr
              refine ⟨by simp [ih.1]; omega, fun idx ins hi => ?_⟩
              cases idx with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
                  exact ⟨decodeInstr_wf hd, by simp, fun _ _ _ _ => hd⟩
              | succ idx' =>
                  simp only [List.getElem?_cons_succ] at hi
                  rcases ih.2 idx' ins hi with ⟨hwf, hlt, hdec⟩
                  refine ⟨hwf, by simp; omega, fun _ _ _ _ => ?_⟩
                  have h0 : 4 * (idx' + 1) = 4 * idx' + 4 := by omega
                  have h1 : 4 * (idx' + 1) + 1 = 4 * idx' + 1 + 4 := by omega
                  have h2 : 4 * (idx' + 1) + 2 = 4 * idx' + 2 + 4 := by omega
                  have h3 : 4 * (idx' + 1) + 3 = 4 * idx' + 3 + 4 := by omega
                  simpa [h0, h1, h2, h3] using hdec (by omega) (by omega) (by omega) (by omega)

private theorem u32_add_ofNat_toNat {base : UInt32} {k : Nat}
    (hNoWrap : base.toNat + k < 4294967296) :
    (base + UInt32.ofNat k).toNat = base.toNat + k := by
  rw [UInt32.toNat_add]
  have hk : (UInt32.ofNat k).toNat = k := by
    change k % 4294967296 = k; exact Nat.mod_eq_of_lt (by omega)
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [hk, h232]; exact Nat.mod_eq_of_lt hNoWrap

private theorem u32_ofNat_mul4 (idx : Nat) :
    UInt32.ofNat idx * 4 = UInt32.ofNat (4 * idx) := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_mul]
  change ((idx % 4294967296) * 4) % 4294967296 = (4 * idx) % 4294967296
  rw [Nat.mul_comm, Nat.mul_mod_mod]

/-- Unified fetch-decode-execute step equals `stepInstr` for any decoded instruction in `CodeLoaded`. -/
theorem stepUnified_of_decoded {st : MachineState} {basePc : UInt32}
    {codeBytes : List UInt8} {prog : List Instr} {idx : Nat} {ins : Instr}
    (hCode : CodeLoaded st.mem basePc codeBytes)
    (hDec : decodeProgram codeBytes = some prog)
    (hAlign : basePc.toNat % 4 = 0)
    (hBound : basePc.toNat + codeBytes.length ≤ 4294967296)
    (hIdx : prog[idx]? = some ins)
    (hPc : st.pc = basePc + UInt32.ofNat idx * 4) :
    stepUnified st = stepInstr st ins := by
  have ⟨hLen, hAt⟩ := decodeProgram_spec codeBytes prog hDec
  rcases hAt idx ins hIdx with ⟨_, hlt3, hdecIns⟩
  have hPcEq : st.pc = basePc + UInt32.ofNat (4 * idx) := by rw [hPc, u32_ofNat_mul4]
  have hPcNat : st.pc.toNat = basePc.toNat + 4 * idx := by
    rw [hPcEq]; exact u32_add_ofNat_toNat (by omega)
  have hPcMod : st.pc.toNat % 4 = 0 := by omega
  have hPlus : ∀ d ≤ 3, st.pc + UInt32.ofNat d = basePc + UInt32.ofNat (4 * idx + d) := by
    intro d hd
    apply u32_eq_of_toNat_eq
    rw [u32_add_ofNat_toNat (by omega), u32_add_ofNat_toNat (by omega), hPcNat]; omega
  unfold stepUnified readWordLE
  simp only [hPcMod, beq_self_eq_true, ↓reduceIte]
  rw [show st.pc + 1 = basePc + UInt32.ofNat (4 * idx + 1) from hPlus 1 (by omega),
    show st.pc + 2 = basePc + UInt32.ofNat (4 * idx + 2) from hPlus 2 (by omega),
    show st.pc + 3 = basePc + UInt32.ofNat (4 * idx + 3) from hPlus 3 (by omega),
    hPcEq, hCode (4 * idx) (by omega), hCode (4 * idx + 1) (by omega),
    hCode (4 * idx + 2) (by omega), hCode (4 * idx + 3) (by omega),
    hdecIns (by omega) (by omega) (by omega) (by omega)]

/-- Composable unified-RAM execution staying strictly inside `[basePc, basePc + codeLen)` at every step.
    Handles arbitrary loops and arbitrary recursive function calls cleanly, then converts to
    `runUntilPcUnified` once at the top level. -/
inductive RunInCode (basePc : UInt32) (codeLen : Nat) : Nat → MachineState → MachineState → Prop where
  | zero (st : MachineState) : RunInCode basePc codeLen 0 st st
  | step {n : Nat} {st st' stFinal : MachineState} :
      basePc.toNat ≤ st.pc.toNat →
      st.pc.toNat < basePc.toNat + codeLen →
      stepUnified st = .ok st' →
      (∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeLen → st'.mem a = st.mem a) →
      RunInCode basePc codeLen n st' stFinal →
      RunInCode basePc codeLen (n + 1) st stFinal

theorem runInCode_trans {basePc : UInt32} {codeLen n1 n2 : Nat} {st0 st1 st2 : MachineState}
    (h1 : RunInCode basePc codeLen n1 st0 st1)
    (h2 : RunInCode basePc codeLen n2 st1 st2) :
    RunInCode basePc codeLen (n1 + n2) st0 st2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hlo hhi hst hpres _ ih =>
      rw [Nat.add_assoc, Nat.add_comm 1 n2, ← Nat.add_assoc]
      exact .step hlo hhi hst hpres (ih h2)

theorem runInCode_single {basePc : UInt32} {codeLen : Nat} {st st' : MachineState}
    (hlo : basePc.toNat ≤ st.pc.toNat) (hhi : st.pc.toNat < basePc.toNat + codeLen)
    (hst : stepUnified st = .ok st')
    (hpres : ∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeLen → st'.mem a = st.mem a) :
    RunInCode basePc codeLen 1 st st' :=
  .step hlo hhi hst hpres (.zero st')

theorem runInCode_preserves_code_mem {basePc : UInt32} {codeLen n : Nat} {st0 stFinal : MachineState}
    (hRun : RunInCode basePc codeLen n st0 stFinal) :
    ∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeLen → stFinal.mem a = st0.mem a := by
  induction hRun with
  | zero _ => intro _ _ _; rfl
  | step _ _ _ hpres _ ih => intro a hlo hhi; exact (ih a hlo hhi).trans (hpres a hlo hhi)

private theorem runInCode_selfLoop_mem_regs {basePc trapPc : UInt32} {codeLen n : Nat}
    {st0 stFinal : MachineState}
    (hRun : RunInCode basePc codeLen n st0 stFinal)
    (hAt : st0.pc = trapPc)
    (hStay : ∀ st, st.pc = trapPc →
      (∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeLen → st.mem a = stFinal.mem a) →
      stepUnified st = .ok { st with steps := st.steps + 1 }) :
    stFinal.pc = trapPc ∧ stFinal.mem = st0.mem ∧ stFinal.regs = st0.regs := by
  induction hRun with
  | zero st => exact ⟨hAt, rfl, rfl⟩
  | @step m stA stB stC _ _ hst hpres hRest ih =>
      have hCodeEq : ∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeLen →
          stA.mem a = stC.mem a := fun a hlo hhi =>
        ((runInCode_preserves_code_mem hRest a hlo hhi).trans (hpres a hlo hhi)).symm
      have hSelf := hStay stA hAt hCodeEq
      rw [hSelf] at hst; cases hst
      rcases ih hAt hStay with ⟨hp, hm, hr⟩
      exact ⟨hp, hm, hr⟩

theorem runInCode_to_runUntilPcUnified_selfLoop {basePc trapPc : UInt32} {codeLen n : Nat}
    {st0 stFinal : MachineState}
    (hRun : RunInCode basePc codeLen n st0 stFinal)
    (hEnd : stFinal.pc = trapPc)
    (hStay : ∀ st, st.pc = trapPc →
      (∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeLen → st.mem a = stFinal.mem a) →
      stepUnified st = .ok { st with steps := st.steps + 1 }) :
    ∃ (stStop : MachineState),
      stStop.pc = trapPc ∧
      stStop.mem = stFinal.mem ∧
      stStop.regs = stFinal.regs ∧
      (∀ k, n ≤ k → runUntilPcUnified trapPc k st0 = .ok stStop) := by
  induction hRun with
  | zero st =>
      exact ⟨st, hEnd, rfl, rfl, fun k _ => by unfold runUntilPcUnified; cases k <;> simp [hEnd]⟩
  | @step m stA stB stC hlo hhi hst hpres hRest ih =>
      by_cases hEq : stA.pc = trapPc
      · rcases runInCode_selfLoop_mem_regs (.step hlo hhi hst hpres hRest) hEq hStay with ⟨_, hm, hr⟩
        exact ⟨stA, hEq, hm.symm, hr.symm, fun k _ => by unfold runUntilPcUnified; cases k <;> simp [hEq]⟩
      · rcases ih hEnd hStay with ⟨stStop, hSP, hSM, hSR, hSU⟩
        refine ⟨stStop, hSP, hSM, hSR, fun k hk => ?_⟩
        cases k with
        | zero => omega
        | succ k' =>
            unfold runUntilPcUnified
            simp only [beq_iff_eq, hEq, ↓reduceIte, hst]
            exact hSU k' (by omega)

theorem runInCode_to_runUntilPcUnified {basePc stopPc : UInt32} {codeLen n : Nat}
    {st0 stFinal : MachineState}
    (hRun : RunInCode basePc codeLen n st0 stFinal)
    (hEnd : stFinal.pc = stopPc)
    (hOut : stopPc.toNat < basePc.toNat ∨ basePc.toNat + codeLen ≤ stopPc.toNat) :
    ∀ k, n ≤ k → runUntilPcUnified stopPc k st0 = .ok stFinal := by
  induction hRun with
  | zero st =>
      intro k _
      unfold runUntilPcUnified
      simp [hEnd]
  | @step n' st st' stF hlo hhi hst _ _ ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
          unfold runUntilPcUnified
          have hne : (st.pc == stopPc) = false := by
            apply beq_false_of_ne; intro heq; rw [heq] at hlo hhi; omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hst]
          exact ih hEnd k' (by omega)

/-! ## 2. Memory Regions, Isolation, Stack Words, and Linear Memory Bridge -/

def MemDisjoint (lo1 hi1 lo2 hi2 : Nat) : Prop :=
  ∀ a : Nat, ¬(lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2)

def LinearMemLoaded (mem : Memory) (memBase : UInt32) (linMem : List UInt8) : Prop :=
  ∀ i (hi : i < linMem.length), mem (memBase + UInt32.ofNat i) = linMem[i]

def MemEqOutside (m1 m2 : Memory) (lo hi : Nat) : Prop :=
  ∀ a : UInt32, (a.toNat < lo ∨ hi ≤ a.toNat) → m1 a = m2 a

def MemEqOutside2 (m1 m2 : Memory) (lo1 hi1 lo2 hi2 : Nat) : Prop :=
  ∀ a : UInt32, (a.toNat < lo1 ∨ hi1 ≤ a.toNat) → (a.toNat < lo2 ∨ hi2 ≤ a.toNat) → m1 a = m2 a

theorem memEqOutside2_refl (m : Memory) (lo1 hi1 lo2 hi2 : Nat) :
    MemEqOutside2 m m lo1 hi1 lo2 hi2 := fun _ _ _ => rfl

theorem memEqOutside2_trans {m1 m2 m3 : Memory} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2) (h2 : MemEqOutside2 m2 m3 lo1 hi1 lo2 hi2) :
    MemEqOutside2 m1 m3 lo1 hi1 lo2 hi2 :=
  fun a ha1 ha2 => (h1 a ha1 ha2).trans (h2 a ha1 ha2)

theorem memEqOutside2_of_left {m1 m2 : Memory} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemEqOutside m1 m2 lo1 hi1) : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2 :=
  fun a ha1 _ => h a ha1

theorem memEqOutside2_of_right {m1 m2 : Memory} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemEqOutside m1 m2 lo2 hi2) : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2 :=
  fun a _ ha2 => h a ha2

theorem memEqOutside_mono {m1 m2 : Memory} {lo hi lo' hi' : Nat}
    (h : MemEqOutside m1 m2 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemEqOutside m1 m2 lo' hi' :=
  fun a ha => h a (by omega)

theorem memEqOutside2_mono_left {m1 m2 : Memory} {lo1 hi1 lo1' hi1' lo2 hi2 : Nat}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2) (hlo : lo1' ≤ lo1) (hhi : hi1 ≤ hi1') :
    MemEqOutside2 m1 m2 lo1' hi1' lo2 hi2 :=
  fun a ha1 ha2 => h a (by omega) ha2

theorem codeLoaded_of_memEqOutside {m1 m2 : Memory} {basePc : UInt32} {codeBytes : List UInt8}
    {lo hi : Nat}
    (hCode : CodeLoaded m1 basePc codeBytes)
    (hBound : basePc.toNat + codeBytes.length ≤ 4294967296)
    (hDisj : MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length) lo hi)
    (hEq : MemEqOutside m2 m1 lo hi) :
    CodeLoaded m2 basePc codeBytes := by
  intro i hi'
  have hNat := u32_add_ofNat_toNat (base := basePc) (k := i) (by omega)
  have hOut : (basePc + UInt32.ofNat i).toNat < lo ∨ hi ≤ (basePc + UInt32.ofNat i).toNat := by
    have hnd := hDisj (basePc.toNat + i)
    omega
  rw [hEq _ hOut, hCode i hi']

theorem linearMemLoaded_of_memEqOutside {m1 m2 : Memory} {memBase : UInt32} {linMem : List UInt8}
    {lo hi : Nat}
    (hLin : LinearMemLoaded m1 memBase linMem)
    (hBound : memBase.toNat + linMem.length ≤ 4294967296)
    (hDisj : MemDisjoint memBase.toNat (memBase.toNat + linMem.length) lo hi)
    (hEq : MemEqOutside m2 m1 lo hi) :
    LinearMemLoaded m2 memBase linMem := by
  intro i hi'
  have hNat := u32_add_ofNat_toNat (base := memBase) (k := i) (by omega)
  have hOut : (memBase + UInt32.ofNat i).toNat < lo ∨ hi ≤ (memBase + UInt32.ofNat i).toNat := by
    have hnd := hDisj (memBase.toNat + i)
    omega
  rw [hEq _ hOut, hLin i hi']

theorem readWordLE_of_memEqOutside {m1 m2 : Memory} {addr : UInt32} {lo hi : Nat}
    (hNoWrap : addr.toNat + 4 ≤ 4294967296)
    (hDisj : MemDisjoint addr.toNat (addr.toNat + 4) lo hi)
    (hEq : MemEqOutside m2 m1 lo hi) :
    readWordLE m2 addr = readWordLE m1 addr := by
  have hb : ∀ d < 4, m2 (addr + UInt32.ofNat d) = m1 (addr + UInt32.ofNat d) := by
    intro d hd
    have hNat := u32_add_ofNat_toNat (base := addr) (k := d) (by omega)
    have hnd := hDisj (addr.toNat + d)
    exact hEq _ (by omega)
  unfold readWordLE
  split
  · have h0 := hb 0 (by omega)
    rw [show addr + UInt32.ofNat 0 = addr from UInt32.add_zero addr] at h0
    have h1 : m2 (addr + 1) = m1 (addr + 1) := hb 1 (by omega)
    have h2 : m2 (addr + 2) = m1 (addr + 2) := hb 2 (by omega)
    have h3 : m2 (addr + 3) = m1 (addr + 3) := hb 3 (by omega)
    rw [h0, h1, h2, h3]
  · rfl

theorem writeByte_memEqOutside {mem : Memory} {addr val : UInt32} :
    MemEqOutside (writeByte mem addr val) mem addr.toNat (addr.toNat + 1) := by
  intro a ha
  unfold writeByte
  have hne : (a == addr) = false := by
    apply beq_false_of_ne; intro h; subst h; omega
  simp [hne]

theorem writeHalfLE_memEqOutside {mem mem' : Memory} {addr val : UInt32}
    (hNoWrap : addr.toNat + 2 ≤ 4294967296)
    (h : writeHalfLE mem addr val = some mem') :
    MemEqOutside mem' mem addr.toNat (addr.toNat + 2) := by
  unfold writeHalfLE at h
  split at h
  · cases h
    intro a ha
    have h1 : (addr + 1).toNat = addr.toNat + 1 := u32_add_ofNat_toNat (k := 1) (by omega)
    have hne0 : (a == addr) = false := beq_false_of_ne (fun he => by subst he; omega)
    have hne1 : (a == addr + 1) = false := beq_false_of_ne (fun he => by rw [he] at ha; omega)
    simp [hne0, hne1]
  · cases h

theorem writeWordLE_memEqOutside {mem mem' : Memory} {addr val : UInt32}
    (hNoWrap : addr.toNat + 4 ≤ 4294967296)
    (h : writeWordLE mem addr val = some mem') :
    MemEqOutside mem' mem addr.toNat (addr.toNat + 4) := by
  unfold writeWordLE at h
  split at h
  · cases h
    intro a ha
    have h1 : (addr + 1).toNat = addr.toNat + 1 := u32_add_ofNat_toNat (k := 1) (by omega)
    have h2 : (addr + 2).toNat = addr.toNat + 2 := u32_add_ofNat_toNat (k := 2) (by omega)
    have h3 : (addr + 3).toNat = addr.toNat + 3 := u32_add_ofNat_toNat (k := 3) (by omega)
    have hne0 : (a == addr) = false := beq_false_of_ne (fun he => by subst he; omega)
    have hne1 : (a == addr + 1) = false := beq_false_of_ne (fun he => by rw [he] at ha; omega)
    have hne2 : (a == addr + 2) = false := beq_false_of_ne (fun he => by rw [he] at ha; omega)
    have hne3 : (a == addr + 3) = false := beq_false_of_ne (fun he => by rw [he] at ha; omega)
    simp [hne0, hne1, hne2, hne3]
  · cases h

theorem readWordLE_writeWordLE_self {mem mem' : Memory} {addr val : UInt32}
    (hNoWrap : addr.toNat + 4 ≤ 4294967296)
    (h : writeWordLE mem addr val = some mem') :
    readWordLE mem' addr = some val := by
  unfold writeWordLE at h
  split at h
  · rename_i hAl
    cases h
    have h1 : (addr + 1).toNat = addr.toNat + 1 := u32_add_ofNat_toNat (k := 1) (by omega)
    have h2 : (addr + 2).toNat = addr.toNat + 2 := u32_add_ofNat_toNat (k := 2) (by omega)
    have h3 : (addr + 3).toNat = addr.toNat + 3 := u32_add_ofNat_toNat (k := 3) (by omega)
    have hne10 : (addr + 1 == addr) = false := beq_false_of_ne (fun he => by have := congrArg UInt32.toNat he; omega)
    have hne20 : (addr + 2 == addr) = false := beq_false_of_ne (fun he => by have := congrArg UInt32.toNat he; omega)
    have hne21 : (addr + 2 == addr + 1) = false := beq_false_of_ne (fun he => by have := congrArg UInt32.toNat he; omega)
    have hne30 : (addr + 3 == addr) = false := beq_false_of_ne (fun he => by have := congrArg UInt32.toNat he; omega)
    have hne31 : (addr + 3 == addr + 1) = false := beq_false_of_ne (fun he => by have := congrArg UInt32.toNat he; omega)
    have hne32 : (addr + 3 == addr + 2) = false := beq_false_of_ne (fun he => by have := congrArg UInt32.toNat he; omega)
    unfold readWordLE
    simp only [hAl, ↓reduceIte, beq_self_eq_true, hne10, hne20, hne21, hne30, hne31, hne32, Bool.false_eq_true]
    congr 1
    exact bytes4ToWordLE_wordToBytesLE val
  · cases h

/-- Connecting RV32I linear-memory byte/half/word loads to `MiniIR v2` `memLoadLE`. -/
theorem rv32i_load_matches_memLoadLE {mem : Memory} {memBase off : UInt32}
    {linMem : List UInt8} {w : MemWidth} {signed : Bool} {raw : UInt64}
    (hLin : LinearMemLoaded mem memBase linMem)
    (hBaseAlign : memBase.toNat % 4 = 0)
    (hBaseBound : memBase.toNat + linMem.length ≤ 4294967296)
    (hnd : w ≠ .dword)
    (hLoad : memLoadLE linMem off w = .ok raw) :
    match w, signed with
    | .byte, true  => sext8 (mem (memBase + off)) = rvLoadResult32 .byte true raw
    | .byte, false => (mem (memBase + off)).toUInt32 = rvLoadResult32 .byte false raw
    | .half, true  => ∃ v, readHalfLE mem (memBase + off) = some v ∧ sext16 v = rvLoadResult32 .half true raw
    | .half, false => readHalfLE mem (memBase + off) = some (rvLoadResult32 .half false raw)
    | .word, _     => readWordLE mem (memBase + off) = some (rvLoadResult32 .word signed raw)
    | .dword, _    => True := by
  have hLoad' := hLoad
  unfold memLoadLE at hLoad'; dsimp only at hLoad'
  have hAlign : (off.toNat % w.bytes != 0) = false := by
    cases h1 : (off.toNat % w.bytes != 0) with | true => simp [h1] at hLoad' | false => rfl
  simp only [hAlign, Bool.false_eq_true, ↓reduceIte] at hLoad'
  have hB1 : ¬(w.bytes > linMem.length) := by intro hc; simp [hc] at hLoad'
  have hB2 : ¬(off.toNat > linMem.length - w.bytes) := by intro hc; simp [hc] at hLoad'
  simp only [hB1, hB2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hLoad'
  subst hLoad'
  have hMod : off.toNat % w.bytes = 0 := by simp only [bne_eq_false_iff_eq] at hAlign; exact hAlign
  have hIn : w.bytes ≤ linMem.length ∧ off.toNat ≤ linMem.length - w.bytes := by omega
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have hwPos : 1 ≤ w.bytes := by cases w <;> decide
  have hByteAt : ∀ d < w.bytes, mem (memBase + off + UInt32.ofNat d) = linMem.getD (off.toNat + d) 0 := by
    intro d hd
    have hEqA : memBase + off + UInt32.ofNat d = memBase + UInt32.ofNat (off.toNat + d) := by
      apply u32_eq_of_toNat_eq
      have hmo : (memBase + off).toNat = memBase.toNat + off.toNat := by
        rw [UInt32.toNat_add, h232]; exact Nat.mod_eq_of_lt (by omega)
      rw [u32_add_ofNat_toNat (by omega), u32_add_ofNat_toNat (by omega), hmo]; omega
    rw [hEqA, hLin (off.toNat + d) (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (by omega : off.toNat + d < linMem.length)]
  have hAddrNat : (memBase + off).toNat = memBase.toNat + off.toNat := by
    rw [UInt32.toNat_add, h232]; exact Nat.mod_eq_of_lt (by omega)
  cases w with
  | dword => exact False.elim (hnd rfl)
  | byte =>
      simp only [MemWidth.bytes] at hMod hIn hByteAt ⊢
      have hb0 : mem (memBase + off) = linMem.getD off.toNat 0 := by
        have := hByteAt 0 (by omega); simpa using this
      have hraw : memLoadLE.go linMem 1 off.toNat 0 0 = (linMem.getD off.toNat 0).toUInt64 := by
        unfold memLoadLE.go; simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, Nat.add_zero]
        unfold memLoadLE.go; simp only [show ¬((1 : Nat) < 1) by omega, ↓reduceIte]
        apply u64_ext_lsb; intro i hi
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shiftLeft_bit _ _ i hi]
        have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
        rw [h0]; simp
      have hto8 : (linMem.getD off.toNat 0).toUInt64.toUInt8 = linMem.getD off.toNat 0 := by
        apply UInt8.eq_of_toBitVec_eq; ext i hi
        show (((linMem.getD off.toNat 0).toBitVec.setWidth 64).setWidth 8).getLsbD i = _
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        simp [hi, show i < 64 by omega]
      cases signed <;> simp [rvLoadResult32, hb0, hraw]
  | half =>
      simp only [MemWidth.bytes] at hMod hIn hByteAt ⊢
      have hb0 : mem (memBase + off) = linMem.getD off.toNat 0 := by
        have := hByteAt 0 (by omega); simpa using this
      have hb1 : mem (memBase + off + 1) = linMem.getD (off.toNat + 1) 0 := hByteAt 1 (by omega)
      have hraw : memLoadLE.go linMem 2 off.toNat 0 0 =
          (linMem.getD off.toNat 0).toUInt64 ||| ((linMem.getD (off.toNat + 1) 0).toUInt64 <<< 8) := by
        have ha1 : (0 : Nat) + 1 = 1 := rfl
        have ha2 : (1 : Nat) + 1 = 2 := rfl
        unfold memLoadLE.go; simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, Nat.add_zero, ha1]
        unfold memLoadLE.go; simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, ha2]
        unfold memLoadLE.go; simp only [show ¬((2 : Nat) < 2) by omega, ↓reduceIte]
        have h0s : ((linMem.getD off.toNat 0).toUInt64 <<< UInt64.ofNat 0) = (linMem.getD off.toNat 0).toUInt64 := by
          apply u64_ext_lsb; intro i hi; rw [u64_shiftLeft_bit _ _ i hi]; simp
        simp only [Nat.zero_mul, h0s, UInt64.zero_or]; rfl
      have hVeq : (linMem.getD off.toNat 0).toUInt32 ||| ((linMem.getD (off.toNat + 1) 0).toUInt32 <<< 8) =
          (memLoadLE.go linMem 2 off.toNat 0 0).toUInt32 &&& 0xFFFF := by
        rw [hraw]; apply u32_ext_lsb; intro i hi
        rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and,
          u32_shiftLeft_bit _ _ i hi]
        change _ = ((lo32 _).toBitVec.getLsbD i && (0xFFFF : UInt32).toBitVec.getLsbD i)
        rw [lo32_bit _ i hi, UInt64.toBitVec_or, BitVec.getLsbD_or,
          u64_shiftLeft_bit _ _ i (by omega)]
        have hs8u32 : (8 : UInt32).toNat % 32 = 8 := rfl
        have hs8u64 : (8 : UInt64).toNat % 64 = 8 := rfl
        rw [hs8u32, hs8u64]
        have h8u : ∀ (b : UInt8) (k : Nat), k < 32 → b.toUInt32.toBitVec.getLsbD k = b.toUInt64.toBitVec.getLsbD k := by
          intro b k hk
          show (b.toBitVec.setWidth 32).getLsbD k = (b.toBitVec.setWidth 64).getLsbD k
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
          simp [hk, show k < 64 by omega]
        by_cases h16 : i < 16
        · have hm : ∀ k < 16, (0xFFFF : UInt32).toBitVec.getLsbD k = true := by decide
          rw [hm i h16, Bool.and_true, h8u _ i hi]
          by_cases h8 : 8 ≤ i
          · simp only [h8, ↓reduceIte]; rw [h8u _ (i - 8) (by omega)]
          · simp [h8]
        · have hm : ∀ k < 32, ¬(k < 16) → (0xFFFF : UInt32).toBitVec.getLsbD k = false := by decide
          rw [hm i hi h16, Bool.and_false]
          have hge8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toUInt32.toBitVec.getLsbD k = false := by
            intro b k hk; show (b.toBitVec.setWidth 32).getLsbD k = false
            rw [BitVec.getLsbD_setWidth]; by_cases h32 : k < 32
            · simp only [h32, decide_true, Bool.true_and]; exact BitVec.getLsbD_of_ge b.toBitVec k hk
            · simp [h32]
          simp only [show 8 ≤ i by omega, ↓reduceIte]
          rw [hge8 _ i (by omega), hge8 _ (i - 8) (by omega)]; rfl
      have hReadHalf : readHalfLE mem (memBase + off) = some ((memLoadLE.go linMem 2 off.toNat 0 0).toUInt32 &&& 0xFFFF) := by
        unfold readHalfLE
        simp only [hAddrNat, show (memBase.toNat + off.toNat) % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte]
        rw [hb0, hb1, hVeq]
      cases signed with
      | true =>
          refine ⟨_, hReadHalf, ?_⟩
          simp only [rvLoadResult32]; unfold sext16
          have hMaskIdem : ((memLoadLE.go linMem 2 off.toNat 0 0).toUInt32 &&& 0xFFFF) &&& 0xFFFF =
              (memLoadLE.go linMem 2 off.toNat 0 0).toUInt32 &&& 0xFFFF := by
            apply u32_ext_lsb; intro i _
            simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]
          rw [hMaskIdem]
      | false => simpa [rvLoadResult32, lo32] using hReadHalf
  | word =>
      dsimp only; simp only [MemWidth.bytes] at hMod hIn hByteAt ⊢
      have hb0 : mem (memBase + off) = linMem.getD off.toNat 0 := by
        have := hByteAt 0 (by omega); simpa using this
      have hb1 : mem (memBase + off + 1) = linMem.getD (off.toNat + 1) 0 := hByteAt 1 (by omega)
      have hb2 : mem (memBase + off + 2) = linMem.getD (off.toNat + 2) 0 := hByteAt 2 (by omega)
      have hb3 : mem (memBase + off + 3) = linMem.getD (off.toNat + 3) 0 := hByteAt 3 (by omega)
      have hraw : memLoadLE.go linMem 4 off.toNat 0 0 =
          (linMem.getD off.toNat 0).toUInt64 |||
          ((linMem.getD (off.toNat + 1) 0).toUInt64 <<< 8) |||
          ((linMem.getD (off.toNat + 2) 0).toUInt64 <<< 16) |||
          ((linMem.getD (off.toNat + 3) 0).toUInt64 <<< 24) := by
        have ha1 : (0 : Nat) + 1 = 1 := rfl
        have ha2 : (1 : Nat) + 1 = 2 := rfl
        have ha3 : (2 : Nat) + 1 = 3 := rfl
        have ha4 : (3 : Nat) + 1 = 4 := rfl
        unfold memLoadLE.go; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, Nat.add_zero, ha1]
        unfold memLoadLE.go; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, ha2]
        unfold memLoadLE.go; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, ha3]
        unfold memLoadLE.go; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, ha4]
        unfold memLoadLE.go; simp only [show ¬((4 : Nat) < 4) by omega, ↓reduceIte]
        have h0s : ((linMem.getD off.toNat 0).toUInt64 <<< UInt64.ofNat 0) = (linMem.getD off.toNat 0).toUInt64 := by
          apply u64_ext_lsb; intro i hi; rw [u64_shiftLeft_bit _ _ i hi]; simp
        simp only [Nat.zero_mul, h0s, UInt64.zero_or]; rfl
      have hVeq : bytes4ToWordLE (linMem.getD off.toNat 0) (linMem.getD (off.toNat + 1) 0)
          (linMem.getD (off.toNat + 2) 0) (linMem.getD (off.toNat + 3) 0) =
          lo32 (memLoadLE.go linMem 4 off.toNat 0 0) := by
        rw [hraw]; unfold bytes4ToWordLE
        apply u32_ext_lsb; intro i hi
        rw [lo32_bit _ i hi]
        simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ i hi,
          UInt64.toBitVec_or, u64_shiftLeft_bit _ _ i (by omega)]
        have hs8a : (8 : UInt32).toNat % 32 = 8 := rfl
        have hs16a : (16 : UInt32).toNat % 32 = 16 := rfl
        have hs24a : (24 : UInt32).toNat % 32 = 24 := rfl
        have hs8b : (8 : UInt64).toNat % 64 = 8 := rfl
        have hs16b : (16 : UInt64).toNat % 64 = 16 := rfl
        have hs24b : (24 : UInt64).toNat % 64 = 24 := rfl
        rw [hs8a, hs16a, hs24a, hs8b, hs16b, hs24b]
        have h8u : ∀ (b : UInt8) (k : Nat), k < 32 → b.toUInt32.toBitVec.getLsbD k = b.toUInt64.toBitVec.getLsbD k := by
          intro b k hk
          show (b.toBitVec.setWidth 32).getLsbD k = (b.toBitVec.setWidth 64).getLsbD k
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
          simp [hk, show k < 64 by omega]
        rw [h8u _ i hi]
        by_cases h8 : 8 ≤ i
        · by_cases h16 : 16 ≤ i
          · by_cases h24 : 24 ≤ i
            · simp only [h8, h16, h24, ↓reduceIte]
              rw [h8u _ (i - 8) (by omega), h8u _ (i - 16) (by omega), h8u _ (i - 24) (by omega)]
            · simp only [h8, h16, h24, ↓reduceIte]
              rw [h8u _ (i - 8) (by omega), h8u _ (i - 16) (by omega)]
          · simp only [h8, h16, show ¬(24 ≤ i) by omega, ↓reduceIte]
            rw [h8u _ (i - 8) (by omega)]
        · simp [h8, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
      unfold readWordLE
      simp only [hAddrNat, show (memBase.toNat + off.toNat) % 4 = 0 by omega, beq_self_eq_true, ↓reduceIte]
      rw [hb0, hb1, hb2, hb3, hVeq]; rfl

/-- Connecting RV32I linear-memory byte/half/word stores to `MiniIR v2` `memStoreLE`. -/
theorem rv32i_store_matches_memStoreLE {mem : Memory} {memBase off val : UInt32}
    {linMem linMem' : List UInt8} {w : MemWidth}
    (hLin : LinearMemLoaded mem memBase linMem)
    (hBaseAlign : memBase.toNat % 4 = 0)
    (hBaseBound : memBase.toNat + linMem.length ≤ 4294967296)
    (hnd : w ≠ .dword)
    (hStore : memStoreLE linMem off w val.toUInt64 = .ok linMem') :
    match w with
    | .byte =>
        LinearMemLoaded (writeByte mem (memBase + off) val) memBase linMem' ∧
        MemEqOutside (writeByte mem (memBase + off) val) mem memBase.toNat (memBase.toNat + linMem.length)
    | .half =>
        ∃ mem', writeHalfLE mem (memBase + off) val = some mem' ∧
          LinearMemLoaded mem' memBase linMem' ∧
          MemEqOutside mem' mem memBase.toNat (memBase.toNat + linMem.length)
    | .word =>
        ∃ mem', writeWordLE mem (memBase + off) val = some mem' ∧
          LinearMemLoaded mem' memBase linMem' ∧
          MemEqOutside mem' mem memBase.toNat (memBase.toNat + linMem.length)
    | .dword => True := by
  have hStore' := hStore
  unfold memStoreLE at hStore'; dsimp only at hStore'
  have hAlign : (off.toNat % w.bytes != 0) = false := by
    cases h1 : (off.toNat % w.bytes != 0) with | true => simp [h1] at hStore' | false => rfl
  simp only [hAlign, Bool.false_eq_true, ↓reduceIte] at hStore'
  have hB1 : ¬(w.bytes > linMem.length) := by intro hc; simp [hc] at hStore'
  have hB2 : ¬(off.toNat > linMem.length - w.bytes) := by intro hc; simp [hc] at hStore'
  simp only [hB1, hB2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hStore'
  subst hStore'
  have hMod : off.toNat % w.bytes = 0 := by simp only [bne_eq_false_iff_eq] at hAlign; exact hAlign
  have hIn : w.bytes ≤ linMem.length ∧ off.toNat ≤ linMem.length - w.bytes := by omega
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have hwPos : 1 ≤ w.bytes := by cases w <;> decide
  have hAddrNat : (memBase + off).toNat = memBase.toNat + off.toNat := by
    rw [UInt32.toNat_add, h232]; exact Nat.mod_eq_of_lt (by omega)
  have hByteEq : ∀ k < 4, ((val.toUInt64 >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 =
      ((val >>> UInt32.ofNat (k * 8)) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have h64 : ∀ u : UInt64, u.toUInt8.toBitVec[i] = u.toBitVec.getLsbD i := by
      intro u; change (u.toBitVec.setWidth 8).getLsbD i = _; simp [hi]
    have h32 : ∀ u : UInt32, u.toUInt8.toBitVec[i] = u.toBitVec.getLsbD i := by
      intro u; change (u.toBitVec.setWidth 8).getLsbD i = _; simp [hi]
    rw [h64, h32, UInt64.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u64_shiftRight_bit, u32_shiftRight_bit]
    have hm64 : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by change ((k * 8) % 2^64) % 64 = k * 8; omega
    have hm32 : (UInt32.ofNat (k * 8)).toNat % 32 = k * 8 := by change ((k * 8) % 2^32) % 32 = k * 8; omega
    rw [hm64, hm32]
    have hff : (0xFF : UInt64).toBitVec.getLsbD i = (0xFF : UInt32).toBitVec.getLsbD i := by
      have : ∀ j < 8, (0xFF : UInt64).toBitVec.getLsbD j = true ∧ (0xFF : UInt32).toBitVec.getLsbD j = true := by decide
      rw [(this i hi).1, (this i hi).2]
    rw [hff]; congr 1
  have hByte0 : ((val.toUInt64 >>> UInt64.ofNat (0 * 8)) &&& 0xFF).toUInt8 = (val &&& 0xFF).toUInt8 := by
    rw [hByteEq 0 (by omega)]; rfl
  have hAddrEq : ∀ (i d : Nat), i < linMem.length → d < w.bytes →
      ((memBase + UInt32.ofNat i == memBase + off + UInt32.ofNat d) = decide (i = off.toNat + d)) := by
    intro i d hi hd
    have hL := u32_add_ofNat_toNat (base := memBase) (k := i) (by omega)
    have hR := u32_add_ofNat_toNat (base := memBase + off) (k := d) (by omega)
    by_cases hEq : i = off.toNat + d
    · subst hEq; simp only [decide_true]
      apply beq_iff_eq.mpr; apply u32_eq_of_toNat_eq; omega
    · simp only [hEq, decide_false]
      apply beq_false_of_ne; intro he
      have := congrArg UInt32.toNat he; omega
  cases w with
  | dword => exact False.elim (hnd rfl)
  | byte =>
      simp only [MemWidth.bytes] at hMod hIn hAddrEq ⊢
      have hGo1 : memStoreLE.go val.toUInt64 1 off.toNat 0 linMem =
          linMem.set off.toNat (val &&& 0xFF).toUInt8 := by
        unfold memStoreLE.go; simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, Nat.add_zero]
        unfold memStoreLE.go; simp only [show ¬((1 : Nat) < 1) by omega, ↓reduceIte]
        rw [hByte0]
      rw [hGo1]
      refine ⟨fun i hi => ?_, memEqOutside_mono writeByte_memEqOutside (by omega) (by omega)⟩
      simp only [List.length_set] at hi
      unfold writeByte
      have hcmp := hAddrEq i 0 hi (by omega); simp only [Nat.add_zero] at hcmp
      rw [show (memBase + off + UInt32.ofNat 0) = memBase + off from by simp] at hcmp
      rw [hcmp]
      by_cases he : i = off.toNat
      · subst he; simp [List.getElem_set_self]
      · simp [he, List.getElem_set_ne (Ne.symm he), hLin i hi]
  | half =>
      dsimp only; simp only [MemWidth.bytes] at hMod hIn hAddrEq ⊢
      have hGo2 : memStoreLE.go val.toUInt64 2 off.toNat 0 linMem =
          (linMem.set off.toNat (val &&& 0xFF).toUInt8).set (off.toNat + 1) ((val >>> 8) &&& 0xFF).toUInt8 := by
        have ha1 : (0 : Nat) + 1 = 1 := rfl
        have ha2 : (1 : Nat) + 1 = 2 := rfl
        unfold memStoreLE.go; simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, Nat.add_zero, ha1]
        unfold memStoreLE.go; simp only [show (1 : Nat) < 2 by omega, ↓reduceIte, ha2]
        unfold memStoreLE.go; simp only [show ¬((2 : Nat) < 2) by omega, ↓reduceIte]
        have hb1 := hByteEq 1 (by omega)
        rw [hByte0, hb1]; rfl
      have hWh : ∃ mem', writeHalfLE mem (memBase + off) val = some mem' := by
        unfold writeHalfLE
        simp [hAddrNat, show (memBase.toNat + off.toNat) % 2 = 0 by omega]
      rcases hWh with ⟨mem', hWh⟩
      refine ⟨mem', hWh, ?_, memEqOutside_mono (writeHalfLE_memEqOutside (by omega) hWh) (by omega) (by omega)⟩
      rw [hGo2]
      unfold writeHalfLE at hWh
      simp only [hAddrNat, show (memBase.toNat + off.toNat) % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte,
        Option.some.injEq] at hWh
      subst hWh
      intro i hi; simp only [List.length_set] at hi
      have hc0 := hAddrEq i 0 hi (by omega); simp only [Nat.add_zero] at hc0
      rw [show (memBase + off + UInt32.ofNat 0) = memBase + off from by simp] at hc0
      have hc1 : (memBase + UInt32.ofNat i == memBase + off + 1) = decide (i = off.toNat + 1) := hAddrEq i 1 hi (by omega)
      dsimp only; rw [hc0, hc1]
      by_cases h0 : i = off.toNat
      · subst h0; simp [List.getElem_set_ne (by omega : off.toNat + 1 ≠ off.toNat), List.getElem_set_self]
      · by_cases h1 : i = off.toNat + 1
        · subst h1; simp [List.getElem_set_self]
        · simp [h0, h1, List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0), hLin i hi]
  | word =>
      dsimp only; simp only [MemWidth.bytes] at hMod hIn hAddrEq ⊢
      have hGo4 : memStoreLE.go val.toUInt64 4 off.toNat 0 linMem =
          (((linMem.set off.toNat (val &&& 0xFF).toUInt8).set
            (off.toNat + 1) ((val >>> 8) &&& 0xFF).toUInt8).set
            (off.toNat + 2) ((val >>> 16) &&& 0xFF).toUInt8).set
            (off.toNat + 3) ((val >>> 24) &&& 0xFF).toUInt8 := by
        have ha1 : (0 : Nat) + 1 = 1 := rfl
        have ha2 : (1 : Nat) + 1 = 2 := rfl
        have ha3 : (2 : Nat) + 1 = 3 := rfl
        have ha4 : (3 : Nat) + 1 = 4 := rfl
        unfold memStoreLE.go; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, Nat.add_zero, ha1]
        unfold memStoreLE.go; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, ha2]
        unfold memStoreLE.go; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, ha3]
        unfold memStoreLE.go; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, ha4]
        unfold memStoreLE.go; simp only [show ¬((4 : Nat) < 4) by omega, ↓reduceIte]
        have hb1 := hByteEq 1 (by omega)
        have hb2 := hByteEq 2 (by omega)
        have hb3 := hByteEq 3 (by omega)
        rw [hByte0, hb1, hb2, hb3]; rfl
      have hWw : ∃ mem', writeWordLE mem (memBase + off) val = some mem' := by
        unfold writeWordLE
        simp [hAddrNat, show (memBase.toNat + off.toNat) % 4 = 0 by omega]
      rcases hWw with ⟨mem', hWw⟩
      refine ⟨mem', hWw, ?_, memEqOutside_mono (writeWordLE_memEqOutside (by omega) hWw) (by omega) (by omega)⟩
      rw [hGo4]
      unfold writeWordLE at hWw
      simp only [hAddrNat, show (memBase.toNat + off.toNat) % 4 = 0 by omega, beq_self_eq_true, ↓reduceIte,
        Option.some.injEq] at hWw
      subst hWw
      intro i hi; simp only [List.length_set] at hi
      have hc0 := hAddrEq i 0 hi (by omega); simp only [Nat.add_zero] at hc0
      rw [show (memBase + off + UInt32.ofNat 0) = memBase + off from by simp] at hc0
      have hc1 : (memBase + UInt32.ofNat i == memBase + off + 1) = decide (i = off.toNat + 1) := hAddrEq i 1 hi (by omega)
      have hc2 : (memBase + UInt32.ofNat i == memBase + off + 2) = decide (i = off.toNat + 2) := hAddrEq i 2 hi (by omega)
      have hc3 : (memBase + UInt32.ofNat i == memBase + off + 3) = decide (i = off.toNat + 3) := hAddrEq i 3 hi (by omega)
      dsimp only; rw [hc0, hc1, hc2, hc3]
      by_cases h0 : i = off.toNat
      · subst h0
        simp [List.getElem_set_ne (by omega : off.toNat + 3 ≠ off.toNat),
          List.getElem_set_ne (by omega : off.toNat + 2 ≠ off.toNat),
          List.getElem_set_ne (by omega : off.toNat + 1 ≠ off.toNat), List.getElem_set_self]
      · by_cases h1 : i = off.toNat + 1
        · subst h1
          simp [List.getElem_set_ne (by omega : off.toNat + 3 ≠ off.toNat + 1),
            List.getElem_set_ne (by omega : off.toNat + 2 ≠ off.toNat + 1), List.getElem_set_self]
        · by_cases h2 : i = off.toNat + 2
          · subst h2
            simp [List.getElem_set_ne (by omega : off.toNat + 3 ≠ off.toNat + 2), List.getElem_set_self]
          · by_cases h3 : i = off.toNat + 3
            · subst h3; simp [List.getElem_set_self]
            · simp [h0, h1, h2, h3,
                List.getElem_set_ne (Ne.symm h3), List.getElem_set_ne (Ne.symm h2),
                List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h0), hLin i hi]

/-! ## 3. Arithmetic Helpers, Program/Frame Contexts, and Symbolic Step Simulation -/

private theorem sext12_ofNat_small {k : Nat} (hk : k < 2048) :
    sext12 (UInt32.ofNat k) = UInt32.ofNat k := by
  unfold sext12
  have h1 : (UInt32.ofNat k &&& (0xFFF : UInt32)) = UInt32.ofNat k := by
    apply u32_eq_of_toNat_eq
    have hlt : k < 4096 := by omega
    have h2 : (UInt32.ofNat k &&& UInt32.ofNat (2 ^ 12 - 1)).toNat = (UInt32.ofNat k).toNat % 4096 := by
      change (k % 2 ^ 32 &&& (4095 % 2 ^ 32)) = (k % 2 ^ 32) % 4096
      rw [Nat.mod_eq_of_lt (by omega : 4095 < 2 ^ 32), Nat.and_two_pow_sub_one_eq_mod _ 12]
    change (UInt32.ofNat k &&& UInt32.ofNat (2 ^ 12 - 1)).toNat = _
    rw [h2]
    have hkn : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    rw [hkn, Nat.mod_eq_of_lt hlt]
  have hbit : ((UInt32.ofNat k &&& (0x800 : UInt32)) != 0) = false := by
    apply bne_eq_false_iff_eq.mpr
    apply u32_ext_lsb; intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have hz : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
    rw [hz]
    by_cases h11 : i = 11
    · subst h11
      have htb : (UInt32.ofNat k).toBitVec.getLsbD 11 = false := by
        show (k % 2 ^ 32).testBit 11 = false
        rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
        exact Nat.testBit_lt_two_pow (by omega)
      rw [htb, Bool.false_and]
    · have h800 : ∀ j < 32, j ≠ 11 → (0x800 : UInt32).toBitVec.getLsbD j = false := by decide
      rw [h800 i hi h11, Bool.and_false]
  simp only [h1, hbit, Bool.false_eq_true, ↓reduceIte]

private theorem sext12_of_u32_small {imm : UInt32} (h : imm.toNat < 2048) :
    sext12 imm = imm := by
  have heq : imm = UInt32.ofNat imm.toNat := by
    apply u32_eq_of_toNat_eq; symm; exact Nat.mod_eq_of_lt imm.toBitVec.isLt
  rw [heq]; exact sext12_ofNat_small h

private theorem sext12_neg_frameBytes {fb : Nat} (hlo : 16 ≤ fb) (hhi : fb ≤ 1024) :
    sext12 ((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)) = 0 - UInt32.ofNat fb := by
  have hNegNat : (0 - UInt32.ofNat fb).toNat = 4294967296 - fb := by
    rw [UInt32.toNat_sub]
    have hfb : (UInt32.ofNat fb).toNat = fb := Nat.mod_eq_of_lt (by omega)
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    rw [hfb, h0, h232]; exact Nat.mod_eq_of_lt (by omega)
  have hMaskNat : ((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)).toNat = 4096 - fb := by
    have h1 : ((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)).toNat = (0 - UInt32.ofNat fb).toNat &&& 4095 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod _ 12, hNegNat]
    have : 4294967296 - fb = 1048575 * 4096 + (4096 - fb) := by omega
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hIdem : (((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)) &&& (0xFFF : UInt32)) =
      ((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)) := by
    apply u32_ext_lsb; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]
  have hBit11 : ((((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)) &&& (0x800 : UInt32)) != 0) = true := by
    apply bne_iff_ne.mpr; intro hc
    have h0 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD 11) hc
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and] at h0
    have h800 : (0x800 : UInt32).toBitVec.getLsbD 11 = true := by decide
    have hz : (0 : UInt32).toBitVec.getLsbD 11 = false := rfl
    rw [h800, Bool.and_true, hz] at h0
    have h11 : (((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)).toNat).testBit 11 = false := h0
    have hdiv : (((0 - UInt32.ofNat fb) &&& (0xFFF : UInt32)).toNat / 2048) % 2 = 1 := by
      rw [hMaskNat]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 11 : Nat) = 2048 by decide, hdiv] at h11
    simp at h11
  unfold sext12
  simp only [hIdem, hBit11, ↓reduceIte]
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h12 : i < 12
  · have hm : ∀ k < 12, (0xFFF : UInt32).toBitVec.getLsbD k = true ∧
        (0xFFFFF000 : UInt32).toBitVec.getLsbD k = false := by decide
    rw [(hm i h12).1, (hm i h12).2]; simp
  · have hm : ∀ k < 32, ¬(k < 12) → (0xFFFFF000 : UInt32).toBitVec.getLsbD k = true := by decide
    rw [hm i hi h12, Bool.or_true]
    symm
    show (0 - UInt32.ofNat fb).toNat.testBit i = true
    rw [hNegNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hpow : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have h212 : (2 ^ 12 : Nat) = 4096 := by decide
    have hge2 : 2 ≤ 2 ^ (32 - i) := by
      have : 1 ≤ 32 - i := by omega
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) this)
    have heven : 2 ^ (32 - i) % 2 = 0 := by
      have : 32 - i = (31 - i) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hquot : (4294967296 - fb) / 2 ^ i = 2 ^ (32 - i) - 1 := by
      have hmul : 2 ^ i * (2 ^ (32 - i) - 1) = 4294967296 - 2 ^ i := by
        rw [Nat.mul_sub, Nat.mul_one]
        have h32 : 2 ^ i * 2 ^ (32 - i) = 4294967296 := by
          rw [← Nat.pow_add, show i + (32 - i) = 32 by omega]
        omega
      have hfbLt : fb < 2 ^ i := by omega
      have hlt32 : 2 ^ i ≤ 4294967296 := by
        have : 2 ^ i ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        have h32 : (2 ^ 32 : Nat) = 4294967296 := by decide
        omega
      have hsum : 4294967296 - fb = 2 ^ i * (2 ^ (32 - i) - 1) + (2 ^ i - fb) := by omega
      rw [hsum, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt (by omega : 2 ^ i - fb < 2 ^ i), Nat.add_zero]
    rw [hquot]; omega

private theorem u32_sub_ofNat_toNat {base : UInt32} {k : Nat} (hle : k ≤ base.toNat) :
    (base - UInt32.ofNat k).toNat = base.toNat - k := by
  have hlt : base.toNat < 4294967296 := base.toBitVec.isLt
  have hk : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [UInt32.toNat_sub, hk, h232]
  have : 4294967296 - k + base.toNat = 4294967296 + (base.toNat - k) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem u32_add_neg_eq_sub (a b : UInt32) : a + (0 - b) = a - b := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_sub]
  have h0 : (0 : UInt32).toNat = 0 := rfl
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [h0, h232, Nat.add_zero]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

private theorem u32_sub_add_cancel (a b : UInt32) : (a - b) + b = a := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_add, UInt32.toNat_sub]
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  rw [h232, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : 4294967296 - b.toNat + a.toNat + b.toNat = 4294967296 + a.toNat := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem u32_and_0xFFFFFFFE_of_aligned {a : UInt32} (h : a.toNat % 4 = 0) :
    a &&& (0xFFFFFFFE : UInt32) = a := by
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
  cases i with
  | zero =>
      have h0 : (0xFFFFFFFE : UInt32).toBitVec.getLsbD 0 = false := by decide
      have ha0 : a.toBitVec.getLsbD 0 = false := by
        show a.toNat.testBit 0 = false; rw [Nat.testBit_zero]; simp [show a.toNat % 2 = 0 by omega]
      rw [h0, ha0]; rfl
  | succ k =>
      have hm : ∀ j < 32, 1 ≤ j → (0xFFFFFFFE : UInt32).toBitVec.getLsbD j = true := by decide
      rw [hm (k + 1) hi (by omega), Bool.and_true]

private theorem u32_and_0xFFFFF000_of_mod {imm : UInt32} (h : imm.toNat % 4096 = 0) :
    imm &&& (0xFFFFF000 : UInt32) = imm := by
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h12 : i < 12
  · have hm : ∀ k < 12, (0xFFFFF000 : UInt32).toBitVec.getLsbD k = false := by decide
    have hi0 : imm.toBitVec.getLsbD i = false := by
      show imm.toNat.testBit i = false
      have := Nat.testBit_mod_two_pow imm.toNat 12 i
      have hmod : imm.toNat % 2 ^ 12 = 0 := h
      rw [hmod, Nat.zero_testBit] at this
      simpa [h12] using this.symm
    rw [hm i h12, hi0, Bool.and_false]
  · have hm : ∀ k < 32, ¬(k < 12) → (0xFFFFF000 : UInt32).toBitVec.getLsbD k = true := by decide
    rw [hm i hi h12, Bool.and_true]

private theorem u32_and_31_idem (x : UInt32) : (x &&& 31) &&& 31 = x &&& 31 := by
  apply u32_ext_lsb; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]

private theorem readReg_writeReg_self (st : MachineState) (rd : Reg) (v : UInt32) {pc' : UInt32} {mem' : Memory} {steps' : Nat} (hne : rd ≠ 0) :
    readReg { regs := writeReg st rd v, pc := pc', mem := mem', steps := steps' } rd = v := by
  have hneB : (rd == 0) = false := beq_false_of_ne hne
  simp [readReg, writeReg, hneB]

private theorem readReg_writeReg_ne (st : MachineState) (rd r : Reg) (v : UInt32) {pc' : UInt32} {mem' : Memory} {steps' : Nat} (hne : r ≠ rd) :
    readReg { regs := writeReg st rd v, pc := pc', mem := mem', steps := steps' } r = readReg st r := by
  unfold readReg writeReg
  by_cases h0 : r = 0
  · subst h0; simp
  · have hr0 : (r == 0) = false := beq_false_of_ne h0
    have hrrd : (r == rd) = false := beq_false_of_ne hne
    by_cases hd0 : rd = 0
    · subst hd0; simp [hr0]
    · have hrd0 : (rd == 0) = false := beq_false_of_ne hd0
      simp [hr0, hrd0, hrrd]

private theorem readReg_writeReg_zero (st : MachineState) (r : Reg) (v : UInt32) {pc' : UInt32} {mem' : Memory} {steps' : Nat} :
    readReg { regs := writeReg st 0 v, pc := pc', mem := mem', steps := steps' } r = readReg st r := by
  simp [readReg, writeReg]

private theorem regWritable_props {rd : Nat} {savedRegs : List Nat} {hasMem allowS11 : Bool}
    (hw : regWritable rd savedRegs hasMem allowS11 = true) (hne0 : rd ≠ 0) :
    rd < 32 ∧ rd ≠ regSp ∧ rd ≠ regRa ∧ rd ≠ regGp ∧ rd ≠ regTp ∧
    (hasMem = true → allowS11 = false → rd ≠ regS11) ∧
    (isCalleeSavedReg rd = true → savedRegs.contains rd = true) := by
  unfold regWritable at hw
  have h0 : (rd == regZero) = false := beq_false_of_ne hne0
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hw
  have hSpec : (decide (rd ≥ 32) || (rd == regSp) || (rd == regRa) || (rd == regGp) || (rd == regTp)) = false := by
    cases h1 : (decide (rd ≥ 32) || (rd == regSp) || (rd == regRa) || (rd == regGp) || (rd == regTp)) with
    | true => simp [h1] at hw
    | false => rfl
  simp only [hSpec, Bool.false_eq_true, ↓reduceIte] at hw
  have hS11 : (hasMem && (rd == regS11) && !allowS11) = false := by
    cases h1 : (hasMem && (rd == regS11) && !allowS11) with
    | true => simp [h1] at hw
    | false => rfl
  simp only [hS11, Bool.false_eq_true, ↓reduceIte] at hw
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hSpec
  refine ⟨by omega, hSpec.1.1.1.2, hSpec.1.1.2, hSpec.1.2, hSpec.2, ?_, ?_⟩
  · intro hm ha heq; subst hm; subst ha; subst heq; simp at hS11
  · intro hcs; simp only [hcs, ↓reduceIte] at hw; exact hw

private theorem caller_or_callee_of_nonSpecial {r : Nat}
    (hlt : r < 32) (h0 : r ≠ 0) (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4) :
    isCallerSavedReg r = true ∨ isCalleeSavedReg r = true := by
  unfold isCallerSavedReg isCalleeSavedReg regRa regT0 regT2 regA0 regA7 regT3 regT6 regS0 regS1 regS2 regS11
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

private theorem calleeSaved_ne_special {r : Nat} (h : isCalleeSavedReg r = true) :
    r < 32 ∧ r ≠ 0 ∧ r ≠ regRa ∧ r ≠ regSp ∧ r ≠ regGp ∧ r ≠ regTp ∧ r ≠ regA0 ∧ r ≠ regA1 := by
  unfold isCalleeSavedReg regRa regSp regGp regTp regA0 regA1 regS0 regS1 regS2 regS11 at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private theorem checkSavedRegsValid_mem {savedRegs : List Nat} (h : checkSavedRegsValid savedRegs = true) :
    (∀ r ∈ savedRegs, isCalleeSavedReg r = true) ∧
    (∀ (k1 k2 r1 r2 : Nat), savedRegs[k1]? = some r1 → savedRegs[k2]? = some r2 → r1 = r2 → k1 = k2) := by
  induction savedRegs with
  | nil => exact ⟨(fun _ hm => by cases hm), (fun _ _ _ _ h1 => by simp at h1)⟩
  | cons a rest ih =>
      simp only [checkSavedRegsValid, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases ih h.2 with ⟨hmem, hnodup⟩
      refine ⟨fun r hr => ?_, fun k1 k2 r1 r2 h1 h2 heq => ?_⟩
      · cases hr with
        | head => exact h.1.1
        | tail _ ht => exact hmem r ht
      · cases k1 with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
            cases k2 with
            | zero => rfl
            | succ k2' =>
                simp only [List.getElem?_cons_succ] at h2; subst heq
                have hIn : a ∈ rest := List.mem_of_getElem? h2
                have hc : rest.contains a = true := List.contains_iff_mem.mpr hIn
                rw [hc] at h; simp at h
        | succ k1' =>
            simp only [List.getElem?_cons_succ] at h1
            cases k2 with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2; subst heq
                have hIn : r1 ∈ rest := List.mem_of_getElem? h1
                have hc : rest.contains r1 = true := List.contains_iff_mem.mpr hIn
                rw [hc] at h; simp at h
            | succ k2' =>
                simp only [List.getElem?_cons_succ] at h2
                exact congrArg Nat.succ (hnodup k1' k2' r1 r2 h1 h2 heq)

private theorem findCalleeByEntryAux_spec :
    ∀ (funcs : List Rv32iFuncPlan) (targetIdx base callee : Nat),
      findCalleeByEntryAux funcs targetIdx base = some callee →
      base ≤ callee ∧ ∃ fp, funcs[callee - base]? = some fp ∧ fp.entryIdx = targetIdx
  | [], _, _, _, h => by simp [findCalleeByEntryAux] at h
  | fp :: rest, targetIdx, base, callee, h => by
      simp only [findCalleeByEntryAux] at h
      cases heq : (fp.entryIdx == targetIdx) with
      | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨Nat.le_refl _, fp, by simp, beq_iff_eq.mp heq⟩
      | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          rcases findCalleeByEntryAux_spec rest targetIdx (base + 1) callee h with ⟨hle, fp', hget, hent⟩
          refine ⟨by omega, fp', ?_, hent⟩
          have : callee - base = (callee - (base + 1)) + 1 := by omega
          rw [this]; simpa using hget

private theorem findCalleeByEntry_spec {funcs : List Rv32iFuncPlan} {targetIdx callee : Nat}
    (h : findCalleeByEntry funcs targetIdx = some callee) :
    ∃ fp, funcs[callee]? = some fp ∧ fp.entryIdx = targetIdx := by
  rcases findCalleeByEntryAux_spec funcs targetIdx 0 callee h with ⟨_, fp, hget, hent⟩
  simpa using ⟨fp, hget, hent⟩

/-- Module-level context for a verified Gate 2 RV32I binary loaded in unified von Neumann RAM. -/
structure ProgCtx where
  m          : ModuleV2
  plan       : Rv32iPlan
  codeBytes  : List UInt8
  prog       : List Instr
  basePc     : UInt32
  memBase    : UInt32
  hValMod    : validateModuleV2 m = true
  hFuncLen   : plan.funcs.length = m.functions.length
  hCodeLen   : codeBytes.length ≤ 65536
  hDec       : decodeProgram codeBytes = some prog
  hPlanFuncs : validatePlanFuncs m plan prog = true
  hBaseAlign : basePc.toNat % 4 = 0
  hBaseBound : basePc.toNat + codeBytes.length ≤ 4294967296
  hMemAlign  : memBase.toNat % 4 = 0
  hMemBound  : memBase.toNat + m.memSize ≤ 4294967296
  hCodeMem   : MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
                 memBase.toNat (memBase.toNat + m.memSize)

/-- Byte address of instruction index `idx` in `ctx`. -/
def idxPc (ctx : ProgCtx) (idx : Nat) : UInt32 :=
  ctx.basePc + UInt32.ofNat idx * 4

private theorem progCtx_codeBytes_len (ctx : ProgCtx) :
    ctx.codeBytes.length = ctx.prog.length * 4 :=
  (decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).1

private theorem idxPc_toNat_lt (ctx : ProgCtx) {idx : Nat} (hlt : idx < ctx.prog.length) :
    (idxPc ctx idx).toNat = ctx.basePc.toNat + 4 * idx := by
  have hlen := progCtx_codeBytes_len ctx
  have h1 : idxPc ctx idx = ctx.basePc + UInt32.ofNat (4 * idx) := by
    unfold idxPc; rw [u32_ofNat_mul4]
  rw [h1]
  exact u32_add_ofNat_toNat (by have := ctx.hBaseBound; omega)

private theorem idxPc_add4 (ctx : ProgCtx) (idx : Nat) :
    idxPc ctx idx + 4 = idxPc ctx (idx + 1) := by
  unfold idxPc
  apply u32_eq_of_toNat_eq
  rw [u32_ofNat_mul4, u32_ofNat_mul4, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add]
  have h4 : (4 : UInt32).toNat = 4 := rfl
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [h4, h232]
  change ((ctx.basePc.toNat + (4 * idx) % 4294967296) % 4294967296 + 4) % 4294967296 =
    (ctx.basePc.toNat + (4 * (idx + 1)) % 4294967296) % 4294967296
  have hL : (ctx.basePc.toNat + (4 * idx) % 4294967296 + 4) % 4294967296 =
      (ctx.basePc.toNat + 4 * idx + 4) % 4294967296 := by
    rw [Nat.add_right_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
  have hR : (ctx.basePc.toNat + (4 * (idx + 1)) % 4294967296) % 4294967296 =
      (ctx.basePc.toNat + 4 * (idx + 1)) % 4294967296 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL2 : ((ctx.basePc.toNat + (4 * idx) % 4294967296) % 4294967296 + 4) % 4294967296 =
      (ctx.basePc.toNat + (4 * idx) % 4294967296 + 4) % 4294967296 := Nat.mod_add_mod _ _ _
  rw [hL2, hL, hR, show ctx.basePc.toNat + 4 * idx + 4 = ctx.basePc.toNat + 4 * (idx + 1) by omega]

private theorem idxPc_add_delta (ctx : ProgCtx) {idx target : Nat} {delta : UInt32}
    (h : UInt32.ofNat idx * 4 + delta = UInt32.ofNat target * 4) :
    idxPc ctx idx + delta = idxPc ctx target := by
  unfold idxPc
  rw [← h, UInt32.add_assoc]

private theorem progCtx_func_valid (ctx : ProgCtx) {fi : Nat} {f : FunctionV2} {fplan : Rv32iFuncPlan}
    (hf : ctx.m.functions[fi]? = some f) (hfp : ctx.plan.funcs[fi]? = some fplan) :
    validateFuncPrologue ctx.m ctx.plan f fplan ctx.prog = true ∧
    validateFuncBlocks ctx.m ctx.plan f fplan ctx.prog = true := by
  have hlt : fi < ctx.m.functions.length := (List.getElem?_eq_some_iff.mp hf).1
  have hall := List.all_eq_true.mp ctx.hPlanFuncs fi (List.mem_range.mpr hlt)
  simp only [hf, hfp, Bool.and_eq_true] at hall
  exact hall

/-- Active function-frame context for a single invocation of function `fi`. -/
structure FrameCtx (ctx : ProgCtx) where
  fi          : Nat
  f           : FunctionV2
  fplan       : Rv32iFuncPlan
  initSp      : UInt32
  initRa      : UInt32
  initRegs    : Reg → UInt32
  stackBudget : Nat
  hFunc       : ctx.m.functions[fi]? = some f
  hFplan      : ctx.plan.funcs[fi]? = some fplan
  hPro        : validateFuncPrologue ctx.m ctx.plan f fplan ctx.prog = true
  hBlocks     : validateFuncBlocks ctx.m ctx.plan f fplan ctx.prog = true
  hSpAlign    : initSp.toNat % 16 = 0
  hRaAlign    : initRa.toNat % 4 = 0
  hBudgetLe   : stackBudget ≤ initSp.toNat
  hBudgetMin  : fplan.frameBytes ≤ stackBudget
  hCodeStack  : MemDisjoint ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
                  (initSp.toNat - stackBudget) initSp.toNat
  hMemStack   : MemDisjoint ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
                  (initSp.toNat - stackBudget) initSp.toNat

def frameSp {ctx : ProgCtx} (fc : FrameCtx ctx) : UInt32 :=
  fc.initSp - UInt32.ofNat fc.fplan.frameBytes

private theorem frameCtx_pro_props {ctx : ProgCtx} (fc : FrameCtx ctx) :
    16 ≤ fc.fplan.frameBytes ∧ fc.fplan.frameBytes ≤ 1024 ∧ fc.fplan.frameBytes % 16 = 0 ∧
    checkSavedRegsValid fc.fplan.savedRegs = true ∧
    (ctx.m.memSize > 0 → fc.fplan.savedRegs.contains regS11 = true) ∧
    (fc.fplan.spillSlots + fc.fplan.savedRegs.length + 1) * 4 ≤ fc.fplan.frameBytes ∧
    fc.fplan.blocks.length = fc.f.blocks.length ∧
    (frameSp fc).toNat = fc.initSp.toNat - fc.fplan.frameBytes ∧
    (frameSp fc).toNat % 16 = 0 := by
  have hp := fc.hPro
  unfold validateFuncPrologue at hp; dsimp only at hp
  have h1 : (decide (fc.fplan.frameBytes < 16) || decide (fc.fplan.frameBytes > 1024) ||
      (fc.fplan.frameBytes % 16 != 0)) = false := by
    cases h : (decide (fc.fplan.frameBytes < 16) || decide (fc.fplan.frameBytes > 1024) ||
      (fc.fplan.frameBytes % 16 != 0)) with | true => simp [h] at hp | false => rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hp
  have h2 : checkSavedRegsValid fc.fplan.savedRegs = true := by
    cases h : checkSavedRegsValid fc.fplan.savedRegs with | false => simp [h] at hp | true => rfl
  simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
  have h3 : (decide (ctx.m.memSize > 0) && !fc.fplan.savedRegs.contains regS11) = false := by
    cases h : (decide (ctx.m.memSize > 0) && !fc.fplan.savedRegs.contains regS11) with
    | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        simp [h.1] at hp
        have hc : fc.fplan.savedRegs.contains regS11 = true := List.contains_iff_mem.mpr hp.1
        rw [hc] at h; cases h.2
    | false => rfl
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hp
  have h4 : ¬((fc.fplan.spillSlots + fc.fplan.savedRegs.length + 1) * 4 > fc.fplan.frameBytes) := by
    intro hc; simp [hc] at hp
  simp only [h4, ↓reduceIte] at hp
  have h5 : (fc.fplan.blocks.length != fc.f.blocks.length) = false := by
    cases h : (fc.fplan.blocks.length != fc.f.blocks.length) with | true => simp [h] at hp | false => rfl
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at h1 h5
  have hFsp : (frameSp fc).toNat = fc.initSp.toNat - fc.fplan.frameBytes :=
    u32_sub_ofNat_toNat (by have := fc.hBudgetLe; have := fc.hBudgetMin; omega)
  refine ⟨by omega, by omega, h1.2, h2, ?_, by omega, h5, hFsp,
    by have hSpAl := fc.hSpAlign; have hBudL := fc.hBudgetLe; have hBudM := fc.hBudgetMin; have hMod := h1.2; omega⟩
  intro hm
  cases hc : fc.fplan.savedRegs.contains regS11 with
  | true => rfl
  | false =>
      have hT : (decide (ctx.m.memSize > 0) && !fc.fplan.savedRegs.contains regS11) = true := by
        simp only [decide_eq_true hm, hc, Bool.not_false, Bool.and_self]
      rw [hT] at h3; cases h3

/-- The caller's saved `ra` and `savedRegs` on the current stack frame are intact. -/
def FrameSavedIntact (mem : Memory) (fsp : UInt32) (fplan : Rv32iFuncPlan)
    (initRa : UInt32) (initRegs : Reg → UInt32) : Prop :=
  readWordLE mem (fsp + UInt32.ofNat (fplan.frameBytes - 4)) = some initRa ∧
  ∀ (k r : Nat), fplan.savedRegs[k]? = some r →
    readWordLE mem (fsp + UInt32.ofNat (fplan.frameBytes - 8 - k * 4)) = some (initRegs r)

/-- Every register tracked in `symRegs` is a valid non-special register (`r < 32`, `r ∉ {0,2,3,4}`). -/
def NoSpecialSymRegs (regs : List (Option Nat)) : Prop :=
  regs.length = 32 ∧
  ∀ (r id : Nat), regs[r]? = some (some id) →
    r < 32 ∧ r ≠ regZero ∧ r ≠ regSp ∧ r ≠ regGp ∧ r ≠ regTp

/-- Simulation invariant between symbolic machine state `stSym` and concrete RV32I `MachineState` `st`. -/
structure MachStateRel (ctx : ProgCtx) (fc : FrameCtx ctx)
    (nodes : List Sym32) (ps : List UInt64) (allEffs : List (UInt32 × UInt32))
    (stSym : SymMachState) (st : MachineState) (linMem : List UInt8) (allowS11 : Bool) : Prop where
  hWF       : Sym32ArenaWF nodes
  hNoSpec   : NoSpecialSymRegs stSym.regs
  hSpillsL  : stSym.spills.length = fc.fplan.spillSlots
  hCode     : CodeLoaded st.mem ctx.basePc ctx.codeBytes
  hLin      : LinearMemLoaded st.mem ctx.memBase linMem
  hLinLen   : linMem.length = ctx.m.memSize
  hSp       : readReg st regSp = frameSp fc
  hSaved    : FrameSavedIntact st.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs
  hUnsaved  : ∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false →
                readReg st r = fc.initRegs r
  hRegs     : ∀ (r id : Nat), stSym.regs[r]? = some (some id) →
                id < nodes.length ∧ readReg st r = evalSym32 nodes ctx.memBase ps allEffs id
  hSpills   : ∀ (s id : Nat), stSym.spills[s]? = some (some id) →
                id < nodes.length ∧
                readWordLE st.mem (frameSp fc + UInt32.ofNat (s * 4)) =
                  some (evalSym32 nodes ctx.memBase ps allEffs id)
  hS11      : ctx.m.memSize > 0 → allowS11 = false → readReg st regS11 = ctx.memBase

/-- Per-function RV32I stack frame size (in bytes) extracted from `plan`. -/
def planFrameWeight (plan : Rv32iPlan) (fi : Nat) : Nat :=
  match plan.funcs[fi]? with
  | some fplan => fplan.frameBytes
  | none => 1024

/-- Mutual induction hypothesis for calling any verified function at fuel `≤ maxFuel`. -/
def FuncCorrectAt (ctx : ProgCtx) (maxFuel : Nat) : Prop :=
  ∀ (fuel : Nat), fuel ≤ maxFuel →
  ∀ (fi : Nat) (f : FunctionV2) (fplan : Rv32iFuncPlan) (b0 : BlockV2)
    (args : List UInt64) (linMem0 linMem1 : List UInt8) (retVal : UInt64) (remFuel : Nat)
    (st0 : MachineState) (stackBudget : Nat),
    ctx.m.functions[fi]? = some f →
    ctx.plan.funcs[fi]? = some fplan →
    f.blocks[0]? = some b0 →
    args.length = b0.params.length →
    (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) →
    linMem0.length = ctx.m.memSize →
    evalFuncV2 ctx.m fi args linMem0 fuel = .ok (retVal, linMem1, remFuel) →
    CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
    LinearMemLoaded st0.mem ctx.memBase linMem0 →
    st0.pc = idxPc ctx fplan.entryIdx →
    (readReg st0 regSp).toNat % 16 = 0 →
    (readReg st0 regRa).toNat % 4 = 0 →
    stackBudget ≤ (readReg st0 regSp).toNat →
    evalFuncV2Peak (planFrameWeight ctx.plan) ctx.m fi args linMem0 fuel ≤ stackBudget →
    MemDisjoint ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
    MemDisjoint ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
    (ctx.m.memSize > 0 → readReg st0 regA0 = ctx.memBase) →
    (let flat := flattenU64Args f b0.params args
     let startReg := if ctx.m.memSize > 0 then regA1 else regA0
     ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) →
    ∃ (steps : Nat) (stFinal : MachineState),
      RunInCode ctx.basePc ctx.codeBytes.length steps st0 stFinal ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (f.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded stFinal.mem ctx.memBase linMem1 ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)

/-- Postcondition for an execution reaching a validated inline `jal x0, 0` (`0x0000006F`) trap PC. -/
def TrappedOutcome (ctx : ProgCtx) (fc : FrameCtx ctx) (st0 : MachineState) : Prop :=
  ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
    trapPc.toNat % 4 = 0 ∧
    ctx.basePc.toNat ≤ trapPc.toNat ∧
    trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
    RunInCode ctx.basePc ctx.codeBytes.length steps st0 stFinal ∧
    stFinal.pc = trapPc ∧
    CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
    MemEqOutside2 stFinal.mem st0.mem
      (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
      ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
    readWordLE stFinal.mem trapPc = some 0x0000006F ∧
    decodeInstr 0x0000006F = some (.jal regZero 0) ∧
    stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }

/-- Mutual induction hypothesis for calling any verified function that traps at fuel `≤ maxFuel`. -/
def FuncTrappedAt (ctx : ProgCtx) (maxFuel : Nat) : Prop :=
  ∀ (fuel : Nat), fuel ≤ maxFuel →
  ∀ (fi : Nat) (f : FunctionV2) (fplan : Rv32iFuncPlan) (b0 : BlockV2)
    (args : List UInt64) (linMem0 : List UInt8)
    (st0 : MachineState) (stackBudget : Nat),
    ctx.m.functions[fi]? = some f →
    ctx.plan.funcs[fi]? = some fplan →
    f.blocks[0]? = some b0 →
    args.length = b0.params.length →
    (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) →
    linMem0.length = ctx.m.memSize →
    evalFuncV2 ctx.m fi args linMem0 fuel = .error .trapped →
    CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
    LinearMemLoaded st0.mem ctx.memBase linMem0 →
    st0.pc = idxPc ctx fplan.entryIdx →
    (readReg st0 regSp).toNat % 16 = 0 →
    (readReg st0 regRa).toNat % 4 = 0 →
    stackBudget ≤ (readReg st0 regSp).toNat →
    evalFuncV2Peak (planFrameWeight ctx.plan) ctx.m fi args linMem0 fuel ≤ stackBudget →
    MemDisjoint ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
    MemDisjoint ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
    (ctx.m.memSize > 0 → readReg st0 regA0 = ctx.memBase) →
    (let flat := flattenU64Args f b0.params args
     let startReg := if ctx.m.memSize > 0 then regA1 else regA0
     ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) →
    ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      ctx.basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
      RunInCode ctx.basePc ctx.codeBytes.length steps st0 stFinal ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x0000006F ∧
      decodeInstr 0x0000006F = some (.jal regZero 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }

/-- Helper: `encodeInstr (.jal regZero 0) = 0x0000006F` and its round-trip decode. -/
private theorem jal_zero_0_encoding :
    encodeInstr (.jal regZero 0) = 0x0000006F ∧
    decodeInstr 0x0000006F = some (.jal regZero 0) := by
  constructor <;> decide

/-- Helper: `0x0000006F` is the unique 32-bit word decoding to `Instr.jal regZero 0`. -/
private theorem decodeInstr_jal_zero_0_word (w : UInt32)
    (h : decodeInstr w = some (.jal regZero 0)) : w = 0x0000006F := by
  unfold decodeInstr at h; dsimp only at h
  have hOp : w &&& 0x7F = 0x6F := by
    by_cases hA : (w &&& 0x7F == opReg) = true
    · simp only [hA, ↓reduceIte] at h; repeat (first | cases h | split at h)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hB : (w &&& 0x7F == opImm) = true
      · simp only [hB, ↓reduceIte] at h; repeat (first | cases h | split at h)
      · simp only [hB, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hC : (w &&& 0x7F == opLoad) = true
        · simp only [hC, ↓reduceIte] at h; repeat (first | cases h | split at h)
        · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hD : (w &&& 0x7F == opJalr) = true
          · simp only [hD, ↓reduceIte] at h; repeat (first | cases h | split at h)
          · simp only [hD, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hE : (w &&& 0x7F == opStore) = true
            · simp only [hE, ↓reduceIte] at h; repeat (first | cases h | split at h)
            · simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hF : (w &&& 0x7F == opBranch) = true
              · simp only [hF, ↓reduceIte] at h; repeat (first | cases h | split at h)
              · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hG : (w &&& 0x7F == opLui) = true
                · simp only [hG, ↓reduceIte] at h; cases h
                · simp only [hG, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hH : (w &&& 0x7F == opAuipc) = true
                  · simp only [hH, ↓reduceIte] at h; cases h
                  · simp only [hH, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hJ : (w &&& 0x7F == opJal) = true
                    · exact beq_iff_eq.mp hJ
                    · simp [hJ] at h
  have hOps : (w &&& 0x7F == opReg) = false ∧ (w &&& 0x7F == opImm) = false ∧
      (w &&& 0x7F == opLoad) = false ∧ (w &&& 0x7F == opJalr) = false ∧
      (w &&& 0x7F == opStore) = false ∧ (w &&& 0x7F == opBranch) = false ∧
      (w &&& 0x7F == opLui) = false ∧ (w &&& 0x7F == opAuipc) = false ∧
      (w &&& 0x7F == opJal) = true := by
    rw [hOp]; decide
  rcases hOps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Instr.jal.injEq] at h
  rcases h with ⟨hRd, hImm⟩
  have hRd0 : (w >>> 7) &&& 0x1F = 0 := by
    have hlt : ((w >>> 7) &&& 0x1F).toNat < 4294967296 := ((w >>> 7) &&& 0x1F).toBitVec.isLt
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by show ((w >>> 7) &&& 0x1F).toNat = 0; exact hRd))
  have hBit : ∀ (k : Nat), k < 32 → w.toBitVec.getLsbD k = (0x6F : UInt32).toBitVec.getLsbD k := by
    intro k hk
    by_cases hk7 : k < 7
    · have hb := congrArg (fun x : UInt32 => x.toBitVec.getLsbD k) hOp
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at hb
      have hm : (0x7F : UInt32).toBitVec.getLsbD k = true := (by decide : ∀ j < 7, (0x7F : UInt32).toBitVec.getLsbD j = true) k hk7
      rw [hm, Bool.and_true] at hb; exact hb
    · by_cases hk12 : k < 12
      · have hb := congrArg (fun x : UInt32 => x.toBitVec.getLsbD (k - 7)) hRd0
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftRight_bit] at hb
        have hm : (0x1F : UInt32).toBitVec.getLsbD (k - 7) = true := (by decide : ∀ j < 5, (0x1F : UInt32).toBitVec.getLsbD j = true) (k - 7) (by omega)
        have h7m : (7 : UInt32).toNat % 32 = 7 := rfl
        rw [hm, Bool.and_true, h7m, show k - 7 + 7 = k by omega] at hb
        have h6 : (0x6F : UInt32).toBitVec.getLsbD k = false :=
          (by decide : ∀ j < 32, 7 ≤ j → (0x6F : UInt32).toBitVec.getLsbD j = false) k hk (by omega)
        rw [hb, h6]; simp [UInt32.toBitVec_ofNat]
      · have h6 : (0x6F : UInt32).toBitVec.getLsbD k = false :=
          (by decide : ∀ j < 32, 7 ≤ j → (0x6F : UInt32).toBitVec.getLsbD j = false) k hk (by omega)
        rw [h6]
        have hImmK : ∀ (m : Nat),
            (((((w >>> 31) &&& 0x1) <<< 20) |||
              (((w >>> 12) &&& 0xFF) <<< 12) |||
              (((w >>> 20) &&& 0x1) <<< 11) |||
              (((w >>> 21) &&& 0x3FF) <<< 1)).toBitVec.getLsbD m) = false := by
          intro m; rw [hImm]; simp [UInt32.toBitVec_ofNat]
        have hGet : ∀ (m : Nat), m = 20 ∨ m = 11 ∨ (12 ≤ m ∧ m ≤ 19) ∨ (1 ≤ m ∧ m ≤ 10) →
            w.toBitVec.getLsbD (if m = 20 then 31 else if m = 11 then 20 else if m ≥ 12 then m else m + 20) = false := by
          intro m hm
          have h := hImmK m
          simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_false_iff] at h
          rcases hm with rfl | rfl | ⟨h12, h19⟩ | ⟨h1, h10⟩
          · have := h.1.1.1; simp only [u32_shiftLeft_bit _ _ 20 (by omega), show (20 : UInt32).toNat % 32 = 20 from rfl,
              Nat.le_refl, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftRight_bit] at this
            simpa using this
          · have := h.1.2; simp only [u32_shiftLeft_bit _ _ 11 (by omega), show (11 : UInt32).toNat % 32 = 11 from rfl,
              Nat.le_refl, ↓reduceIte, UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftRight_bit] at this
            simpa using this
          · have := h.1.1.2
            rw [u32_shiftLeft_bit _ _ m (by omega)] at this
            simp only [show (12 : UInt32).toNat % 32 = 12 from rfl, h12, ↓reduceIte,
              UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftRight_bit] at this
            have hff : (0xFF : UInt32).toBitVec.getLsbD (m - 12) = true :=
              (by decide : ∀ j < 8, (0xFF : UInt32).toBitVec.getLsbD j = true) (m - 12) (by omega)
            rw [hff, Bool.and_true, show m - 12 + 12 = m by omega] at this
            simpa [show m ≠ 20 by omega, show m ≠ 11 by omega, h12] using this
          · have := h.2
            rw [u32_shiftLeft_bit _ _ m (by omega)] at this
            simp only [show (1 : UInt32).toNat % 32 = 1 from rfl, h1, ↓reduceIte,
              UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shiftRight_bit] at this
            have h3ff : (0x3FF : UInt32).toBitVec.getLsbD (m - 1) = true :=
              (by decide : ∀ j < 10, (0x3FF : UInt32).toBitVec.getLsbD j = true) (m - 1) (by omega)
            rw [h3ff, Bool.and_true, show (21 : UInt32).toNat % 32 = 21 from rfl, show m - 1 + 21 = m + 20 by omega] at this
            simpa [show m ≠ 20 by omega, show m ≠ 11 by omega, show ¬(m ≥ 12) by omega] using this
        by_cases hk19 : k ≤ 19
        · simpa [show k ≠ 20 by omega, show k ≠ 11 by omega, show k ≥ 12 by omega] using hGet k (Or.inr (Or.inr (Or.inl ⟨by omega, hk19⟩)))
        · by_cases hk20 : k = 20
          · subst hk20; simpa using hGet 11 (Or.inr (Or.inl rfl))
          · by_cases hk30 : k ≤ 30
            · simpa [show k - 20 ≠ 20 by omega, show k - 20 ≠ 11 by omega, show ¬(k - 20 ≥ 12) by omega,
                show k - 20 + 20 = k by omega] using hGet (k - 20) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
            · have hk31 : k = 31 := by omega
              subst hk31; simpa using hGet 20 (Or.inl rfl)
  exact u32_ext_lsb hBit

private theorem machStateRel_ext {ctx : ProgCtx} {fc : FrameCtx ctx}
    {n1 n2 : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8} {allowS11 : Bool}
    (hExt : Sym32ArenaExt n1 n2) (hWF2 : Sym32ArenaWF n2)
    (hRel : MachStateRel ctx fc n1 ps allEffs stSym st linMem allowS11) :
    MachStateRel ctx fc n2 ps allEffs stSym st linMem allowS11 where
  hWF      := hWF2
  hNoSpec  := hRel.hNoSpec
  hSpillsL := hRel.hSpillsL
  hCode    := hRel.hCode
  hLin     := hRel.hLin
  hLinLen  := hRel.hLinLen
  hSp      := hRel.hSp
  hSaved   := hRel.hSaved
  hUnsaved := hRel.hUnsaved
  hRegs    := fun r id hr => by
    rcases hRel.hRegs r id hr with ⟨hlt, hev⟩
    exact ⟨Nat.lt_of_lt_of_le hlt hExt.1, by rw [hev, evalSym32_ext hExt _ _ _ id hlt]⟩
  hSpills  := fun s id hs => by
    rcases hRel.hSpills s id hs with ⟨hlt, hev⟩
    exact ⟨Nat.lt_of_lt_of_le hlt hExt.1, by rw [hev, evalSym32_ext hExt _ _ _ id hlt]⟩
  hS11     := hRel.hS11

private theorem readSymReg_spec {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes n' : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8} {allowS11 : Bool}
    {r id : Nat}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (h : readSymReg nodes stSym r = some (n', id)) :
    Sym32ArenaExt nodes n' ∧ Sym32ArenaWF n' ∧ id < n'.length ∧
    readReg st r = evalSym32 n' ctx.memBase ps allEffs id := by
  unfold readSymReg at h
  cases h0 : (r == regZero) with
  | true =>
      have hr0 : r = 0 := beq_iff_eq.mp h0
      subst hr0
      simp only [h0, ↓reduceIte, Option.some.injEq] at h
      have hn : n' = (c32 nodes 0).1 := (congrArg Prod.fst h).symm
      have hid : id = (c32 nodes 0).2 := (congrArg Prod.snd h).symm
      subst hn; subst hid
      have hc := c32_spec hRel.hWF 0
      exact ⟨hc.1, hc.2.1, hc.2.2.1, by rw [hc.2.2.2.2]; rfl⟩
  | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases hg : stSym.regs[r]? with
      | none => simp [hg] at h
      | some o =>
          cases o with
          | none => simp [hg] at h
          | some v =>
              simp only [hg, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rcases hRel.hRegs r v hg with ⟨hlt, hev⟩
              exact ⟨sym32ArenaExt_refl nodes, hRel.hWF, hlt, hev⟩

private theorem extractMemOffset_spec {nodes n' : List Sym32} {ea off : Nat}
    (hWF : Sym32ArenaWF nodes) (h : extractMemOffset nodes ea = some (n', off)) :
    Sym32ArenaExt nodes n' ∧ Sym32ArenaWF n' ∧ off < n'.length ∧
    ∀ mb ps es, evalSym32 n' mb ps es ea = mb + evalSym32 n' mb ps es off := by
  unfold extractMemOffset at h
  cases hg : nodes[ea]? with
  | none => simp [hg] at h
  | some nd =>
      cases nd with
      | memBase =>
          simp only [hg, Option.some.injEq] at h
          have hn : n' = (c32 nodes 0).1 := (congrArg Prod.fst h).symm
          have hoff : off = (c32 nodes 0).2 := (congrArg Prod.snd h).symm
          subst hn; subst hoff
          have hc := c32_spec hWF 0
          have hea : ea < nodes.length := (List.getElem?_eq_some_iff.mp hg).1
          refine ⟨hc.1, hc.2.1, hc.2.2.1, fun mb ps es => ?_⟩
          rw [hc.2.2.2.2, UInt32.add_zero, evalSym32_ext hc.1 mb ps es ea hea]
          exact evalSym32_memBase hg mb ps es
      | op op l r =>
          cases op with
          | add =>
              simp only [hg] at h
              cases hl : nodes[l]? with
              | none => simp [hl] at h
              | some lnd =>
                  cases lnd with
                  | memBase =>
                      simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hlr := hWF ea .add l r hg
                      have hea : ea < nodes.length := (List.getElem?_eq_some_iff.mp hg).1
                      refine ⟨sym32ArenaExt_refl nodes, hWF, by omega, fun mb ps es => ?_⟩
                      rw [evalSym32_op hWF hg, evalRvAlu, evalSym32_memBase hl]
                  | _ => simp [hl] at h
          | _ => simp [hg] at h
      | _ => simp [hg] at h

private theorem frameSavedIntact_of_memEqOutside {m1 m2 : Memory} {fsp : UInt32}
    {fplan : Rv32iFuncPlan} {initRa : UInt32} {initRegs : Reg → UInt32} {lo hi : Nat}
    (hSaved : FrameSavedIntact m1 fsp fplan initRa initRegs)
    (hFb : 16 ≤ fplan.frameBytes ∧ (fplan.spillSlots + fplan.savedRegs.length + 1) * 4 ≤ fplan.frameBytes)
    (hBound : fsp.toNat + fplan.frameBytes ≤ 4294967296)
    (hDisj : MemDisjoint (fsp.toNat + fplan.frameBytes - 4 - fplan.savedRegs.length * 4)
               (fsp.toNat + fplan.frameBytes) lo hi)
    (hEq : MemEqOutside m2 m1 lo hi) :
    FrameSavedIntact m2 fsp fplan initRa initRegs := by
  constructor
  · have hA : (fsp + UInt32.ofNat (fplan.frameBytes - 4)).toNat = fsp.toNat + (fplan.frameBytes - 4) :=
      u32_add_ofNat_toNat (by omega)
    rw [readWordLE_of_memEqOutside (m1 := m1) (lo := lo) (hi := hi) (by omega)
      (fun a ha => hDisj a (by omega)) hEq]
    exact hSaved.1
  · intro k r hkr
    have hk : k < fplan.savedRegs.length := (List.getElem?_eq_some_iff.mp hkr).1
    have hA : (fsp + UInt32.ofNat (fplan.frameBytes - 8 - k * 4)).toNat =
        fsp.toNat + (fplan.frameBytes - 8 - k * 4) := u32_add_ofNat_toNat (by omega)
    rw [readWordLE_of_memEqOutside (m1 := m1) (lo := lo) (hi := hi) (by omega)
      (fun a ha => hDisj a (by omega)) hEq]
    exact hSaved.2 k r hkr

private theorem machStateRel_writeReg {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8} {allowS11 : Bool}
    {rd v : Nat} {val : UInt32} {pc' : UInt32} {steps' : Nat}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hWr : regWritable rd fc.fplan.savedRegs (decide (ctx.m.memSize > 0)) allowS11 = true)
    (hv : v < nodes.length)
    (hVal : val = evalSym32 nodes ctx.memBase ps allEffs v) :
    MachStateRel ctx fc nodes ps allEffs (writeSymReg stSym rd v)
      { st with regs := writeReg st rd val, pc := pc', steps := steps' } linMem allowS11 := by
  by_cases hrd0 : rd = 0
  · subst hrd0
    have hws : writeSymReg stSym 0 v = stSym := by simp [writeSymReg, regZero]
    rw [hws]
    refine
      { hWF := hRel.hWF, hNoSpec := hRel.hNoSpec, hSpillsL := hRel.hSpillsL,
        hCode := hRel.hCode, hLin := hRel.hLin, hLinLen := hRel.hLinLen,
        hSp := by rw [readReg_writeReg_zero]; exact hRel.hSp,
        hSaved := hRel.hSaved,
        hUnsaved := fun r hcs hnc => by rw [readReg_writeReg_zero]; exact hRel.hUnsaved r hcs hnc,
        hRegs := fun r id hr => by rw [readReg_writeReg_zero]; exact hRel.hRegs r id hr,
        hSpills := hRel.hSpills,
        hS11 := fun hm ha => by rw [readReg_writeReg_zero]; exact hRel.hS11 hm ha }
  · rcases regWritable_props hWr hrd0 with ⟨hrd32, hrdSp, hrdRa, hrdGp, hrdTp, hrdS11, hrdCs⟩
    have hws : writeSymReg stSym rd v = { stSym with regs := stSym.regs.set rd (some v) } := by
      unfold writeSymReg
      have hne : (rd != regZero) = true := bne_iff_ne.mpr hrd0
      have hlt : rd < stSym.regs.length := by rw [hRel.hNoSpec.1]; exact hrd32
      simp [hne, hlt]
    rw [hws]
    refine
      { hWF := hRel.hWF
        hNoSpec := ⟨by simp [hRel.hNoSpec.1], fun r id hr => by
          by_cases hrr : r = rd
          · subst hrr; exact ⟨hrd32, hrd0, hrdSp, hrdGp, hrdTp⟩
          · rw [List.getElem?_set_ne (Ne.symm hrr)] at hr
            exact hRel.hNoSpec.2 r id hr⟩
        hSpillsL := hRel.hSpillsL
        hCode := hRel.hCode
        hLin := hRel.hLin
        hLinLen := hRel.hLinLen
        hSp := by rw [readReg_writeReg_ne _ _ _ _ (Ne.symm hrdSp)]; exact hRel.hSp
        hSaved := hRel.hSaved
        hUnsaved := fun r hcs hnc => by
          have hne : r ≠ rd := fun h => by subst h; rw [hrdCs hcs] at hnc; cases hnc
          rw [readReg_writeReg_ne _ _ _ _ hne]; exact hRel.hUnsaved r hcs hnc
        hRegs := fun r id hr => by
          by_cases hrr : r = rd
          · subst hrr
            rw [List.getElem?_set_self (by rw [hRel.hNoSpec.1]; exact hrd32)] at hr
            cases hr
            exact ⟨hv, by rw [readReg_writeReg_self _ _ _ hrd0]; exact hVal⟩
          · rw [List.getElem?_set_ne (Ne.symm hrr)] at hr
            rw [readReg_writeReg_ne _ _ _ _ hrr]
            exact hRel.hRegs r id hr
        hSpills := hRel.hSpills
        hS11 := fun hm ha => by
          have hne : regS11 ≠ rd := Ne.symm (hrdS11 (decide_eq_true hm) ha)
          rw [readReg_writeReg_ne _ _ _ _ hne]; exact hRel.hS11 hm ha }

private theorem symStepRR_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes n' : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym stSym' : SymMachState} {st : MachineState} {linMem : List UInt8}
    {allowS11 : Bool} {op : RvAluOp} {rd rs1 rs2 : Nat} {pc' : UInt32} {steps' : Nat}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hStep : symStepRR nodes fc.fplan (decide (ctx.m.memSize > 0)) allowS11 op rd rs1 rs2 stSym = some (n', stSym')) :
    Sym32ArenaExt nodes n' ∧ stSym'.effects = stSym.effects ∧
    MachStateRel ctx fc n' ps allEffs stSym'
      { st with regs := writeReg st rd (evalRvAlu op (readReg st rs1) (readReg st rs2)),
                pc := pc', steps := steps' } linMem allowS11 := by
  unfold symStepRR at hStep
  cases hWr : regWritable rd fc.fplan.savedRegs (decide (ctx.m.memSize > 0)) allowS11 with
  | false => simp [hWr] at hStep
  | true =>
      simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hr1 : readSymReg nodes stSym rs1 with
      | none => simp [hr1] at hStep
      | some p1 =>
          rcases p1 with ⟨n1, a⟩; simp only [hr1] at hStep
          rcases readSymReg_spec hRel hr1 with ⟨he1, hwf1, ha1, hva⟩
          have hRel1 := machStateRel_ext he1 hwf1 hRel
          cases hr2 : readSymReg n1 stSym rs2 with
          | none => simp [hr2] at hStep
          | some p2 =>
              rcases p2 with ⟨n2, b⟩; simp only [hr2, Option.some.injEq, Prod.mk.injEq] at hStep
              rcases hStep with ⟨rfl, rfl⟩
              rcases readSymReg_spec hRel1 hr2 with ⟨he2, hwf2, hb2, hvb⟩
              have ha2 : a < n2.length := Nat.lt_of_lt_of_le ha1 he2.1
              have hmk := mkOp32_spec hwf2 ha2 hb2 (op := op)
              have hRel3 := machStateRel_ext (sym32ArenaExt_trans he2 hmk.1) hmk.2.1 hRel1
              refine ⟨sym32ArenaExt_trans he1 (sym32ArenaExt_trans he2 hmk.1), by unfold writeSymReg; split <;> rfl, ?_⟩
              apply machStateRel_writeReg hRel3 hWr hmk.2.2.1
              rw [hmk.2.2.2, hva, hvb, evalSym32_ext he2 _ _ _ a ha1]

private theorem symStepRI_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes n' : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym stSym' : SymMachState} {st : MachineState} {linMem : List UInt8}
    {allowS11 : Bool} {op : RvAluOp} {rd rs1 : Nat} {immVal : UInt32} {pc' : UInt32} {steps' : Nat}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hStep : symStepRI nodes fc.fplan (decide (ctx.m.memSize > 0)) allowS11 op rd rs1 immVal stSym = some (n', stSym')) :
    Sym32ArenaExt nodes n' ∧ stSym'.effects = stSym.effects ∧
    MachStateRel ctx fc n' ps allEffs stSym'
      { st with regs := writeReg st rd (evalRvAlu op (readReg st rs1) immVal),
                pc := pc', steps := steps' } linMem allowS11 := by
  unfold symStepRI at hStep
  cases hWr : regWritable rd fc.fplan.savedRegs (decide (ctx.m.memSize > 0)) allowS11 with
  | false => simp [hWr] at hStep
  | true =>
      simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hr1 : readSymReg nodes stSym rs1 with
      | none => simp [hr1] at hStep
      | some p1 =>
          rcases p1 with ⟨n1, a⟩; simp only [hr1, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          rcases readSymReg_spec hRel hr1 with ⟨he1, hwf1, ha1, hva⟩
          have hc := c32_spec hwf1 immVal
          have ha2 : a < (c32 n1 immVal).1.length := Nat.lt_of_lt_of_le ha1 hc.1.1
          have hmk := mkOp32_spec hc.2.1 ha2 hc.2.2.1 (op := op)
          have hExtAll := sym32ArenaExt_trans he1 (sym32ArenaExt_trans hc.1 hmk.1)
          have hRel3 := machStateRel_ext hExtAll hmk.2.1 hRel
          refine ⟨hExtAll, by unfold writeSymReg; split <;> rfl, ?_⟩
          apply machStateRel_writeReg hRel3 hWr hmk.2.2.1
          rw [hmk.2.2.2, hva, evalSym32_ext hc.1 _ _ _ a ha1, hc.2.2.2.2]

private theorem readAbiCallArgsAux_spec {ctx : ProgCtx} {fc : FrameCtx ctx}
    {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8} {allowS11 : Bool}
    {startReg : Nat} :
    ∀ (rem k : Nat) (nodes n' : List Sym32) (acc res : List Nat),
      MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11 →
      readAbiCallArgsAux nodes stSym startReg rem k acc = some (n', res) →
      Sym32ArenaExt nodes n' ∧ Sym32ArenaWF n' ∧
      ∃ tail, res = acc ++ tail ∧ tail.length = rem ∧
        ∀ (j id : Nat), tail[j]? = some id →
          id < n'.length ∧ readReg st (startReg + k + j) = evalSym32 n' ctx.memBase ps allEffs id
  | 0, _, nodes, n', acc, res, hRel, h => by
      simp only [readAbiCallArgsAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨sym32ArenaExt_refl nodes, hRel.hWF, [], by simp, rfl, fun _ _ hj => by simp at hj⟩
  | rem + 1, k, nodes, n', acc, res, hRel, h => by
      simp only [readAbiCallArgsAux] at h
      cases hr : readSymReg nodes stSym (startReg + k) with
      | none => simp [hr] at h
      | some p1 =>
          rcases p1 with ⟨n1, s⟩; simp only [hr] at h
          rcases readSymReg_spec hRel hr with ⟨he1, hwf1, hs1, hvs⟩
          have hRel1 := machStateRel_ext he1 hwf1 hRel
          rcases readAbiCallArgsAux_spec rem (k + 1) n1 n' (acc ++ [s]) res hRel1 h with
            ⟨he2, hwf2, tail, hres, hlen, htail⟩
          refine ⟨sym32ArenaExt_trans he1 he2, hwf2, s :: tail, by simp [hres], by simp [hlen], ?_⟩
          intro j id hj
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
              exact ⟨Nat.lt_of_lt_of_le hs1 he2.1,
                by simpa using hvs.trans (evalSym32_ext he2 ctx.memBase ps allEffs s hs1).symm⟩
          | succ j' =>
              simp only [List.getElem?_cons_succ] at hj
              have hidx : startReg + k + (j' + 1) = startReg + (k + 1) + j' := by omega
              rw [hidx]; exact htail j' id hj

/-- Well-formedness of symbolic IDs stored in `SymMachState` with respect to `nodes`. -/
private def SymMachStateWF (nodes : List Sym32) (st : SymMachState) : Prop :=
  Sym32ArenaWF nodes ∧
  (∀ (r id : Nat), st.regs[r]? = some (some id) → id < nodes.length) ∧
  (∀ (s id : Nat), st.spills[s]? = some (some id) → id < nodes.length)

private theorem symMachStateWF_of_rel {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8} {allowS11 : Bool}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11) :
    SymMachStateWF nodes stSym :=
  ⟨hRel.hWF, fun r id hr => (hRel.hRegs r id hr).1, fun s id hs => (hRel.hSpills s id hs).1⟩

private theorem symMachStateWF_ext {n1 n2 : List Sym32} {st : SymMachState}
    (hExt : Sym32ArenaExt n1 n2) (hWF2 : Sym32ArenaWF n2) (h : SymMachStateWF n1 st) :
    SymMachStateWF n2 st :=
  ⟨hWF2,
   fun r id hr => Nat.lt_of_lt_of_le (h.2.1 r id hr) hExt.1,
   fun s id hs => Nat.lt_of_lt_of_le (h.2.2 s id hs) hExt.1⟩

private theorem symMachStateWF_writeReg {nodes : List Sym32} {st : SymMachState} {rd v : Nat}
    (h : SymMachStateWF nodes st) (hv : v < nodes.length) :
    SymMachStateWF nodes (writeSymReg st rd v) := by
  unfold writeSymReg
  split
  · refine ⟨h.1, fun r id hr => ?_, h.2.2⟩
    by_cases hrr : r = rd
    · subst hrr
      have hlt : r < st.regs.length := by
        have := (List.getElem?_eq_some_iff.mp hr).1; simpa using this
      rw [List.getElem?_set_self hlt] at hr; cases hr; exact hv
    · rw [List.getElem?_set_ne (Ne.symm hrr)] at hr; exact h.2.1 r id hr
  · exact h

private theorem readSymReg_wf {nodes n' : List Sym32} {st : SymMachState} {r id : Nat}
    (h : SymMachStateWF nodes st) (hr : readSymReg nodes st r = some (n', id)) :
    Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st ∧ id < n'.length := by
  unfold readSymReg at hr
  cases h0 : (r == regZero) with
  | true =>
      simp only [h0, ↓reduceIte, Option.some.injEq] at hr
      have hn : n' = (c32 nodes 0).1 := (congrArg Prod.fst hr).symm
      have hid : id = (c32 nodes 0).2 := (congrArg Prod.snd hr).symm
      subst hn; subst hid
      have hc := c32_spec h.1 0
      exact ⟨hc.1, symMachStateWF_ext hc.1 hc.2.1 h, hc.2.2.1⟩
  | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr
      cases hg : st.regs[r]? with
      | none => simp [hg] at hr
      | some o =>
          cases o with
          | none => simp [hg] at hr
          | some v =>
              simp only [hg, Option.some.injEq, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, rfl⟩
              exact ⟨sym32ArenaExt_refl nodes, h, h.2.1 r v hg⟩

private theorem readAbiCallArgsAux_wf {st : SymMachState} {startReg : Nat} :
    ∀ (rem k : Nat) (nodes n' : List Sym32) (acc res : List Nat),
      SymMachStateWF nodes st →
      readAbiCallArgsAux nodes st startReg rem k acc = some (n', res) →
      Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st
  | 0, _, nodes, n', _, _, h, hr => by
      simp only [readAbiCallArgsAux, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩; exact ⟨sym32ArenaExt_refl nodes, h⟩
  | rem + 1, k, nodes, n', acc, res, h, hr => by
      simp only [readAbiCallArgsAux] at hr
      cases h1 : readSymReg nodes st (startReg + k) with
      | none => simp [h1] at hr
      | some p1 =>
          rcases p1 with ⟨n1, s⟩; simp only [h1] at hr
          rcases readSymReg_wf h h1 with ⟨he1, hwf1, _⟩
          rcases readAbiCallArgsAux_wf rem (k + 1) n1 n' (acc ++ [s]) res hwf1 hr with ⟨he2, hwf2⟩
          exact ⟨sym32ArenaExt_trans he1 he2, hwf2⟩

private theorem clobberCallerSaved_getElem? (regs : List (Option Nat)) (r : Nat) :
    (clobberCallerSaved regs)[r]? =
      if r < regs.length then some (if isCallerSavedReg r then none else regs.getD r none) else none := by
  unfold clobberCallerSaved
  by_cases hr : r < regs.length
  · simp [hr]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hr]

private theorem symStepInstr_wf_ext {m : ModuleV2} {plan : Rv32iPlan} {fplan : Rv32iFuncPlan}
    {progLen pcIdx : Nat} {ins : Instr} {allowEffects allowS11 : Bool}
    {nodes n' : List Sym32} {st st' : SymMachState}
    (hWF : SymMachStateWF nodes st)
    (h : symStepInstr nodes m plan fplan progLen pcIdx ins allowEffects allowS11 st = some (n', st')) :
    Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st' ∧
    ∃ addEffs, st'.effects = st.effects ++ addEffs ∧ (allowEffects = false → addEffs = []) := by
  have hRR : ∀ op rd rs1 rs2,
      symStepRR nodes fplan (decide (m.memSize > 0)) allowS11 op rd rs1 rs2 st = some (n', st') →
      Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st' ∧
      ∃ addEffs, st'.effects = st.effects ++ addEffs ∧ (allowEffects = false → addEffs = []) := by
    intro op rd rs1 rs2 hs
    unfold symStepRR at hs
    cases hw : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) allowS11 with
    | false => simp [hw] at hs
    | true =>
        simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
        cases h1 : readSymReg nodes st rs1 with
        | none => simp [h1] at hs
        | some p1 =>
            rcases p1 with ⟨n1, a⟩; simp only [h1] at hs
            rcases readSymReg_wf hWF h1 with ⟨he1, hwf1, ha1⟩
            cases h2 : readSymReg n1 st rs2 with
            | none => simp [h2] at hs
            | some p2 =>
                rcases p2 with ⟨n2, b⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                rcases readSymReg_wf hwf1 h2 with ⟨he2, hwf2, hb2⟩
                have hmk := mkOp32_spec hwf2.1 (Nat.lt_of_lt_of_le ha1 he2.1) hb2 (op := op)
                exact ⟨sym32ArenaExt_trans he1 (sym32ArenaExt_trans he2 hmk.1),
                  symMachStateWF_writeReg (symMachStateWF_ext hmk.1 hmk.2.1 hwf2) hmk.2.2.1,
                  [], by unfold writeSymReg; split <;> simp, fun _ => rfl⟩
  have hRI : ∀ op rd rs1 immVal,
      symStepRI nodes fplan (decide (m.memSize > 0)) allowS11 op rd rs1 immVal st = some (n', st') →
      Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st' ∧
      ∃ addEffs, st'.effects = st.effects ++ addEffs ∧ (allowEffects = false → addEffs = []) := by
    intro op rd rs1 immVal hs
    unfold symStepRI at hs
    cases hw : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) allowS11 with
    | false => simp [hw] at hs
    | true =>
        simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
        cases h1 : readSymReg nodes st rs1 with
        | none => simp [h1] at hs
        | some p1 =>
            rcases p1 with ⟨n1, a⟩; simp only [h1, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            rcases readSymReg_wf hWF h1 with ⟨he1, hwf1, ha1⟩
            have hc := c32_spec hwf1.1 immVal
            have hmk := mkOp32_spec hc.2.1 (Nat.lt_of_lt_of_le ha1 hc.1.1) hc.2.2.1 (op := op)
            have heAll := sym32ArenaExt_trans he1 (sym32ArenaExt_trans hc.1 hmk.1)
            exact ⟨heAll, symMachStateWF_writeReg (symMachStateWF_ext heAll hmk.2.1 hWF) hmk.2.2.1,
              [], by unfold writeSymReg; split <;> simp, fun _ => rfl⟩
  have hLoad : ∀ w sgn rd rs1 imm12,
      symStepMemLoad nodes fplan (decide (m.memSize > 0)) allowEffects allowS11 w sgn rd rs1 imm12 st = some (n', st') →
      Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st' ∧
      ∃ addEffs, st'.effects = st.effects ++ addEffs ∧ (allowEffects = false → addEffs = []) := by
    intro w sgn rd rs1 imm12 hs
    unfold symStepMemLoad at hs
    cases hae : allowEffects with
    | false => simp [hae] at hs
    | true =>
        simp only [hae, Bool.not_true, Bool.false_or] at hs
        cases hc1 : (!(decide (m.memSize > 0)) || !regWritable rd fplan.savedRegs (decide (m.memSize > 0)) allowS11) with
        | true => simp [hc1] at hs
        | false =>
            simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hs
            cases h1 : readSymReg nodes st rs1 with
            | none => simp [h1] at hs
            | some p1 =>
                rcases p1 with ⟨n1, base⟩; simp only [h1] at hs
                rcases readSymReg_wf hWF h1 with ⟨he1, hwf1, hb1⟩
                have hc := c32_spec hwf1.1 (sext12 imm12)
                have hmk := mkOp32_spec hc.2.1 (Nat.lt_of_lt_of_le hb1 hc.1.1) hc.2.2.1 (op := .add)
                cases hex : extractMemOffset
                    (mkOp32 (c32 n1 (sext12 imm12)).1 .add base (c32 n1 (sext12 imm12)).2).1
                    (mkOp32 (c32 n1 (sext12 imm12)).1 .add base (c32 n1 (sext12 imm12)).2).2 with
                | none => simp [hex] at hs
                | some p4 =>
                    rcases p4 with ⟨n4, off⟩; simp only [hex, Option.some.injEq, Prod.mk.injEq] at hs
                    rcases hs with ⟨rfl, rfl⟩
                    rcases extractMemOffset_spec hmk.2.1 hex with ⟨he4, hwf4, _, _⟩
                    have hi := arenaIntern32_spec hwf4 (nd := .effLo st.effects.length) trivial
                    have heAll := sym32ArenaExt_trans he1
                      (sym32ArenaExt_trans hc.1 (sym32ArenaExt_trans hmk.1 (sym32ArenaExt_trans he4 hi.1)))
                    have hwf5 : SymMachStateWF (arenaIntern32 n4 (.effLo st.effects.length)).1
                        { st with effects := st.effects ++ [.load32 w sgn off] } :=
                      ⟨hi.2.1, (symMachStateWF_ext heAll hi.2.1 hWF).2.1, (symMachStateWF_ext heAll hi.2.1 hWF).2.2⟩
                    exact ⟨heAll, symMachStateWF_writeReg hwf5 hi.2.2.1,
                      [.load32 w sgn off], by unfold writeSymReg; split <;> rfl, fun hf => by cases hf⟩
  have hStore : ∀ w rs1 rs2 imm12,
      symStepMemStore nodes (decide (m.memSize > 0)) allowEffects w rs1 rs2 imm12 st = some (n', st') →
      Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st' ∧
      ∃ addEffs, st'.effects = st.effects ++ addEffs ∧ (allowEffects = false → addEffs = []) := by
    intro w rs1 rs2 imm12 hs
    unfold symStepMemStore at hs
    cases hae : allowEffects with
    | false => simp [hae] at hs
    | true =>
        simp only [hae, Bool.not_true, Bool.false_or] at hs
        cases hm : decide (m.memSize > 0) with
        | false => simp [hm] at hs
        | true =>
            simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
            cases h1 : readSymReg nodes st rs1 with
            | none => simp [h1] at hs
            | some p1 =>
                rcases p1 with ⟨n1, base⟩; simp only [h1] at hs
                rcases readSymReg_wf hWF h1 with ⟨he1, hwf1, hb1⟩
                cases h2 : readSymReg n1 st rs2 with
                | none => simp [h2] at hs
                | some p2 =>
                    rcases p2 with ⟨n2, val⟩; simp only [h2] at hs
                    rcases readSymReg_wf hwf1 h2 with ⟨he2, hwf2, _⟩
                    have hc := c32_spec hwf2.1 (sext12 imm12)
                    have hmk := mkOp32_spec hc.2.1
                      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 he2.1) hc.1.1) hc.2.2.1 (op := .add)
                    cases hex : extractMemOffset (mkOp32 (c32 n2 (sext12 imm12)).1 .add base (c32 n2 (sext12 imm12)).2).1
                        (mkOp32 (c32 n2 (sext12 imm12)).1 .add base (c32 n2 (sext12 imm12)).2).2 with
                    | none => simp [hex] at hs
                    | some p5 =>
                        rcases p5 with ⟨n5, off⟩; simp only [hex, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        rcases extractMemOffset_spec hmk.2.1 hex with ⟨he5, hwf5, _, _⟩
                        have heAll := sym32ArenaExt_trans he1
                          (sym32ArenaExt_trans he2 (sym32ArenaExt_trans hc.1 (sym32ArenaExt_trans hmk.1 he5)))
                        have hwf' := symMachStateWF_ext heAll hwf5 hWF
                        exact ⟨heAll, ⟨hwf'.1, hwf'.2.1, hwf'.2.2⟩,
                          [.store32 w off val], rfl, fun hf => by cases hf⟩
  cases ins with
  | add rd rs1 rs2   => exact hRR .add rd rs1 rs2 h
  | sub rd rs1 rs2   => exact hRR .sub rd rs1 rs2 h
  | sll rd rs1 rs2   => exact hRR .sll rd rs1 rs2 h
  | slt rd rs1 rs2   => exact hRR .slt rd rs1 rs2 h
  | sltu rd rs1 rs2  => exact hRR .sltu rd rs1 rs2 h
  | xor rd rs1 rs2   => exact hRR .xor rd rs1 rs2 h
  | srl rd rs1 rs2   => exact hRR .srl rd rs1 rs2 h
  | sra rd rs1 rs2   => exact hRR .sra rd rs1 rs2 h
  | or rd rs1 rs2    => exact hRR .or rd rs1 rs2 h
  | and rd rs1 rs2   => exact hRR .and rd rs1 rs2 h
  | addi rd rs1 imm  => exact hRI .add rd rs1 (sext12 imm) h
  | slti rd rs1 imm  => exact hRI .slt rd rs1 (sext12 imm) h
  | sltiu rd rs1 imm => exact hRI .sltu rd rs1 (sext12 imm) h
  | xori rd rs1 imm  => exact hRI .xor rd rs1 (sext12 imm) h
  | ori rd rs1 imm   => exact hRI .or rd rs1 (sext12 imm) h
  | andi rd rs1 imm  => exact hRI .and rd rs1 (sext12 imm) h
  | slli rd rs1 sh   => exact hRI .sll rd rs1 (UInt32.ofNat sh &&& 31) h
  | srli rd rs1 sh   => exact hRI .srl rd rs1 (UInt32.ofNat sh &&& 31) h
  | srai rd rs1 sh   => exact hRI .sra rd rs1 (UInt32.ofNat sh &&& 31) h
  | lui rd imm =>
      simp only [symStepInstr] at h
      cases hw : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) allowS11 with
      | false => simp [hw] at h
      | true =>
          simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hc := c32_spec hWF.1 (imm &&& 0xFFFFF000)
          exact ⟨hc.1, symMachStateWF_writeReg (symMachStateWF_ext hc.1 hc.2.1 hWF) hc.2.2.1,
            [], by unfold writeSymReg; split <;> simp, fun _ => rfl⟩
  | lb rd rs1 imm  => exact hLoad .byte true rd rs1 imm h
  | lbu rd rs1 imm => exact hLoad .byte false rd rs1 imm h
  | lh rd rs1 imm  => exact hLoad .half true rd rs1 imm h
  | lhu rd rs1 imm => exact hLoad .half false rd rs1 imm h
  | lw rd rs1 imm =>
      simp only [symStepInstr, symStepLw] at h
      cases hw : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) allowS11 with
      | false => simp [hw] at h
      | true =>
          simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hsp : (rs1 == regSp) with
          | false =>
              simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
              exact hLoad .word false rd rs1 imm h
          | true =>
              simp only [hsp, ↓reduceIte] at h
              cases hbd : (decide (imm.toNat ≥ 2048) || (imm.toNat % 4 != 0)) with
              | true => simp [hbd] at h
              | false =>
                  simp only [hbd, Bool.false_eq_true, ↓reduceIte] at h
                  cases hg : st.spills[imm.toNat / 4]? with
                  | none => simp [hg] at h
                  | some o =>
                      cases o with
                      | none => simp [hg] at h
                      | some v =>
                          simp only [hg, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact ⟨sym32ArenaExt_refl nodes, symMachStateWF_writeReg hWF (hWF.2.2 _ _ hg),
                            [], by unfold writeSymReg; split <;> simp, fun _ => rfl⟩
  | sb rs1 rs2 imm => exact hStore .byte rs1 rs2 imm h
  | sh rs1 rs2 imm => exact hStore .half rs1 rs2 imm h
  | sw rs1 rs2 imm =>
      simp only [symStepInstr, symStepSw] at h
      cases hsp : (rs1 == regSp) with
      | false =>
          simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
          exact hStore .word rs1 rs2 imm h
      | true =>
          simp only [hsp, ↓reduceIte] at h
          cases h1 : readSymReg nodes st rs2 with
          | none => simp [h1] at h
          | some p1 =>
              rcases p1 with ⟨n1, val⟩; simp only [h1] at h
              rcases readSymReg_wf hWF h1 with ⟨he1, hwf1, hval⟩
              cases hbd : (decide (imm.toNat ≥ 2048) || (imm.toNat % 4 != 0)) with
              | true => simp [hbd] at h
              | false =>
                  simp only [hbd, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hsl : imm.toNat / 4 ≥ st.spills.length
                  · simp [hsl] at h
                  · simp only [hsl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    refine ⟨he1, ⟨hwf1.1, hwf1.2.1, fun s id hs => ?_⟩, [], by simp, fun _ => rfl⟩
                    by_cases hss : s = imm.toNat / 4
                    · subst hss
                      rw [List.getElem?_set_self (by omega)] at hs; cases hs; exact hval
                    · rw [List.getElem?_set_ne (Ne.symm hss)] at hs; exact hwf1.2.2 s id hs
  | jal rd imm21 =>
      simp only [symStepInstr, symStepCall] at h
      cases hae : allowEffects with
      | false => simp [hae] at h
      | true =>
          simp only [hae, Bool.not_true, Bool.false_or] at h
          cases hra : (rd != regRa) with
          | true => simp [hra] at h
          | false =>
              simp only [hra, Bool.false_eq_true, ↓reduceIte] at h
              have hAl : ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat % 4 != 0) = false := by
                cases hal : ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat % 4 != 0) with
                | true => simp only [hal, ↓reduceIte] at h; cases h
                | false => rfl
              simp only [hAl, Bool.false_eq_true, ↓reduceIte] at h
              have hGe : ¬((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4 ≥ progLen) := by
                intro hge; simp only [hge, ↓reduceIte] at h; cases h
              simp only [hGe, ↓reduceIte] at h
              cases hfc : findCalleeByEntry plan.funcs ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4) with
              | none => simp only [hfc] at h; cases h
              | some callee =>
                  simp only [hfc] at h
                  cases hcf : m.functions[callee]? with
                  | none => simp only [hcf] at h; cases h
                  | some cf =>
                      simp only [hcf] at h
                      cases hb0 : cf.blocks[0]? with
                      | none => simp only [hb0] at h; cases h
                      | some entryBlock =>
                          simp only [hb0] at h
                          cases haw : funcArgWordCount cf entryBlock.params with
                          | none => simp only [haw] at h; cases h
                          | some argWords =>
                              simp only [haw] at h
                              have hAfterA0 : ∀ (n1 : List Sym32) (a0Ok : Bool),
                                  Sym32ArenaExt nodes n1 → SymMachStateWF n1 st →
                                  (if !(if m.memSize > 0 then a0Ok && decide (argWords ≤ 7) else decide (argWords ≤ 8)) then none
                                   else match readAbiCallArgsAux n1 st (if m.memSize > 0 then regA1 else regA0) argWords 0 [] with
                                   | none => none
                                   | some (n2, callArgs) =>
                                       let k := st.effects.length
                                       let effs' := st.effects ++ [MachEffect.call callee callArgs]
                                       let regs1 := clobberCallerSaved st.regs
                                       let (n3, effLo) := arenaIntern32 n2 (.effLo k)
                                       let (n4, effHi) := arenaIntern32 n3 (.effHi k)
                                       let regs2 := regs1.set regA0 (some effLo)
                                       let regs3 := regs2.set regA1 (if cf.retTy.is64 then some effHi else none)
                                       some (n4, { st with regs := regs3, effects := effs' })) = some (n', st') →
                                  Sym32ArenaExt nodes n' ∧ SymMachStateWF n' st' ∧
                                  ∃ addEffs, st'.effects = st.effects ++ addEffs ∧ (true = false → addEffs = []) := by
                                intro n1 a0Ok he1 hwf1 h2
                                cases hok : (if m.memSize > 0 then a0Ok && decide (argWords ≤ 7) else decide (argWords ≤ 8)) with
                                | false => simp only [hok, Bool.not_false, ↓reduceIte] at h2; cases h2
                                | true =>
                                    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                                    cases hraa : readAbiCallArgsAux n1 st (if m.memSize > 0 then regA1 else regA0) argWords 0 [] with
                                    | none => simp only [hraa] at h2; cases h2
                                    | some p2 =>
                                        rcases p2 with ⟨n2, callArgs⟩
                                        simp only [hraa, Option.some.injEq, Prod.mk.injEq] at h2
                                        rcases h2 with ⟨rfl, rfl⟩
                                        rcases readAbiCallArgsAux_wf argWords 0 n1 n2 [] callArgs hwf1 hraa with ⟨he2, hwf2⟩
                                        have hi1 := arenaIntern32_spec hwf2.1 (nd := .effLo st.effects.length) trivial
                                        have hi2 := arenaIntern32_spec hi1.2.1 (nd := .effHi st.effects.length) trivial
                                        have heAll := sym32ArenaExt_trans he1
                                          (sym32ArenaExt_trans he2 (sym32ArenaExt_trans hi1.1 hi2.1))
                                        have hwf4 := symMachStateWF_ext (sym32ArenaExt_trans hi1.1 hi2.1) hi2.2.1 hwf2
                                        refine ⟨heAll, ⟨hi2.2.1, fun r id hr => ?_, hwf4.2.2⟩,
                                          [.call callee callArgs], rfl, fun hf => by cases hf⟩
                                        by_cases h11 : r = regA1
                                        · subst h11
                                          have hlt : regA1 < ((clobberCallerSaved st.regs).set regA0 (some (arenaIntern32 n2 (.effLo st.effects.length)).2)).length := by
                                            have := (List.getElem?_eq_some_iff.mp hr).1; simpa using this
                                          rw [List.getElem?_set_self hlt] at hr
                                          cases h64 : cf.retTy.is64 with
                                          | true => simp [h64] at hr; subst hr; exact hi2.2.2.1
                                          | false => simp [h64] at hr
                                        · rw [List.getElem?_set_ne (Ne.symm h11)] at hr
                                          by_cases h10 : r = regA0
                                          · subst h10
                                            have hlt : regA0 < (clobberCallerSaved st.regs).length := by
                                              have := (List.getElem?_eq_some_iff.mp hr).1; simpa using this
                                            rw [List.getElem?_set_self hlt] at hr; cases hr
                                            exact Nat.lt_of_lt_of_le hi1.2.2.1 hi2.1.1
                                          · rw [List.getElem?_set_ne (Ne.symm h10), clobberCallerSaved_getElem?] at hr
                                            by_cases hrl : r < st.regs.length
                                            · simp only [hrl, ↓reduceIte, Option.some.injEq] at hr
                                              cases hcs : isCallerSavedReg r with
                                              | true => simp [hcs] at hr
                                              | false =>
                                                  simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hr
                                                  have hg : st.regs[r]? = some (some id) := by
                                                    rw [List.getElem?_eq_getElem hrl]
                                                    simpa [List.getD, List.getElem?_eq_getElem hrl] using hr
                                                  exact hwf4.2.1 r id hg
                                            · simp [hrl] at hr
                              cases hr0 : readSymReg nodes st regA0 with
                              | none =>
                                  simp only [hr0] at h
                                  exact hAfterA0 nodes false (sym32ArenaExt_refl nodes) hWF h
                              | some p0 =>
                                  rcases p0 with ⟨na, id⟩; simp only [hr0] at h
                                  rcases readSymReg_wf hWF hr0 with ⟨he0, hwf0, _⟩
                                  exact hAfterA0 na (na[id]? == some .memBase) he0 hwf0 h
  | _ => simp [symStepInstr] at h

private theorem symExecRangeAux_wf_ext {m : ModuleV2} {plan : Rv32iPlan} {fplan : Rv32iFuncPlan}
    {prog : List Instr} {allowEffects allowS11 : Bool} :
    ∀ (rem cur : Nat) (nodes nEnd : List Sym32) (st stEnd : SymMachState),
      SymMachStateWF nodes st →
      symExecRangeAux m plan fplan prog allowEffects allowS11 nodes cur rem st = some (nEnd, stEnd) →
      Sym32ArenaExt nodes nEnd ∧ SymMachStateWF nEnd stEnd ∧
      ∃ addEffs, stEnd.effects = st.effects ++ addEffs ∧ (allowEffects = false → addEffs = [])
  | 0, _, nodes, nEnd, st, stEnd, hWF, h => by
      simp only [symExecRangeAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨sym32ArenaExt_refl nodes, hWF, [], by simp, fun _ => rfl⟩
  | rem + 1, cur, nodes, nEnd, st, stEnd, hWF, h => by
      simp only [symExecRangeAux] at h
      cases hg : prog[cur]? with
      | none => simp [hg] at h
      | some ins =>
          simp only [hg] at h
          cases hs : symStepInstr nodes m plan fplan prog.length cur ins allowEffects allowS11 st with
          | none => simp [hs] at h
          | some p1 =>
              rcases p1 with ⟨n1, st1⟩; simp only [hs] at h
              rcases symStepInstr_wf_ext hWF hs with ⟨he1, hwf1, e1, hst1, ha1⟩
              rcases symExecRangeAux_wf_ext rem (cur + 1) n1 nEnd st1 stEnd hwf1 h with ⟨he2, hwf2, e2, hst2, ha2⟩
              exact ⟨sym32ArenaExt_trans he1 he2, hwf2, e1 ++ e2, by rw [hst2, hst1, List.append_assoc],
                fun hf => by rw [ha1 hf, ha2 hf]; rfl⟩

/-- Unified effect-trace predicate for either a returning (`.ok`) or trapping (`.error .trapped`) block prefix. -/
private def ExecEffOpt (fw : Nat → Nat) (peakBound : Nat) (m : ModuleV2) (nodes : List Sym32) (mb : UInt32)
    (ps : List UInt64) (allEffs : List (UInt32 × UInt32)) (k : Nat) (effs : List MachEffect)
    (linMem : List UInt8) (fuelCur : Nat) (optEnd : Option (List UInt8 × Nat)) : Prop :=
  match optEnd with
  | some (linMemEnd, fuelEnd) =>
      ExecMachEffects fw peakBound m nodes mb ps allEffs k effs linMem fuelCur linMemEnd fuelEnd
  | none =>
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k effs linMem fuelCur

/-- Single-instruction symbolic simulation under unified von Neumann RV32I semantics
    (supporting both returning and trapping effect traces). -/
private theorem symStepInstr_sim_gen {ctx : ProgCtx} {fc : FrameCtx ctx}
    {maxFuel : Nat} {optEnd : Option (List UInt8 × Nat)}
    (hCallIH : FuncCorrectAt ctx maxFuel) (hCallTrapIH : optEnd = none → FuncTrappedAt ctx maxFuel)
    {nodes n1 nFinal : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym stSym1 : SymMachState} {st : MachineState} {linMem : List UInt8}
    {allowEffects allowS11 : Bool} {pcIdx : Nat} {ins : Instr}
    {remEffs tailEffs : List MachEffect} {fuelCur : Nat}
    (hFuelLe : fuelCur ≤ maxFuel)
    (hExtFinal : Sym32ArenaExt n1 nFinal)
    (hProgAt : ctx.prog[pcIdx]? = some ins)
    (hPc : st.pc = idxPc ctx pcIdx)
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hStep : symStepInstr nodes ctx.m ctx.plan fc.fplan ctx.prog.length pcIdx ins allowEffects allowS11 stSym = some (n1, stSym1))
    (hEffSplit : stSym.effects ++ remEffs = stSym1.effects ++ tailEffs)
    (hExec : ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
      ctx.m nFinal ctx.memBase ps allEffs stSym.effects.length remEffs linMem fuelCur optEnd) :
    (∃ (steps : Nat) (st' : MachineState) (linMem' : List UInt8) (fuel' : Nat),
      fuel' ≤ fuelCur ∧
      RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
      st'.pc = idxPc ctx (pcIdx + 1) ∧
      MachStateRel ctx fc n1 ps allEffs stSym1 st' linMem' allowS11 ∧
      ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
        ctx.m nFinal ctx.memBase ps allEffs stSym1.effects.length tailEffs linMem' fuel' optEnd ∧
      MemEqOutside2 st'.mem st.mem
        (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize))
    ∨ (optEnd = none ∧ TrappedOutcome ctx fc st) := by
  have hCodeLen := progCtx_codeBytes_len ctx
  have hPcLt : pcIdx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hProgAt).1
  have hPcNat := idxPc_toNat_lt ctx hPcLt
  have hPcLo : ctx.basePc.toNat ≤ st.pc.toNat := by rw [hPc, hPcNat]; omega
  have hPcHi : st.pc.toNat < ctx.basePc.toNat + ctx.codeBytes.length := by rw [hPc, hPcNat]; omega
  have hStepUnif : stepUnified st = stepInstr st ins :=
    stepUnified_of_decoded hRel.hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hProgAt hPc
  have hInsWf : ins.wf := ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 pcIdx ins hProgAt).1
  have hNextPc : st.pc + 4 = idxPc ctx (pcIdx + 1) := by rw [hPc]; exact idxPc_add4 ctx pcIdx
  have hProProps := frameCtx_pro_props fc
  have hSpLt : fc.initSp.toNat < 4294967296 := fc.initSp.toBitVec.isLt
  have hFspNat : (frameSp fc).toNat = fc.initSp.toNat - fc.fplan.frameBytes := hProProps.2.2.2.2.2.2.2.1
  have hFbLo : 16 ≤ fc.fplan.frameBytes := hProProps.1
  have hFbHi : fc.fplan.frameBytes ≤ 1024 := hProProps.2.1
  have hFbFit : (fc.fplan.spillSlots + fc.fplan.savedRegs.length + 1) * 4 ≤ fc.fplan.frameBytes := hProProps.2.2.2.2.2.1
  have hBudLe : fc.stackBudget ≤ fc.initSp.toNat := fc.hBudgetLe
  have hBudMin : fc.fplan.frameBytes ≤ fc.stackBudget := fc.hBudgetMin
  -- Helper for pure 1-step register-writing instructions
  have hPureReg : ∀ (v : UInt32) (rd : Nat),
      stepInstr st ins = .ok { st with regs := writeReg st rd v, pc := st.pc + 4, steps := st.steps + 1 } →
      stSym1.effects = stSym.effects →
      MachStateRel ctx fc n1 ps allEffs stSym1
        { st with regs := writeReg st rd v, pc := st.pc + 4, steps := st.steps + 1 } linMem allowS11 →
      (∃ (steps : Nat) (st' : MachineState) (linMem' : List UInt8) (fuel' : Nat),
        fuel' ≤ fuelCur ∧
        RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
        st'.pc = idxPc ctx (pcIdx + 1) ∧
        MachStateRel ctx fc n1 ps allEffs stSym1 st' linMem' allowS11 ∧
        ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
          ctx.m nFinal ctx.memBase ps allEffs stSym1.effects.length tailEffs linMem' fuel' optEnd ∧
        MemEqOutside2 st'.mem st.mem
          (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize))
      ∨ (optEnd = none ∧ TrappedOutcome ctx fc st) := by
    intro v rd hst hEffEq hRel'
    have hTail : tailEffs = remEffs := by rw [hEffEq] at hEffSplit; exact (List.append_cancel_left hEffSplit).symm
    refine Or.inl ⟨1, { st with regs := writeReg st rd v, pc := st.pc + 4, steps := st.steps + 1 }, linMem, fuelCur,
      Nat.le_refl _, runInCode_single hPcLo hPcHi (by rw [hStepUnif, hst]) (fun _ _ _ => rfl), hNextPc, hRel',
      by rw [hEffEq, hTail]; exact hExec, memEqOutside2_refl _ _ _ _ _⟩
  -- Helper for linear-memory loads (lb/lbu/lh/lhu/lw with rs1 ≠ sp)
  have hMemLoadCase : ∀ (w : MemWidth) (signed : Bool) (rd rs1 : Nat) (imm12 : UInt32),
      symStepMemLoad nodes fc.fplan (decide (ctx.m.memSize > 0)) allowEffects allowS11 w signed rd rs1 imm12 stSym = some (n1, stSym1) →
      (match w, signed with
       | .byte, true  => ins = .lb rd rs1 imm12
       | .byte, false => ins = .lbu rd rs1 imm12
       | .half, true  => ins = .lh rd rs1 imm12
       | .half, false => ins = .lhu rd rs1 imm12
       | .word, false => ins = .lw rd rs1 imm12
       | _, _         => False) →
      (∃ (steps : Nat) (st' : MachineState) (linMem' : List UInt8) (fuel' : Nat),
        fuel' ≤ fuelCur ∧
        RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
        st'.pc = idxPc ctx (pcIdx + 1) ∧
        MachStateRel ctx fc n1 ps allEffs stSym1 st' linMem' allowS11 ∧
        ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
          ctx.m nFinal ctx.memBase ps allEffs stSym1.effects.length tailEffs linMem' fuel' optEnd ∧
        MemEqOutside2 st'.mem st.mem
          (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize))
      ∨ (optEnd = none ∧ TrappedOutcome ctx fc st) := by
    intro w signed rd rs1 imm12 hs hInsEq
    unfold symStepMemLoad at hs
    cases hae : allowEffects with
    | false => simp [hae] at hs
    | true =>
        simp only [hae, Bool.not_true, Bool.false_or] at hs
        cases hhm : decide (ctx.m.memSize > 0) with
        | false => simp [hhm] at hs
        | true =>
            simp only [hhm, Bool.not_true, Bool.false_or] at hs
            cases hWr : regWritable rd fc.fplan.savedRegs true allowS11 with
            | false => simp [hWr] at hs
            | true =>
                simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
                cases hr1 : readSymReg nodes stSym rs1 with
                | none => simp [hr1] at hs
                | some p1 =>
                    rcases p1 with ⟨n_1, base⟩; simp only [hr1] at hs
                    rcases readSymReg_spec hRel hr1 with ⟨he1, hwf1, hb1, hvbase⟩
                    have hc := c32_spec hwf1 (sext12 imm12)
                    have hmk := mkOp32_spec hc.2.1 (Nat.lt_of_lt_of_le hb1 hc.1.1) hc.2.2.1 (op := .add)
                    cases hex : extractMemOffset (mkOp32 (c32 n_1 (sext12 imm12)).1 .add base (c32 n_1 (sext12 imm12)).2).1
                        (mkOp32 (c32 n_1 (sext12 imm12)).1 .add base (c32 n_1 (sext12 imm12)).2).2 with
                    | none => simp [hex] at hs
                    | some p4 =>
                        rcases p4 with ⟨n4, off⟩; simp only [hex, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        rcases extractMemOffset_spec hmk.2.1 hex with ⟨he4, hwf4, hoff4, heaEq⟩
                        have hi := arenaIntern32_spec hwf4 (nd := .effLo stSym.effects.length) trivial
                        have hEff1 : (writeSymReg { stSym with effects := stSym.effects ++ [.load32 w signed off] } rd
                            (arenaIntern32 n4 (.effLo stSym.effects.length)).2).effects =
                            stSym.effects ++ [.load32 w signed off] := by
                          unfold writeSymReg; split <;> rfl
                        rw [hEff1, List.append_assoc] at hEffSplit
                        have hRem : remEffs = .load32 w signed off :: tailEffs := by
                          simpa using List.append_cancel_left hEffSplit
                        rw [hRem] at hExec
                        have hLoadStep : ∃ raw,
                            memLoadLE linMem (evalSym32 nFinal ctx.memBase ps allEffs off) w = .ok raw ∧
                            allEffs[stSym.effects.length]? = some (rvLoadResult32 w signed raw, 0) ∧
                            ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
                              ctx.m nFinal ctx.memBase ps allEffs (stSym.effects.length + 1) tailEffs linMem fuelCur optEnd ∧
                            w ≠ .dword := by
                          cases optEnd with
                          | some pEnd =>
                              cases hExec with
                              | load32 _ _ _ _ _ _ _ _ _ raw _ hnd hld heff hExecTail =>
                                  exact ⟨raw, hld, heff, hExecTail, hnd⟩
                          | none =>
                              cases hExec with
                              | load32 _ _ _ _ _ _ _ raw _ hnd hld heff hExecTail =>
                                  exact ⟨raw, hld, heff, hExecTail, hnd⟩
                        rcases hLoadStep with ⟨raw, hLoad, hAllEff, hExecTail, hnd⟩
                        have hOffEq : evalSym32 nFinal ctx.memBase ps allEffs off =
                            evalSym32 n4 ctx.memBase ps allEffs off :=
                          evalSym32_ext (sym32ArenaExt_trans hi.1 hExtFinal) ctx.memBase ps allEffs off hoff4
                        have hAddr : readReg st rs1 + sext12 imm12 =
                            ctx.memBase + evalSym32 nFinal ctx.memBase ps allEffs off := by
                          rw [hOffEq, ← heaEq ctx.memBase ps allEffs,
                            evalSym32_ext he4 _ _ _ _ hmk.2.2.1, hmk.2.2.2, evalRvAlu,
                            evalSym32_ext hc.1 _ _ _ base hb1, hc.2.2.2.2, ← hvbase]
                        have hLoadM := rv32i_load_matches_memLoadLE (signed := signed) hRel.hLin ctx.hMemAlign
                          (by rw [hRel.hLinLen]; exact ctx.hMemBound) hnd hLoad
                        have hEvalV : evalSym32 (arenaIntern32 n4 (.effLo stSym.effects.length)).1
                            ctx.memBase ps allEffs (arenaIntern32 n4 (.effLo stSym.effects.length)).2 =
                            rvLoadResult32 w signed raw := by
                          rw [evalSym32_effLo hi.2.2.2]
                          simp [List.getD, hAllEff]
                        have heAll := sym32ArenaExt_trans he1
                          (sym32ArenaExt_trans hc.1 (sym32ArenaExt_trans hmk.1 (sym32ArenaExt_trans he4 hi.1)))
                        have hRelBase : MachStateRel ctx fc (arenaIntern32 n4 (.effLo stSym.effects.length)).1
                            ps allEffs { stSym with effects := stSym.effects ++ [.load32 w signed off] }
                            st linMem allowS11 := by
                          have hr := machStateRel_ext heAll hi.2.1 hRel
                          exact { hr with }
                        have hRelAfter := machStateRel_writeReg hRelBase (by rw [hhm]; exact hWr)
                          hi.2.2.1 (val := rvLoadResult32 w signed raw) hEvalV.symm
                          (pc' := st.pc + 4) (steps' := st.steps + 1)
                        have hStepOk : stepInstr st ins =
                            .ok { st with regs := writeReg st rd (rvLoadResult32 w signed raw),
                                          pc := st.pc + 4, steps := st.steps + 1 } := by
                          cases w with
                          | byte =>
                              cases signed <;> simp only at hInsEq hLoadM
                              · subst hInsEq; dsimp only [stepInstr]; rw [hAddr, hLoadM]
                              · subst hInsEq; dsimp only [stepInstr]; rw [hAddr, hLoadM]
                          | half =>
                              cases signed <;> simp only at hInsEq hLoadM
                              · subst hInsEq; dsimp only [stepInstr]; rw [hAddr, hLoadM]
                              · subst hInsEq; rcases hLoadM with ⟨v, hrh, hse⟩
                                dsimp only [stepInstr]; rw [hAddr, hrh]; dsimp only; rw [hse]
                          | word =>
                              cases signed with
                              | false => simp only at hInsEq hLoadM; subst hInsEq; dsimp only [stepInstr]; rw [hAddr, hLoadM]
                              | true => exact False.elim hInsEq
                          | dword => exact False.elim (hnd rfl)
                        refine Or.inl ⟨1, { st with regs := writeReg st rd (rvLoadResult32 w signed raw),
                                                    pc := st.pc + 4, steps := st.steps + 1 }, linMem, fuelCur, Nat.le_refl _,
                          runInCode_single hPcLo hPcHi (by rw [hStepUnif, hStepOk]) (fun _ _ _ => rfl), hNextPc,
                          hRelAfter, by rw [hEff1, List.length_append]; exact hExecTail,
                          memEqOutside2_refl _ _ _ _ _⟩
  -- Helper for linear-memory stores (sb/sh/sw with rs1 ≠ sp)
  have hMemStoreCase : ∀ (w : MemWidth) (rs1 rs2 : Nat) (imm12 : UInt32),
      symStepMemStore nodes (decide (ctx.m.memSize > 0)) allowEffects w rs1 rs2 imm12 stSym = some (n1, stSym1) →
      (match w with
       | .byte => ins = .sb rs1 rs2 imm12
       | .half => ins = .sh rs1 rs2 imm12
       | .word => ins = .sw rs1 rs2 imm12
       | .dword => False) →
      (∃ (steps : Nat) (st' : MachineState) (linMem' : List UInt8) (fuel' : Nat),
        fuel' ≤ fuelCur ∧
        RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
        st'.pc = idxPc ctx (pcIdx + 1) ∧
        MachStateRel ctx fc n1 ps allEffs stSym1 st' linMem' allowS11 ∧
        ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
          ctx.m nFinal ctx.memBase ps allEffs stSym1.effects.length tailEffs linMem' fuel' optEnd ∧
        MemEqOutside2 st'.mem st.mem
          (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize))
      ∨ (optEnd = none ∧ TrappedOutcome ctx fc st) := by
    intro w rs1 rs2 imm12 hs hInsEq
    unfold symStepMemStore at hs
    cases hae : allowEffects with
    | false => simp [hae] at hs
    | true =>
        simp only [hae, Bool.not_true, Bool.false_or] at hs
        cases hhm : decide (ctx.m.memSize > 0) with
        | false => simp [hhm] at hs
        | true =>
            simp only [hhm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
            cases hr1 : readSymReg nodes stSym rs1 with
            | none => simp [hr1] at hs
            | some p1 =>
                rcases p1 with ⟨n_1, base⟩; simp only [hr1] at hs
                rcases readSymReg_spec hRel hr1 with ⟨he1, hwf1, hb1, hvbase⟩
                have hRel1 := machStateRel_ext he1 hwf1 hRel
                cases hr2 : readSymReg n_1 stSym rs2 with
                | none => simp [hr2] at hs
                | some p2 =>
                    rcases p2 with ⟨n2, val⟩; simp only [hr2] at hs
                    rcases readSymReg_spec hRel1 hr2 with ⟨he2, hwf2, hval2, hvval⟩
                    have hc := c32_spec hwf2 (sext12 imm12)
                    have hmk := mkOp32_spec hc.2.1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 he2.1) hc.1.1) hc.2.2.1 (op := .add)
                    cases hex : extractMemOffset (mkOp32 (c32 n2 (sext12 imm12)).1 .add base (c32 n2 (sext12 imm12)).2).1
                        (mkOp32 (c32 n2 (sext12 imm12)).1 .add base (c32 n2 (sext12 imm12)).2).2 with
                    | none => simp [hex] at hs
                    | some p5 =>
                        rcases p5 with ⟨n5, off⟩; simp only [hex, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        rcases extractMemOffset_spec hmk.2.1 hex with ⟨he5, hwf5, hoff5, heaEq⟩
                        rw [List.append_assoc] at hEffSplit
                        have hRem : remEffs = .store32 w off val :: tailEffs := by
                          simpa using List.append_cancel_left hEffSplit
                        rw [hRem] at hExec
                        have hStoreStep : ∃ linMem',
                            memStoreLE linMem (evalSym32 nFinal ctx.memBase ps allEffs off) w
                              (evalSym32 nFinal ctx.memBase ps allEffs val).toUInt64 = .ok linMem' ∧
                            ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
                              ctx.m nFinal ctx.memBase ps allEffs (stSym.effects.length + 1) tailEffs linMem' fuelCur optEnd ∧
                            w ≠ .dword := by
                          cases optEnd with
                          | some pEnd =>
                              cases hExec with
                              | store32 _ _ _ _ _ _ linMem' _ _ _ _ _ hnd hst hExecTail =>
                                  exact ⟨linMem', hst, hExecTail, hnd⟩
                          | none =>
                              cases hExec with
                              | store32 _ _ _ _ _ _ linMem' _ _ _ hnd hst hExecTail =>
                                  exact ⟨linMem', hst, hExecTail, hnd⟩
                        rcases hStoreStep with ⟨linMem', hStore, hExecTail, hnd⟩
                        have he25 := sym32ArenaExt_trans hc.1 (sym32ArenaExt_trans hmk.1 he5)
                        have hOffEq : evalSym32 nFinal ctx.memBase ps allEffs off =
                            evalSym32 n5 ctx.memBase ps allEffs off :=
                          evalSym32_ext hExtFinal ctx.memBase ps allEffs off hoff5
                        have hValEq : evalSym32 nFinal ctx.memBase ps allEffs val = readReg st rs2 := by
                          rw [hvval, evalSym32_ext (sym32ArenaExt_trans he25 hExtFinal) ctx.memBase ps allEffs val hval2]
                        have hAddr : readReg st rs1 + sext12 imm12 =
                            ctx.memBase + evalSym32 nFinal ctx.memBase ps allEffs off := by
                          rw [hOffEq, ← heaEq ctx.memBase ps allEffs,
                            evalSym32_ext he5 _ _ _ _ hmk.2.2.1, hmk.2.2.2, evalRvAlu,
                            evalSym32_ext hc.1 _ _ _ base (Nat.lt_of_lt_of_le hb1 he2.1),
                            evalSym32_ext he2 _ _ _ base hb1, hc.2.2.2.2, ← hvbase]
                        rw [hValEq] at hStore
                        have hStM := rv32i_store_matches_memStoreLE hRel.hLin ctx.hMemAlign
                          (by rw [hRel.hLinLen]; exact ctx.hMemBound) hnd hStore
                        have hLen' : linMem'.length = ctx.m.memSize := by
                          rw [memStoreLE_length hStore, hRel.hLinLen]
                        have hPost : ∀ (mem' : Memory),
                            stepInstr st ins = .ok { st with mem := mem', pc := st.pc + 4, steps := st.steps + 1 } →
                            LinearMemLoaded mem' ctx.memBase linMem' →
                            MemEqOutside mem' st.mem ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) →
                            (∃ (steps : Nat) (st' : MachineState) (linMem'' : List UInt8) (fuel' : Nat),
                              fuel' ≤ fuelCur ∧
                              RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
                              st'.pc = idxPc ctx (pcIdx + 1) ∧
                              MachStateRel ctx fc n5 ps allEffs
                                { stSym with effects := stSym.effects ++ [MachEffect.store32 w off val] } st' linMem'' allowS11 ∧
                              ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
                                ctx.m nFinal ctx.memBase ps allEffs
                                (stSym.effects ++ [MachEffect.store32 w off val]).length tailEffs linMem'' fuel' optEnd ∧
                              MemEqOutside2 st'.mem st.mem
                                (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
                                ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize))
                            ∨ (optEnd = none ∧ TrappedOutcome ctx fc st) := by
                          intro mem' hStepOk hLin' hOutMem
                          have heAll := sym32ArenaExt_trans he1 (sym32ArenaExt_trans he2 he25)
                          have hRelExt := machStateRel_ext heAll hwf5 hRel
                          have hFrameDisj : MemDisjoint (frameSp fc).toNat ((frameSp fc).toNat + fc.fplan.frameBytes)
                              ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
                            intro a ha
                            exact fc.hMemStack a ⟨ha.2.2.1, ha.2.2.2, by omega, by omega⟩
                          refine Or.inl ⟨1, { st with mem := mem', pc := st.pc + 4, steps := st.steps + 1 }, linMem', fuelCur,
                            Nat.le_refl _, runInCode_single hPcLo hPcHi (by rw [hStepUnif, hStepOk])
                              (fun a ha1 ha2 => hOutMem a (by
                                have hnd := ctx.hCodeMem a.toNat; omega)), hNextPc, ?_,
                            by rw [List.length_append]; exact hExecTail, memEqOutside2_of_right hOutMem⟩
                          exact
                            { hWF := hwf5
                              hNoSpec := hRelExt.hNoSpec
                              hSpillsL := hRelExt.hSpillsL
                              hCode := codeLoaded_of_memEqOutside hRel.hCode ctx.hBaseBound ctx.hCodeMem hOutMem
                              hLin := hLin'
                              hLinLen := hLen'
                              hSp := hRel.hSp
                              hSaved := frameSavedIntact_of_memEqOutside hRel.hSaved ⟨hFbLo, hFbFit⟩
                                (by omega)
                                (fun a ha => hFrameDisj a (by omega)) hOutMem
                              hUnsaved := hRel.hUnsaved
                              hRegs := hRelExt.hRegs
                              hSpills := fun s id hs' => by
                                rcases hRelExt.hSpills s id hs' with ⟨hlt, hrm⟩
                                have hsl : s < fc.fplan.spillSlots := by
                                  have := (List.getElem?_eq_some_iff.mp hs').1; rw [hRel.hSpillsL] at this; exact this
                                have hA := u32_add_ofNat_toNat (base := frameSp fc) (k := s * 4) (by omega)
                                refine ⟨hlt, ?_⟩
                                rw [readWordLE_of_memEqOutside (m1 := st.mem)
                                  (lo := ctx.memBase.toNat) (hi := ctx.memBase.toNat + ctx.m.memSize)
                                  (by omega) (fun a ha => hFrameDisj a (by omega)) hOutMem]
                                exact hrm
                              hS11 := hRel.hS11 }
                        cases w with
                        | byte =>
                            simp only at hInsEq hStM; subst hInsEq
                            exact hPost _ (by dsimp only [stepInstr]; rw [hAddr]) hStM.1
                              (by rw [← hRel.hLinLen]; exact hStM.2)
                        | half =>
                            simp only at hInsEq hStM; subst hInsEq
                            rcases hStM with ⟨mem', hwh, hLin', hOut'⟩
                            exact hPost mem' (by dsimp only [stepInstr]; rw [hAddr, hwh]) hLin'
                              (by rw [← hRel.hLinLen]; exact hOut')
                        | word =>
                            simp only at hInsEq hStM; subst hInsEq
                            rcases hStM with ⟨mem', hww, hLin', hOut'⟩
                            exact hPost mem' (by dsimp only [stepInstr]; rw [hAddr, hww]) hLin'
                              (by rw [← hRel.hLinLen]; exact hOut')
                        | dword => exact False.elim (hnd rfl)
  cases ins with
  | add rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | sub rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | sll rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | slt rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | sltu rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | xor rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | srl rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | sra rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | or rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | and rd rs1 rs2 =>
      rcases symStepRR_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | addi rd rs1 imm =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | slti rd rs1 imm =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | sltiu rd rs1 imm =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | xori rd rs1 imm =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | ori rd rs1 imm =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | andi rd rs1 imm =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      exact hPureReg _ rd rfl heff hrel'
  | slli rd rs1 sh =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      have hv : evalRvAlu .sll (readReg st rs1) (UInt32.ofNat sh &&& 31) =
          readReg st rs1 <<< (UInt32.ofNat sh &&& 31) := by simp [evalRvAlu, u32_and_31_idem]
      rw [hv] at hrel'
      exact hPureReg _ rd rfl heff hrel'
  | srli rd rs1 sh =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      have hv : evalRvAlu .srl (readReg st rs1) (UInt32.ofNat sh &&& 31) =
          readReg st rs1 >>> (UInt32.ofNat sh &&& 31) := by simp [evalRvAlu, u32_and_31_idem]
      rw [hv] at hrel'
      exact hPureReg _ rd rfl heff hrel'
  | srai rd rs1 sh =>
      rcases symStepRI_sim hRel hStep (pc' := st.pc + 4) (steps' := st.steps + 1) with ⟨_, heff, hrel'⟩
      have hv : evalRvAlu .sra (readReg st rs1) (UInt32.ofNat sh &&& 31) =
          sra32 (readReg st rs1) (UInt32.ofNat sh) := by
        simp [evalRvAlu, sra32, u32_and_31_idem]
      rw [hv] at hrel'
      exact hPureReg _ rd rfl heff hrel'
  | lui rd imm =>
      simp only [symStepInstr] at hStep
      cases hWr : regWritable rd fc.fplan.savedRegs (decide (ctx.m.memSize > 0)) allowS11 with
      | false => simp [hWr] at hStep
      | true =>
          simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          have hc := c32_spec hRel.hWF (imm &&& 0xFFFFF000)
          have himm : imm &&& (0xFFFFF000 : UInt32) = imm := u32_and_0xFFFFF000_of_mod hInsWf.2
          have hrel' := machStateRel_writeReg (machStateRel_ext hc.1 hc.2.1 hRel) hWr hc.2.2.1
            (val := imm) (by rw [hc.2.2.2.2, himm]) (pc' := st.pc + 4) (steps' := st.steps + 1)
          exact hPureReg imm rd rfl (by unfold writeSymReg; split <;> rfl) hrel'
  | lb rd rs1 imm  => exact hMemLoadCase .byte true rd rs1 imm hStep rfl
  | lbu rd rs1 imm => exact hMemLoadCase .byte false rd rs1 imm hStep rfl
  | lh rd rs1 imm  => exact hMemLoadCase .half true rd rs1 imm hStep rfl
  | lhu rd rs1 imm => exact hMemLoadCase .half false rd rs1 imm hStep rfl
  | lw rd rs1 imm =>
      simp only [symStepInstr, symStepLw] at hStep
      cases hWr : regWritable rd fc.fplan.savedRegs (decide (ctx.m.memSize > 0)) allowS11 with
      | false => simp [hWr] at hStep
      | true =>
          simp only [hWr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hsp : (rs1 == regSp) with
          | false =>
              simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
              exact hMemLoadCase .word false rd rs1 imm hStep rfl
          | true =>
              simp only [hsp, ↓reduceIte] at hStep
              have hrs1 : rs1 = regSp := beq_iff_eq.mp hsp; subst hrs1
              cases hbd : (decide (imm.toNat ≥ 2048) || (imm.toNat % 4 != 0)) with
              | true => simp [hbd] at hStep
              | false =>
                  simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hStep
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbd
                  cases hg : stSym.spills[imm.toNat / 4]? with
                  | none => simp [hg] at hStep
                  | some o =>
                      cases o with
                      | none => simp [hg] at hStep
                      | some v =>
                          simp only [hg, Option.some.injEq, Prod.mk.injEq] at hStep
                          rcases hStep with ⟨rfl, rfl⟩
                          rcases hRel.hSpills (imm.toNat / 4) v hg with ⟨hvlt, hread⟩
                          have himmEq : sext12 imm = UInt32.ofNat (imm.toNat / 4 * 4) := by
                            rw [sext12_of_u32_small (by omega)]
                            apply u32_eq_of_toNat_eq
                            have hlt : imm.toNat / 4 * 4 = imm.toNat := by omega
                            rw [hlt]; symm; exact Nat.mod_eq_of_lt imm.toBitVec.isLt
                          have hStepOk : stepInstr st (.lw rd regSp imm) =
                              .ok { st with regs := writeReg st rd (evalSym32 nodes ctx.memBase ps allEffs v),
                                            pc := st.pc + 4, steps := st.steps + 1 } := by
                            dsimp only [stepInstr]; rw [hRel.hSp, himmEq, hread]
                          have hrel' := machStateRel_writeReg hRel hWr hvlt rfl
                            (pc' := st.pc + 4) (steps' := st.steps + 1)
                          exact hPureReg _ rd hStepOk (by unfold writeSymReg; split <;> rfl) hrel'
  | sb rs1 rs2 imm => exact hMemStoreCase .byte rs1 rs2 imm hStep rfl
  | sh rs1 rs2 imm => exact hMemStoreCase .half rs1 rs2 imm hStep rfl
  | sw rs1 rs2 imm =>
      simp only [symStepInstr, symStepSw] at hStep
      cases hsp : (rs1 == regSp) with
      | false =>
          simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
          exact hMemStoreCase .word rs1 rs2 imm hStep rfl
      | true =>
          simp only [hsp, ↓reduceIte] at hStep
          have hrs1 : rs1 = regSp := beq_iff_eq.mp hsp; subst hrs1
          cases hr2 : readSymReg nodes stSym rs2 with
          | none => simp [hr2] at hStep
          | some p1 =>
              rcases p1 with ⟨n_1, val⟩; simp only [hr2] at hStep
              rcases readSymReg_spec hRel hr2 with ⟨he1, hwf1, hval1, hvval⟩
              cases hbd : (decide (imm.toNat ≥ 2048) || (imm.toNat % 4 != 0)) with
              | true => simp [hbd] at hStep
              | false =>
                  simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hStep
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbd
                  by_cases hsl : imm.toNat / 4 ≥ stSym.spills.length
                  · simp [hsl] at hStep
                  · simp only [hsl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                    rcases hStep with ⟨rfl, rfl⟩
                    have hSlotLt : imm.toNat / 4 < fc.fplan.spillSlots := by
                      rw [hRel.hSpillsL] at hsl; omega
                    have himmEq : sext12 imm = UInt32.ofNat (imm.toNat / 4 * 4) := by
                      rw [sext12_of_u32_small (by omega)]
                      apply u32_eq_of_toNat_eq
                      have hlt : imm.toNat / 4 * 4 = imm.toNat := by omega
                      rw [hlt]; symm; exact Nat.mod_eq_of_lt imm.toBitVec.isLt
                    have hAddrNat : (frameSp fc + UInt32.ofNat (imm.toNat / 4 * 4)).toNat =
                        (frameSp fc).toNat + imm.toNat / 4 * 4 :=
                      u32_add_ofNat_toNat (by omega)
                    have hAddrMod : (frameSp fc + UInt32.ofNat (imm.toNat / 4 * 4)).toNat % 4 = 0 := by
                      have := hProProps.2.2.2.2.2.2.2.2; omega
                    have hWwEx : ∃ mem', writeWordLE st.mem (frameSp fc + UInt32.ofNat (imm.toNat / 4 * 4))
                        (readReg st rs2) = some mem' := by
                      unfold writeWordLE; simp only [hAddrMod, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
                    rcases hWwEx with ⟨mem', hWw⟩
                    have hOutWord := writeWordLE_memEqOutside (by omega) hWw
                    have hOutStack : MemEqOutside mem' st.mem (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat :=
                      memEqOutside_mono hOutWord (by omega) (by omega)
                    have hRelExt := machStateRel_ext he1 hwf1 hRel
                    have hTail : tailEffs = remEffs := (List.append_cancel_left hEffSplit).symm
                    refine Or.inl ⟨1, { st with mem := mem', pc := st.pc + 4, steps := st.steps + 1 }, linMem, fuelCur,
                      Nat.le_refl _,
                      runInCode_single hPcLo hPcHi (by rw [hStepUnif]; dsimp only [stepInstr]; rw [hRel.hSp, himmEq, hWw])
                        (fun a ha1 ha2 => hOutStack a (by have hnd := fc.hCodeStack a.toNat; omega)),
                      hNextPc, ?_, by rw [hTail]; exact hExec, memEqOutside2_of_left hOutStack⟩
                    exact
                      { hWF := hwf1
                        hNoSpec := hRelExt.hNoSpec
                        hSpillsL := by simp [hRel.hSpillsL]
                        hCode := codeLoaded_of_memEqOutside hRel.hCode ctx.hBaseBound fc.hCodeStack hOutStack
                        hLin := linearMemLoaded_of_memEqOutside hRel.hLin (by rw [hRel.hLinLen]; exact ctx.hMemBound)
                          (by rw [hRel.hLinLen]; exact fc.hMemStack) hOutStack
                        hLinLen := hRel.hLinLen
                        hSp := hRel.hSp
                        hSaved := frameSavedIntact_of_memEqOutside hRel.hSaved ⟨hFbLo, hFbFit⟩
                          (by omega) (fun a ha => by omega) hOutWord
                        hUnsaved := hRel.hUnsaved
                        hRegs := hRelExt.hRegs
                        hSpills := fun s id hs' => by
                          by_cases hss : s = imm.toNat / 4
                          · subst hss
                            rw [List.getElem?_set_self (by rw [hRel.hSpillsL]; exact hSlotLt)] at hs'; cases hs'
                            exact ⟨hval1, by rw [readWordLE_writeWordLE_self (by omega) hWw, hvval]⟩
                          · rw [List.getElem?_set_ne (Ne.symm hss)] at hs'
                            rcases hRelExt.hSpills s id hs' with ⟨hlt, hrm⟩
                            have hsl' : s < fc.fplan.spillSlots := by
                              have := (List.getElem?_eq_some_iff.mp hs').1; rw [hRel.hSpillsL] at this; exact this
                            have hAs := u32_add_ofNat_toNat (base := frameSp fc) (k := s * 4) (by omega)
                            refine ⟨hlt, ?_⟩
                            rw [readWordLE_of_memEqOutside (m1 := st.mem)
                              (lo := (frameSp fc + UInt32.ofNat (imm.toNat / 4 * 4)).toNat)
                              (hi := (frameSp fc + UInt32.ofNat (imm.toNat / 4 * 4)).toNat + 4)
                              (by omega) (fun a ha => by omega) hOutWord]
                            exact hrm
                        hS11 := hRel.hS11 }
  | jal rd imm21 =>
      simp only [symStepInstr, symStepCall] at hStep
      cases hae : allowEffects with
      | false => simp [hae] at hStep
      | true =>
          simp only [hae, Bool.not_true, Bool.false_or] at hStep
          cases hra : (rd != regRa) with
          | true => simp [hra] at hStep
          | false =>
              simp only [hra, Bool.false_eq_true, ↓reduceIte] at hStep
              have hrdRa : rd = regRa := by simpa [bne_eq_false_iff_eq] using hra
              subst hrdRa
              have hAl : ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat % 4 != 0) = false := by
                cases hal : ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat % 4 != 0) with
                | true => simp only [hal, ↓reduceIte] at hStep; cases hStep
                | false => rfl
              simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hStep
              have hTargMod : (UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat % 4 = 0 := by
                simpa [bne_eq_false_iff_eq] using hAl
              have hGe : ¬((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4 ≥ ctx.prog.length) := by
                intro hge; simp only [hge, ↓reduceIte] at hStep; cases hStep
              simp only [hGe, ↓reduceIte] at hStep
              have hTargLt : (UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4 < ctx.prog.length := by omega
              cases hfc : findCalleeByEntry ctx.plan.funcs
                  ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4) with
              | none => simp only [hfc] at hStep; cases hStep
              | some callee =>
                  simp only [hfc] at hStep
                  rcases findCalleeByEntry_spec hfc with ⟨cfplan, hcfp, hcfEntry⟩
                  cases hcf : ctx.m.functions[callee]? with
                  | none => simp only [hcf] at hStep; cases hStep
                  | some cf =>
                      simp only [hcf] at hStep
                      cases hb0 : cf.blocks[0]? with
                      | none => simp only [hb0] at hStep; cases hStep
                      | some entryBlock =>
                          simp only [hb0] at hStep
                          cases haw : funcArgWordCount cf entryBlock.params with
                          | none => simp only [haw] at hStep; cases hStep
                          | some argWords =>
                              simp only [haw] at hStep
                              have hAfterA0 : ∀ (n_1 : List Sym32) (a0Ok : Bool),
                                  Sym32ArenaExt nodes n_1 → Sym32ArenaWF n_1 →
                                  (a0Ok = true → readReg st regA0 = ctx.memBase) →
                                  (if !(if ctx.m.memSize > 0 then a0Ok && decide (argWords ≤ 7) else decide (argWords ≤ 8)) then none
                                   else match readAbiCallArgsAux n_1 stSym (if ctx.m.memSize > 0 then regA1 else regA0) argWords 0 [] with
                                   | none => none
                                   | some (n2, callArgs) =>
                                       let k := stSym.effects.length
                                       let effs' := stSym.effects ++ [MachEffect.call callee callArgs]
                                       let regs1 := clobberCallerSaved stSym.regs
                                       let (n3, effLo) := arenaIntern32 n2 (.effLo k)
                                       let (n4, effHi) := arenaIntern32 n3 (.effHi k)
                                       let regs2 := regs1.set regA0 (some effLo)
                                       let regs3 := regs2.set regA1 (if cf.retTy.is64 then some effHi else none)
                                       some (n4, { stSym with regs := regs3, effects := effs' })) = some (n1, stSym1) →
                                  (∃ (steps : Nat) (st' : MachineState) (linMem' : List UInt8) (fuel' : Nat),
                                    fuel' ≤ fuelCur ∧
                                    RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
                                    st'.pc = idxPc ctx (pcIdx + 1) ∧
                                    MachStateRel ctx fc n1 ps allEffs stSym1 st' linMem' allowS11 ∧
                                    ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
                                      ctx.m nFinal ctx.memBase ps allEffs stSym1.effects.length tailEffs linMem' fuel' optEnd ∧
                                    MemEqOutside2 st'.mem st.mem
                                      (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
                                      ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize))
                                  ∨ (optEnd = none ∧ TrappedOutcome ctx fc st) := by
                                intro n_1 a0Ok he1 hwf1 ha0Mb hStep2
                                have hRel1 := machStateRel_ext he1 hwf1 hRel
                                cases hok : (if ctx.m.memSize > 0 then a0Ok && decide (argWords ≤ 7) else decide (argWords ≤ 8)) with
                                | false => simp only [hok, Bool.not_false, ↓reduceIte] at hStep2; cases hStep2
                                | true =>
                                    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep2
                                    cases hraa : readAbiCallArgsAux n_1 stSym
                                        (if ctx.m.memSize > 0 then regA1 else regA0) argWords 0 [] with
                                    | none => simp only [hraa] at hStep2; cases hStep2
                                    | some p2 =>
                                        rcases p2 with ⟨n2, callArgs⟩
                                        simp only [hraa, Option.some.injEq, Prod.mk.injEq] at hStep2
                                        rcases hStep2 with ⟨rfl, rfl⟩
                                        rcases readAbiCallArgsAux_spec argWords 0 n_1 n2 [] callArgs hRel1 hraa with
                                          ⟨he2, hwf2, tailArgs, hCallEq, hTailLen, hTailGet⟩
                                        simp only [List.nil_append] at hCallEq; subst hCallEq
                                        have hi1 := arenaIntern32_spec hwf2 (nd := .effLo stSym.effects.length) trivial
                                        have hi2 := arenaIntern32_spec hi1.2.1 (nd := .effHi stSym.effects.length) trivial
                                        rw [List.append_assoc] at hEffSplit
                                        have hRem : remEffs = .call callee callArgs :: tailEffs := by
                                          simpa using List.append_cancel_left hEffSplit
                                        rw [hRem] at hExec
                                        have hCallStep :
                                            (∃ cf' cb0' args64 retVal linMem' fuel' remFuel,
                                              ctx.m.functions[callee]? = some cf' ∧
                                              cf'.blocks[0]? = some cb0' ∧
                                              args64.length = cb0'.params.length ∧
                                              (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
                                                cb0'.params[j]? = some p → args64[j]? = some v → cf'.valueTypes[p]? = some ty → maskVal ty v = v) ∧
                                              flattenU64Args cf' cb0'.params args64 = callArgs.map (evalSym32 nFinal ctx.memBase ps allEffs) ∧
                                              fuelCur = fuel' + 1 ∧
                                              evalFuncV2 ctx.m callee args64 linMem (fuel' + 1) = .ok (retVal, linMem', remFuel) ∧
                                              evalFuncV2Peak (planFrameWeight ctx.plan) ctx.m callee args64 linMem (fuel' + 1) ≤ fc.stackBudget - fc.fplan.frameBytes ∧
                                              maskVal cf'.retTy retVal = retVal ∧
                                              allEffs[stSym.effects.length]? = some (lo32 retVal, hi32 retVal) ∧
                                              ExecEffOpt (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
                                                ctx.m nFinal ctx.memBase ps allEffs (stSym.effects.length + 1) tailEffs linMem' (min remFuel fuel') optEnd)
                                            ∨
                                            (optEnd = none ∧ ∃ cf' cb0' args64 fuel',
                                              ctx.m.functions[callee]? = some cf' ∧
                                              cf'.blocks[0]? = some cb0' ∧
                                              args64.length = cb0'.params.length ∧
                                              (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
                                                cb0'.params[j]? = some p → args64[j]? = some v → cf'.valueTypes[p]? = some ty → maskVal ty v = v) ∧
                                              flattenU64Args cf' cb0'.params args64 = callArgs.map (evalSym32 nFinal ctx.memBase ps allEffs) ∧
                                              fuelCur = fuel' + 1 ∧
                                              evalFuncV2 ctx.m callee args64 linMem (fuel' + 1) = .error .trapped ∧
                                              evalFuncV2Peak (planFrameWeight ctx.plan) ctx.m callee args64 linMem (fuel' + 1) ≤ fc.stackBudget - fc.fplan.frameBytes) := by
                                          cases hOpt : optEnd with
                                          | some pEnd =>
                                              rw [hOpt] at hExec
                                              cases hExec with
                                              | call _ _ _ _ cf' cb0' args64 retVal _ linMem' _ _ fuel' remFuel _
                                                  _ hcf' hcb0' hArgsLen hArgsMask hFlatEq hFuelEq hEvCallee hCallPeak hRetMask hAllEff hExecTail =>
                                                  exact Or.inl ⟨cf', cb0', args64, retVal, linMem', fuel', remFuel,
                                                    hcf', hcb0', hArgsLen, hArgsMask, hFlatEq, hFuelEq, hEvCallee, hCallPeak, hRetMask, hAllEff, hExecTail⟩
                                          | none =>
                                              rw [hOpt] at hExec
                                              cases hExec with
                                              | callOk _ _ _ _ cf' cb0' args64 retVal _ linMem' _ fuel' remFuel
                                                  _ hcf' hcb0' hArgsLen hArgsMask hFlatEq hFuelEq hEvCallee hCallPeak hRetMask hAllEff hExecTail =>
                                                  exact Or.inl ⟨cf', cb0', args64, retVal, linMem', fuel', remFuel,
                                                    hcf', hcb0', hArgsLen, hArgsMask, hFlatEq, hFuelEq, hEvCallee, hCallPeak, hRetMask, hAllEff, hExecTail⟩
                                              | callTrap _ _ _ _ cf' cb0' args64 _ _ fuel'
                                                  _ hcf' hcb0' hArgsLen hArgsMask hFlatEq hFuelEq hEvCallee hCallPeak =>
                                                  exact Or.inr ⟨rfl, cf', cb0', args64, fuel',
                                                    hcf', hcb0', hArgsLen, hArgsMask, hFlatEq, hFuelEq, hEvCallee, hCallPeak⟩
                                        rcases hCallStep with
                                          ⟨cf', cb0', args64, retVal, linMem', fuel', remFuel,
                                            hcf', hcb0', hArgsLen, hArgsMask, hFlatEq, hFuelEq, hEvCallee, hCallPeak, hRetMask, hAllEff, hExecTail⟩ |
                                          ⟨hOptNone, cf', cb0', args64, fuel',
                                            hcf', hcb0', hArgsLen, hArgsMask, hFlatEq, hFuelEq, hEvCallee, hCallPeak⟩
                                        ·   rw [hcf] at hcf'; cases hcf'
                                            rw [hb0] at hcb0'; cases hcb0'
                                            have hTargBytesEq : UInt32.ofNat pcIdx * 4 + sext21 imm21 =
                                                UInt32.ofNat cfplan.entryIdx * 4 := by
                                              have hR := u32_ofNat_mul4 ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4)
                                              rw [hcfEntry, hR]
                                              apply u32_eq_of_toNat_eq
                                              have hdiv : 4 * ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4) =
                                                  (UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat := by omega
                                              have hlt : (UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat < 4294967296 :=
                                                (UInt32.ofNat pcIdx * 4 + sext21 imm21).toBitVec.isLt
                                              have h4 : (UInt32.ofNat (4 * ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4))).toNat =
                                                  (4 * ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4)) % 4294967296 := rfl
                                              rw [h4, hdiv, Nat.mod_eq_of_lt hlt]
                                            have hTargPc : st.pc + sext21 imm21 = idxPc ctx cfplan.entryIdx := by
                                              rw [hPc]; exact idxPc_add_delta ctx hTargBytesEq
                                            have hEntryLt : cfplan.entryIdx < ctx.prog.length := by
                                              rw [hcfEntry]; exact hTargLt
                                            have hTargMod4 : (st.pc + sext21 imm21).toNat % 4 = 0 := by
                                              rw [hTargPc, idxPc_toNat_lt ctx hEntryLt]; have := ctx.hBaseAlign; omega
                                            let stJal : MachineState :=
                                              { st with regs := writeReg st regRa (st.pc + 4),
                                                        pc := idxPc ctx cfplan.entryIdx, steps := st.steps + 1 }
                                            have hJalStep : stepUnified st = .ok stJal := by
                                              rw [hStepUnif]; dsimp only [stepInstr]
                                              rw [hTargMod4]; simp [hTargPc, stJal]
                                            have hSpJal : readReg stJal regSp = frameSp fc := by
                                              dsimp only [stJal]
                                              rw [readReg_writeReg_ne _ _ _ _ (by decide : regSp ≠ regRa)]
                                              exact hRel.hSp
                                            have hRaJal : readReg stJal regRa = idxPc ctx (pcIdx + 1) := by
                                              dsimp only [stJal]
                                              rw [readReg_writeReg_self _ _ _ (by decide : regRa ≠ 0), hNextPc]
                                            have hRaAlign : (readReg stJal regRa).toNat % 4 = 0 := by
                                              rw [hRaJal]
                                              by_cases hlt1 : pcIdx + 1 < ctx.prog.length
                                              · rw [idxPc_toNat_lt ctx hlt1]; have := ctx.hBaseAlign; omega
                                              · have heq : pcIdx + 1 = ctx.prog.length := by omega
                                                have h1 : idxPc ctx ctx.prog.length = ctx.basePc + UInt32.ofNat (4 * ctx.prog.length) := by
                                                  unfold idxPc; rw [u32_ofNat_mul4]
                                                rw [heq, h1, UInt32.toNat_add]
                                                have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
                                                have h4p : (UInt32.ofNat (4 * ctx.prog.length)).toNat = 4 * ctx.prog.length :=
                                                  Nat.mod_eq_of_lt (by have := ctx.hCodeLen; omega)
                                                rw [h232, h4p]
                                                have hsum : ctx.basePc.toNat + 4 * ctx.prog.length ≤ 4294967296 := by
                                                  have := ctx.hBaseBound; omega
                                                by_cases hlt2 : ctx.basePc.toNat + 4 * ctx.prog.length < 4294967296
                                                · rw [Nat.mod_eq_of_lt hlt2]; have := ctx.hBaseAlign; omega
                                                · have heq2 : ctx.basePc.toNat + 4 * ctx.prog.length = 4294967296 := by omega
                                                  rw [heq2, Nat.mod_self]
                                            let childBudget := fc.stackBudget - fc.fplan.frameBytes
                                            have hChildLo : (readReg stJal regSp).toNat - childBudget =
                                                fc.initSp.toNat - fc.stackBudget := by
                                              rw [hSpJal]; omega
                                            have hChildLe : childBudget ≤ (readReg stJal regSp).toNat := by
                                              rw [hSpJal]; omega
                                            have hChildPeak : evalFuncV2Peak (planFrameWeight ctx.plan) ctx.m callee args64 linMem (fuel' + 1) ≤ childBudget :=
                                              hCallPeak
                                            have hMemBaseA0 : ctx.m.memSize > 0 → readReg stJal regA0 = ctx.memBase := by
                                              intro hm
                                              dsimp only [stJal]
                                              rw [readReg_writeReg_ne _ _ _ _ (by decide : regA0 ≠ regRa)]
                                              have h1 : a0Ok = true := by
                                                simp only [hm, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.1
                                              exact ha0Mb h1
                                            have hFlatArgsJal :
                                                ∀ (k : Nat) (w : UInt32), (flattenU64Args cf entryBlock.params args64)[k]? = some w →
                                                  readReg stJal ((if ctx.m.memSize > 0 then regA1 else regA0) + k) = w := by
                                              intro k w hk
                                              rw [hFlatEq, List.getElem?_map] at hk
                                              cases hg : callArgs[k]? with
                                              | none => simp [hg] at hk
                                              | some id =>
                                                  simp only [hg, Option.map_some, Option.some.injEq] at hk
                                                  rcases hTailGet k id hg with ⟨hid2, hregk⟩
                                                  have hneRa : (if ctx.m.memSize > 0 then regA1 else regA0) + k ≠ regRa := by
                                                    unfold regA1 regA0 regRa; split <;> omega
                                                  dsimp only [stJal]
                                                  rw [readReg_writeReg_ne _ _ _ _ hneRa]
                                                  have hregk' : readReg st ((if ctx.m.memSize > 0 then regA1 else regA0) + k) =
                                                      evalSym32 n2 ctx.memBase ps allEffs id := by
                                                    simpa using hregk
                                                  rw [hregk', ← hk]
                                                  exact (evalSym32_ext (sym32ArenaExt_trans hi1.1 (sym32ArenaExt_trans hi2.1 hExtFinal))
                                                    ctx.memBase ps allEffs id hid2).symm
                                            rcases hCallIH (fuel' + 1) (by omega) callee cf cfplan entryBlock args64
                                                linMem linMem' retVal remFuel stJal childBudget
                                                hcf hcfp hb0 hArgsLen hArgsMask hRel.hLinLen hEvCallee
                                                hRel.hCode hRel.hLin rfl
                                                (by rw [hSpJal]; exact hProProps.2.2.2.2.2.2.2.2) hRaAlign
                                                hChildLe hChildPeak
                                                (fun a ha => fc.hCodeStack a ⟨ha.1, ha.2.1, by omega, by rw [hSpJal] at ha; omega⟩)
                                                (fun a ha => fc.hMemStack a ⟨ha.1, ha.2.1, by omega, by rw [hSpJal] at ha; omega⟩)
                                                hMemBaseA0 hFlatArgsJal with
                                              ⟨stepsCall, stAfter, hRunCall, hEndPc, hEndSp, hEndCallee,
                                               hEndA0, hEndA1, hEndCode, hEndLin, hEndOut⟩
                                            have hLinLen' : linMem'.length = ctx.m.memSize := by
                                              unfold evalFuncV2 at hEvCallee
                                              simp only [hcf, hb0] at hEvCallee
                                              cases hbp : bindParams cf.valueTypes.length cf.valueTypes entryBlock.params args64 with
                                              | error e => simp [hbp] at hEvCallee
                                              | ok cenv =>
                                                  simp only [hbp] at hEvCallee
                                                  have hp := evalV2Core_props hEvCallee
                                                  rw [hp.2.1, hRel.hLinLen]
                                            have hEndOut2 : MemEqOutside2 stAfter.mem st.mem
                                                (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
                                                ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
                                              rw [hChildLo, hSpJal] at hEndOut
                                              exact memEqOutside2_mono_left hEndOut (Nat.le_refl _) (by omega)
                                            have hFrameUnchanged : ∀ (addr : UInt32),
                                                (frameSp fc).toNat ≤ addr.toNat →
                                                addr.toNat + 4 ≤ fc.initSp.toNat →
                                                readWordLE stAfter.mem addr = readWordLE st.mem addr := by
                                              intro addr hlo hhi
                                              have hBytes : ∀ d < 4, stAfter.mem (addr + UInt32.ofNat d) = st.mem (addr + UInt32.ofNat d) := by
                                                intro d hd
                                                have hA := u32_add_ofNat_toNat (base := addr) (k := d) (by omega)
                                                have hOut1 : (addr + UInt32.ofNat d).toNat < (readReg stJal regSp).toNat - childBudget ∨
                                                    (readReg stJal regSp).toNat ≤ (addr + UInt32.ofNat d).toNat := by
                                                  rw [hSpJal]; right; omega
                                                have hOut2 : (addr + UInt32.ofNat d).toNat < ctx.memBase.toNat ∨
                                                    ctx.memBase.toNat + ctx.m.memSize ≤ (addr + UInt32.ofNat d).toNat := by
                                                  have hnd := fc.hMemStack (addr.toNat + d)
                                                  omega
                                                exact hEndOut (addr + UInt32.ofNat d) hOut1 hOut2
                                              unfold readWordLE
                                              split
                                              · have hb0' := hBytes 0 (by omega)
                                                rw [show addr + UInt32.ofNat 0 = addr from UInt32.add_zero addr] at hb0'
                                                have hb1' : stAfter.mem (addr + 1) = st.mem (addr + 1) := hBytes 1 (by omega)
                                                have hb2' : stAfter.mem (addr + 2) = st.mem (addr + 2) := hBytes 2 (by omega)
                                                have hb3' : stAfter.mem (addr + 3) = st.mem (addr + 3) := hBytes 3 (by omega)
                                                rw [hb0', hb1', hb2', hb3']
                                              · rfl
                                            have he24 := sym32ArenaExt_trans hi1.1 hi2.1
                                            have heAll := sym32ArenaExt_trans he1 (sym32ArenaExt_trans he2 he24)
                                            have hRelExt := machStateRel_ext heAll hi2.2.1 hRel
                                            have hRegsLen : ((clobberCallerSaved stSym.regs).set regA0
                                                (some (arenaIntern32 n2 (.effLo stSym.effects.length)).2)).length = 32 := by
                                              simp [clobberCallerSaved, hRel.hNoSpec.1]
                                            have hNoSpec' : NoSpecialSymRegs
                                                (((clobberCallerSaved stSym.regs).set regA0
                                                  (some (arenaIntern32 n2 (.effLo stSym.effects.length)).2)).set regA1
                                                  (if cf.retTy.is64 = true then some (arenaIntern32 (arenaIntern32 n2 (.effLo stSym.effects.length)).1 (.effHi stSym.effects.length)).2 else none)) := by
                                              refine ⟨by simp [hRegsLen], fun r id hr => ?_⟩
                                              by_cases h11 : r = regA1
                                              · subst h11; decide
                                              · rw [List.getElem?_set_ne (Ne.symm h11)] at hr
                                                by_cases h10 : r = regA0
                                                · subst h10; decide
                                                · rw [List.getElem?_set_ne (Ne.symm h10), clobberCallerSaved_getElem?] at hr
                                                  by_cases hrl : r < stSym.regs.length
                                                  · simp only [hrl, ↓reduceIte, Option.some.injEq] at hr
                                                    cases hcs : isCallerSavedReg r with
                                                    | true => simp [hcs] at hr
                                                    | false =>
                                                        simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hr
                                                        have hg : stSym.regs[r]? = some (some id) := by
                                                          rw [List.getElem?_eq_getElem hrl]
                                                          simpa [List.getD, List.getElem?_eq_getElem hrl] using hr
                                                        exact hRel.hNoSpec.2 r id hg
                                                  · simp [hrl] at hr
                                            have hSaved' : FrameSavedIntact stAfter.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs := by
                                              constructor
                                              · have hA := u32_add_ofNat_toNat (base := frameSp fc) (k := fc.fplan.frameBytes - 4) (by omega)
                                                rw [hFrameUnchanged _ (by omega) (by omega)]; exact hRel.hSaved.1
                                              · intro k r hkr
                                                have hk : k < fc.fplan.savedRegs.length := (List.getElem?_eq_some_iff.mp hkr).1
                                                have hA := u32_add_ofNat_toNat (base := frameSp fc) (k := fc.fplan.frameBytes - 8 - k * 4) (by omega)
                                                rw [hFrameUnchanged _ (by omega) (by omega)]; exact hRel.hSaved.2 k r hkr
                                            have hRelAfter : MachStateRel ctx fc
                                                (arenaIntern32 (arenaIntern32 n2 (.effLo stSym.effects.length)).1 (.effHi stSym.effects.length)).1
                                                ps allEffs
                                                { stSym with
                                                  regs := ((clobberCallerSaved stSym.regs).set regA0
                                                    (some (arenaIntern32 n2 (.effLo stSym.effects.length)).2)).set regA1
                                                    (if cf.retTy.is64 = true then some (arenaIntern32 (arenaIntern32 n2 (.effLo stSym.effects.length)).1 (.effHi stSym.effects.length)).2 else none)
                                                  effects := stSym.effects ++ [.call callee callArgs] }
                                                stAfter linMem' allowS11 :=
                                              { hWF := hi2.2.1
                                                hNoSpec := hNoSpec'
                                                hSpillsL := hRel.hSpillsL
                                                hCode := hEndCode
                                                hLin := hEndLin
                                                hLinLen := hLinLen'
                                                hSp := hEndSp.trans hSpJal
                                                hSaved := hSaved'
                                                hUnsaved := fun r hcs hnc => by
                                                  have hneRa := (calleeSaved_ne_special hcs).2.2.1
                                                  rw [hEndCallee r hcs]
                                                  dsimp only [stJal]
                                                  rw [readReg_writeReg_ne _ _ _ _ hneRa]
                                                  exact hRel.hUnsaved r hcs hnc
                                                hRegs := fun r id hr => by
                                                  by_cases h11 : r = regA1
                                                  · subst h11
                                                    rw [List.getElem?_set_self (by rw [hRegsLen]; decide)] at hr
                                                    cases h64 : cf.retTy.is64 with
                                                    | false => simp [h64] at hr
                                                    | true =>
                                                        simp only [h64, ↓reduceIte, Option.some.injEq] at hr; subst hr
                                                        refine ⟨hi2.2.2.1, ?_⟩
                                                        rw [hEndA1 h64, evalSym32_effHi hi2.2.2.2]
                                                        simp [List.getD, hAllEff]
                                                  · rw [List.getElem?_set_ne (Ne.symm h11)] at hr
                                                    by_cases h10 : r = regA0
                                                    · subst h10
                                                      rw [List.getElem?_set_self (by simp [clobberCallerSaved, hRel.hNoSpec.1]; decide)] at hr
                                                      cases hr
                                                      have hltLo := Nat.lt_of_lt_of_le hi1.2.2.1 hi2.1.1
                                                      refine ⟨hltLo, ?_⟩
                                                      rw [hEndA0, evalSym32_ext hi2.1 _ _ _ _ hi1.2.2.1,
                                                        evalSym32_effLo hi1.2.2.2]
                                                      simp [List.getD, hAllEff]
                                                    · rw [List.getElem?_set_ne (Ne.symm h10), clobberCallerSaved_getElem?] at hr
                                                      by_cases hrl : r < stSym.regs.length
                                                      · simp only [hrl, ↓reduceIte, Option.some.injEq] at hr
                                                        cases hcs : isCallerSavedReg r with
                                                        | true => simp [hcs] at hr
                                                        | false =>
                                                            simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hr
                                                            have hg : stSym.regs[r]? = some (some id) := by
                                                              rw [List.getElem?_eq_getElem hrl]
                                                              simpa [List.getD, List.getElem?_eq_getElem hrl] using hr
                                                            rcases hRel.hNoSpec.2 r id hg with ⟨hr32, hr0, hrSp, hrGp, hrTp⟩
                                                            have hCallee : isCalleeSavedReg r = true := by
                                                              rcases caller_or_callee_of_nonSpecial hr32 hr0 hrSp hrGp hrTp with hc | hc
                                                              · rw [hc] at hcs; cases hcs
                                                              · exact hc
                                                            have hneRa := (calleeSaved_ne_special hCallee).2.2.1
                                                            rcases hRelExt.hRegs r id hg with ⟨hid, hreg⟩
                                                            refine ⟨hid, ?_⟩
                                                            rw [hEndCallee r hCallee]
                                                            dsimp only [stJal]
                                                            rw [readReg_writeReg_ne _ _ _ _ hneRa]
                                                            exact hreg
                                                      · simp [hrl] at hr
                                                hSpills := fun s id hs' => by
                                                  rcases hRelExt.hSpills s id hs' with ⟨hlt, hrm⟩
                                                  have hsl : s < fc.fplan.spillSlots := by
                                                    have := (List.getElem?_eq_some_iff.mp hs').1; rw [hRel.hSpillsL] at this; exact this
                                                  have hA := u32_add_ofNat_toNat (base := frameSp fc) (k := s * 4) (by omega)
                                                  exact ⟨hlt, by rw [hFrameUnchanged _ (by omega) (by omega)]; exact hrm⟩
                                                hS11 := fun hm ha => by
                                                  have hcs11 : isCalleeSavedReg regS11 = true := by decide
                                                  rw [hEndCallee regS11 hcs11]
                                                  dsimp only [stJal]
                                                  rw [readReg_writeReg_ne _ _ _ _ (by decide : regS11 ≠ regRa)]
                                                  exact hRel.hS11 hm ha }
                                            refine Or.inl ⟨1 + stepsCall, stAfter, linMem', min remFuel fuel', by omega,
                                              runInCode_trans (runInCode_single hPcLo hPcHi hJalStep (fun _ _ _ => rfl)) hRunCall,
                                              hEndPc.trans hRaJal, hRelAfter,
                                              by rw [List.length_append]; exact hExecTail, hEndOut2⟩
                                        ·   rw [hcf] at hcf'; cases hcf'
                                            rw [hb0] at hcb0'; cases hcb0'
                                            have hTargBytesEq : UInt32.ofNat pcIdx * 4 + sext21 imm21 =
                                                UInt32.ofNat cfplan.entryIdx * 4 := by
                                              have hR := u32_ofNat_mul4 ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4)
                                              rw [hcfEntry, hR]
                                              apply u32_eq_of_toNat_eq
                                              have hdiv : 4 * ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4) =
                                                  (UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat := by omega
                                              have hlt : (UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat < 4294967296 :=
                                                (UInt32.ofNat pcIdx * 4 + sext21 imm21).toBitVec.isLt
                                              have h4 : (UInt32.ofNat (4 * ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4))).toNat =
                                                  (4 * ((UInt32.ofNat pcIdx * 4 + sext21 imm21).toNat / 4)) % 4294967296 := rfl
                                              rw [h4, hdiv, Nat.mod_eq_of_lt hlt]
                                            have hTargPc : st.pc + sext21 imm21 = idxPc ctx cfplan.entryIdx := by
                                              rw [hPc]; exact idxPc_add_delta ctx hTargBytesEq
                                            have hEntryLt : cfplan.entryIdx < ctx.prog.length := by
                                              rw [hcfEntry]; exact hTargLt
                                            have hTargMod4 : (st.pc + sext21 imm21).toNat % 4 = 0 := by
                                              rw [hTargPc, idxPc_toNat_lt ctx hEntryLt]; have := ctx.hBaseAlign; omega
                                            let stJal : MachineState :=
                                              { st with regs := writeReg st regRa (st.pc + 4),
                                                        pc := idxPc ctx cfplan.entryIdx, steps := st.steps + 1 }
                                            have hJalStep : stepUnified st = .ok stJal := by
                                              rw [hStepUnif]; dsimp only [stepInstr]
                                              rw [hTargMod4]; simp [hTargPc, stJal]
                                            have hSpJal : readReg stJal regSp = frameSp fc := by
                                              dsimp only [stJal]
                                              rw [readReg_writeReg_ne _ _ _ _ (by decide : regSp ≠ regRa)]
                                              exact hRel.hSp
                                            have hRaJal : readReg stJal regRa = idxPc ctx (pcIdx + 1) := by
                                              dsimp only [stJal]
                                              rw [readReg_writeReg_self _ _ _ (by decide : regRa ≠ 0), hNextPc]
                                            have hRaAlign : (readReg stJal regRa).toNat % 4 = 0 := by
                                              rw [hRaJal]
                                              by_cases hlt1 : pcIdx + 1 < ctx.prog.length
                                              · rw [idxPc_toNat_lt ctx hlt1]; have := ctx.hBaseAlign; omega
                                              · have heq : pcIdx + 1 = ctx.prog.length := by omega
                                                have h1 : idxPc ctx ctx.prog.length = ctx.basePc + UInt32.ofNat (4 * ctx.prog.length) := by
                                                  unfold idxPc; rw [u32_ofNat_mul4]
                                                rw [heq, h1, UInt32.toNat_add]
                                                have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
                                                have h4p : (UInt32.ofNat (4 * ctx.prog.length)).toNat = 4 * ctx.prog.length :=
                                                  Nat.mod_eq_of_lt (by have := ctx.hCodeLen; omega)
                                                rw [h232, h4p]
                                                have hsum : ctx.basePc.toNat + 4 * ctx.prog.length ≤ 4294967296 := by
                                                  have := ctx.hBaseBound; omega
                                                by_cases hlt2 : ctx.basePc.toNat + 4 * ctx.prog.length < 4294967296
                                                · rw [Nat.mod_eq_of_lt hlt2]; have := ctx.hBaseAlign; omega
                                                · have heq2 : ctx.basePc.toNat + 4 * ctx.prog.length = 4294967296 := by omega
                                                  rw [heq2, Nat.mod_self]
                                            let childBudget := fc.stackBudget - fc.fplan.frameBytes
                                            have hChildLo : (readReg stJal regSp).toNat - childBudget =
                                                fc.initSp.toNat - fc.stackBudget := by
                                              rw [hSpJal]; omega
                                            have hChildLe : childBudget ≤ (readReg stJal regSp).toNat := by
                                              rw [hSpJal]; omega
                                            have hMemBaseA0 : ctx.m.memSize > 0 → readReg stJal regA0 = ctx.memBase := by
                                              intro hm
                                              dsimp only [stJal]
                                              rw [readReg_writeReg_ne _ _ _ _ (by decide : regA0 ≠ regRa)]
                                              have h1 : a0Ok = true := by
                                                simp only [hm, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.1
                                              exact ha0Mb h1
                                            have hFlatArgsJal :
                                                ∀ (k : Nat) (w : UInt32), (flattenU64Args cf entryBlock.params args64)[k]? = some w →
                                                  readReg stJal ((if ctx.m.memSize > 0 then regA1 else regA0) + k) = w := by
                                              intro k w hk
                                              rw [hFlatEq, List.getElem?_map] at hk
                                              cases hg : callArgs[k]? with
                                              | none => simp [hg] at hk
                                              | some id =>
                                                  simp only [hg, Option.map_some, Option.some.injEq] at hk
                                                  rcases hTailGet k id hg with ⟨hid2, hregk⟩
                                                  have hneRa : (if ctx.m.memSize > 0 then regA1 else regA0) + k ≠ regRa := by
                                                    unfold regA1 regA0 regRa; split <;> omega
                                                  dsimp only [stJal]
                                                  rw [readReg_writeReg_ne _ _ _ _ hneRa]
                                                  have hregk' : readReg st ((if ctx.m.memSize > 0 then regA1 else regA0) + k) =
                                                      evalSym32 n2 ctx.memBase ps allEffs id := by
                                                    simpa using hregk
                                                  rw [hregk', ← hk]
                                                  exact (evalSym32_ext (sym32ArenaExt_trans hi1.1 (sym32ArenaExt_trans hi2.1 hExtFinal))
                                                    ctx.memBase ps allEffs id hid2).symm
                                            rcases hCallTrapIH hOptNone (fuel' + 1) (by omega) callee cf cfplan entryBlock args64
                                                linMem stJal childBudget
                                                hcf hcfp hb0 hArgsLen hArgsMask hRel.hLinLen hEvCallee
                                                hRel.hCode hRel.hLin rfl
                                                (by rw [hSpJal]; exact hProProps.2.2.2.2.2.2.2.2) hRaAlign
                                                hChildLe hCallPeak
                                                (fun a ha => fc.hCodeStack a ⟨ha.1, ha.2.1, by omega, by rw [hSpJal] at ha; omega⟩)
                                                (fun a ha => fc.hMemStack a ⟨ha.1, ha.2.1, by omega, by rw [hSpJal] at ha; omega⟩)
                                                hMemBaseA0 hFlatArgsJal with
                                              ⟨stepsCall, trapPc, stFinal, hTAl, hTLo, hTHi, hRunCall, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
                                            have hTOut2 : MemEqOutside2 stFinal.mem st.mem
                                                (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
                                                ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
                                              rw [hChildLo, hSpJal] at hTOut
                                              exact memEqOutside2_mono_left hTOut (Nat.le_refl _) (by omega)
                                            exact Or.inr ⟨hOptNone, 1 + stepsCall, trapPc, stFinal, hTAl, hTLo, hTHi,
                                              runInCode_trans (runInCode_single hPcLo hPcHi hJalStep (fun _ _ _ => rfl)) hRunCall,
                                              hTPc, hTCode, hTOut2, hTWord, hTDec, hTPark⟩
                              cases hr0 : readSymReg nodes stSym regA0 with
                              | none =>
                                  simp only [hr0] at hStep
                                  exact hAfterA0 nodes false (sym32ArenaExt_refl nodes) hRel.hWF (fun h => by cases h) hStep
                              | some p0 =>
                                  rcases p0 with ⟨na, id⟩; simp only [hr0] at hStep
                                  rcases readSymReg_spec hRel hr0 with ⟨he0, hwf0, _, hva0⟩
                                  exact hAfterA0 na (na[id]? == some .memBase) he0 hwf0
                                    (fun hok => by rw [hva0, evalSym32_memBase (beq_iff_eq.mp hok)]) hStep
  | _ => simp [symStepInstr] at hStep

private theorem symStepInstr_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel)
    {nodes n1 nFinal : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym stSym1 : SymMachState} {st : MachineState} {linMem linMemEnd : List UInt8}
    {allowEffects allowS11 : Bool} {pcIdx : Nat} {ins : Instr}
    {remEffs tailEffs : List MachEffect} {fuelCur fuelEnd : Nat}
    (hFuelLe : fuelCur ≤ maxFuel)
    (hExtFinal : Sym32ArenaExt n1 nFinal)
    (hProgAt : ctx.prog[pcIdx]? = some ins)
    (hPc : st.pc = idxPc ctx pcIdx)
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hStep : symStepInstr nodes ctx.m ctx.plan fc.fplan ctx.prog.length pcIdx ins allowEffects allowS11 stSym = some (n1, stSym1))
    (hEffSplit : stSym.effects ++ remEffs = stSym1.effects ++ tailEffs)
    (hExec : ExecMachEffects (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
      ctx.m nFinal ctx.memBase ps allEffs stSym.effects.length remEffs linMem fuelCur linMemEnd fuelEnd) :
    ∃ (steps : Nat) (st' : MachineState) (linMem' : List UInt8) (fuel' : Nat),
      fuel' ≤ fuelCur ∧
      RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
      st'.pc = idxPc ctx (pcIdx + 1) ∧
      MachStateRel ctx fc n1 ps allEffs stSym1 st' linMem' allowS11 ∧
      ExecMachEffects (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
        ctx.m nFinal ctx.memBase ps allEffs stSym1.effects.length tailEffs linMem' fuel' linMemEnd fuelEnd ∧
      MemEqOutside2 st'.mem st.mem
        (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  rcases symStepInstr_sim_gen (optEnd := some (linMemEnd, fuelEnd)) hCallIH (fun h => by cases h)
      hFuelLe hExtFinal hProgAt hPc hRel hStep hEffSplit hExec with hOk | ⟨hNone, _⟩
  · exact hOk
  · cases hNone

private theorem symExecRangeAux_sim_trap {ctx : ProgCtx} {fc : FrameCtx ctx}
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel) (hCallTrapIH : FuncTrappedAt ctx maxFuel)
    {nFinal : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {allowEffects allowS11 : Bool} :
    ∀ (rem cur : Nat) (nodes nEnd : List Sym32) (stSym stSymEnd : SymMachState)
      (st : MachineState) (linMem : List UInt8) (remEffs : List MachEffect) (fuelCur : Nat),
      fuelCur ≤ maxFuel →
      Sym32ArenaExt nEnd nFinal →
      st.pc = idxPc ctx cur →
      MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11 →
      symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog allowEffects allowS11 nodes cur rem stSym = some (nEnd, stSymEnd) →
      stSymEnd.effects = stSym.effects ++ remEffs →
      ExecMachEffectsTrap (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
        ctx.m nFinal ctx.memBase ps allEffs stSym.effects.length remEffs linMem fuelCur →
      TrappedOutcome ctx fc st
  | 0, cur, nodes, nEnd, stSym, stSymEnd, st, linMem, remEffs, fuelCur, _, _, _, _, hExecR, hEffEq, hMachEff => by
      simp only [symExecRangeAux, Option.some.injEq, Prod.mk.injEq] at hExecR
      rcases hExecR with ⟨rfl, rfl⟩
      have hNil : remEffs = [] := List.append_cancel_left (hEffEq.symm.trans (List.append_nil stSym.effects).symm)
      subst hNil; cases hMachEff
  | rem + 1, cur, nodes, nEnd, stSym, stSymEnd, st, linMem, remEffs, fuelCur, hFuelLe, hExtF, hPc, hRel, hExecR, hEffEq, hMachEff => by
      simp only [symExecRangeAux] at hExecR
      cases hProg : ctx.prog[cur]? with
      | none => simp [hProg] at hExecR
      | some ins =>
          simp only [hProg] at hExecR
          cases hSt1 : symStepInstr nodes ctx.m ctx.plan fc.fplan ctx.prog.length cur ins allowEffects allowS11 stSym with
          | none => simp [hSt1] at hExecR
          | some p1 =>
              rcases p1 with ⟨n1, stSym1⟩; simp only [hSt1] at hExecR
              rcases symStepInstr_wf_ext (symMachStateWF_of_rel hRel) hSt1 with ⟨_, hwf1, _, _, _⟩
              rcases symExecRangeAux_wf_ext rem (cur + 1) n1 nEnd stSym1 stSymEnd hwf1 hExecR with
                ⟨he1End, _, tailEffs, hTailEq, _⟩
              have hEffSplit : stSym.effects ++ remEffs = stSym1.effects ++ tailEffs :=
                hEffEq.symm.trans hTailEq
              rcases symStepInstr_sim_gen (optEnd := none) hCallIH (fun _ => hCallTrapIH)
                  hFuelLe (sym32ArenaExt_trans he1End hExtF) hProg hPc hRel hSt1 hEffSplit hMachEff with
                hStepOk | ⟨_, hTrap⟩
              · rcases hStepOk with ⟨s1, st1, linMem1, fuel1, hFuel1, hRun1, hPc1, hRel1, hMach1, hOut1⟩
                rcases symExecRangeAux_sim_trap hCallIH hCallTrapIH rem (cur + 1) n1 nEnd stSym1 stSymEnd st1 linMem1 tailEffs fuel1
                    (Nat.le_trans hFuel1 hFuelLe) hExtF hPc1 hRel1 hExecR hTailEq hMach1 with
                  ⟨s2, trapPc, stF, hTAl, hTLo, hTHi, hRun2, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
                exact ⟨s1 + s2, trapPc, stF, hTAl, hTLo, hTHi, runInCode_trans hRun1 hRun2,
                  hTPc, hTCode, memEqOutside2_trans hTOut hOut1, hTWord, hTDec, hTPark⟩
              · exact hTrap

private theorem symExecRange_sim_trap {ctx : ProgCtx} {fc : FrameCtx ctx}
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel) (hCallTrapIH : FuncTrappedAt ctx maxFuel)
    {nodes nEnd nFinal : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {allowEffects allowS11 : Bool} {cur endIdx : Nat}
    {stSym stSymEnd : SymMachState} {st : MachineState} {linMem : List UInt8}
    {remEffs : List MachEffect} {fuelCur : Nat}
    (hFuelLe : fuelCur ≤ maxFuel)
    (hExtFinal : Sym32ArenaExt nEnd nFinal)
    (hPc : st.pc = idxPc ctx cur)
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hExecR : symExecRange nodes ctx.m ctx.plan fc.fplan ctx.prog cur endIdx allowEffects allowS11 stSym = some (nEnd, stSymEnd))
    (hEffEq : stSymEnd.effects = stSym.effects ++ remEffs)
    (hMachEff : ExecMachEffectsTrap (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
      ctx.m nFinal ctx.memBase ps allEffs stSym.effects.length remEffs linMem fuelCur) :
    TrappedOutcome ctx fc st :=
  symExecRangeAux_sim_trap hCallIH hCallTrapIH (endIdx - cur) cur nodes nEnd stSym stSymEnd st linMem remEffs fuelCur
    hFuelLe hExtFinal hPc hRel hExecR hEffEq hMachEff

/-- Multi-instruction range symbolic simulation (`symExecRangeAux`). -/
private theorem symExecRangeAux_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel)
    {nFinal : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {allowEffects allowS11 : Bool} {linMemEnd : List UInt8} {fuelEnd : Nat} :
    ∀ (rem cur : Nat) (nodes nEnd : List Sym32) (stSym stSymEnd : SymMachState)
      (st : MachineState) (linMem : List UInt8) (remEffs : List MachEffect) (fuelCur : Nat),
      fuelCur ≤ maxFuel →
      Sym32ArenaExt nEnd nFinal →
      st.pc = idxPc ctx cur →
      MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11 →
      symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog allowEffects allowS11 nodes cur rem stSym = some (nEnd, stSymEnd) →
      stSymEnd.effects = stSym.effects ++ remEffs →
      ExecMachEffects (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
        ctx.m nFinal ctx.memBase ps allEffs stSym.effects.length remEffs linMem fuelCur linMemEnd fuelEnd →
      ∃ (steps : Nat) (st' : MachineState),
        RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
        st'.pc = idxPc ctx (cur + rem) ∧
        MachStateRel ctx fc nEnd ps allEffs stSymEnd st' linMemEnd allowS11 ∧
        MemEqOutside2 st'.mem st.mem
          (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
  | 0, cur, nodes, nEnd, stSym, stSymEnd, st, linMem, remEffs, fuelCur, _, _, hPc, hRel, hExecR, hEffEq, hMachEff => by
      simp only [symExecRangeAux, Option.some.injEq, Prod.mk.injEq] at hExecR
      rcases hExecR with ⟨rfl, rfl⟩
      have hNil : remEffs = [] := by
        exact List.append_cancel_left (hEffEq.symm.trans (List.append_nil stSym.effects).symm)
      subst hNil
      cases hMachEff with
      | nil =>
          exact ⟨0, st, .zero st, by simpa using hPc, hRel, memEqOutside2_refl _ _ _ _ _⟩
  | rem + 1, cur, nodes, nEnd, stSym, stSymEnd, st, linMem, remEffs, fuelCur, hFuelLe, hExtF, hPc, hRel, hExecR, hEffEq, hMachEff => by
      simp only [symExecRangeAux] at hExecR
      cases hProg : ctx.prog[cur]? with
      | none => simp [hProg] at hExecR
      | some ins =>
          simp only [hProg] at hExecR
          cases hSt1 : symStepInstr nodes ctx.m ctx.plan fc.fplan ctx.prog.length cur ins allowEffects allowS11 stSym with
          | none => simp [hSt1] at hExecR
          | some p1 =>
              rcases p1 with ⟨n1, stSym1⟩; simp only [hSt1] at hExecR
              rcases symStepInstr_wf_ext (symMachStateWF_of_rel hRel) hSt1 with ⟨_, hwf1, _, _, _⟩
              rcases symExecRangeAux_wf_ext rem (cur + 1) n1 nEnd stSym1 stSymEnd hwf1 hExecR with
                ⟨he1End, _, tailEffs, hTailEq, _⟩
              have hEffSplit : stSym.effects ++ remEffs = stSym1.effects ++ tailEffs :=
                hEffEq.symm.trans hTailEq
              rcases symStepInstr_sim hCallIH hFuelLe (sym32ArenaExt_trans he1End hExtF)
                  hProg hPc hRel hSt1 hEffSplit hMachEff with
                ⟨s1, st1, linMem1, fuel1, hFuel1, hRun1, hPc1, hRel1, hMach1, hOut1⟩
              rcases symExecRangeAux_sim hCallIH rem (cur + 1) n1 nEnd stSym1 stSymEnd st1 linMem1 tailEffs fuel1
                  (Nat.le_trans hFuel1 hFuelLe) hExtF hPc1 hRel1 hExecR hTailEq hMach1 with
                ⟨s2, st2, hRun2, hPc2, hRel2, hOut2⟩
              refine ⟨s1 + s2, st2, runInCode_trans hRun1 hRun2, by rw [hPc2, show cur + 1 + rem = cur + (rem + 1) by omega],
                hRel2, memEqOutside2_trans hOut2 hOut1⟩

private theorem symExecRange_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel)
    {nodes nEnd nFinal : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {allowEffects allowS11 : Bool} {cur endIdx : Nat}
    {stSym stSymEnd : SymMachState} {st : MachineState} {linMem linMemEnd : List UInt8}
    {remEffs : List MachEffect} {fuelCur fuelEnd : Nat}
    (hCurLe : cur ≤ endIdx)
    (hFuelLe : fuelCur ≤ maxFuel)
    (hExtFinal : Sym32ArenaExt nEnd nFinal)
    (hPc : st.pc = idxPc ctx cur)
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hExecR : symExecRange nodes ctx.m ctx.plan fc.fplan ctx.prog cur endIdx allowEffects allowS11 stSym = some (nEnd, stSymEnd))
    (hEffEq : stSymEnd.effects = stSym.effects ++ remEffs)
    (hMachEff : ExecMachEffects (planFrameWeight ctx.plan) (fc.stackBudget - fc.fplan.frameBytes)
      ctx.m nFinal ctx.memBase ps allEffs stSym.effects.length remEffs linMem fuelCur linMemEnd fuelEnd) :
    ∃ (steps : Nat) (st' : MachineState),
      RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
      st'.pc = idxPc ctx endIdx ∧
      MachStateRel ctx fc nEnd ps allEffs stSymEnd st' linMemEnd allowS11 ∧
      MemEqOutside2 st'.mem st.mem
        (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  rcases symExecRangeAux_sim hCallIH (endIdx - cur) cur nodes nEnd stSym stSymEnd st linMem remEffs fuelCur
      hFuelLe hExtFinal hPc hRel hExecR hEffEq hMachEff with
    ⟨steps, st', hRun, hPc', hRel', hOut⟩
  exact ⟨steps, st', hRun, by rw [hPc', show cur + (endIdx - cur) = endIdx by omega], hRel', hOut⟩

/-- Specialization of `symExecRange_sim` for pure effect-free move slices (`allowEffects = false`). -/
private theorem symExecRange_pure_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes nEnd : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {allowS11 : Bool} {cur endIdx : Nat}
    {stSym stSymEnd : SymMachState} {st : MachineState} {linMem : List UInt8}
    (hCurLe : cur ≤ endIdx)
    (hPc : st.pc = idxPc ctx cur)
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11)
    (hExecR : symExecRange nodes ctx.m ctx.plan fc.fplan ctx.prog cur endIdx false allowS11 stSym = some (nEnd, stSymEnd)) :
    Sym32ArenaExt nodes nEnd ∧ stSymEnd.effects = stSym.effects ∧
    ∃ (steps : Nat) (st' : MachineState),
      RunInCode ctx.basePc ctx.codeBytes.length steps st st' ∧
      st'.pc = idxPc ctx endIdx ∧
      MachStateRel ctx fc nEnd ps allEffs stSymEnd st' linMem allowS11 ∧
      MemEqOutside2 st'.mem st.mem
        (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog false allowS11 nodes cur (endIdx - cur) stSym =
      some (nEnd, stSymEnd) := hExecR
  rcases symExecRangeAux_wf_ext (endIdx - cur) cur nodes nEnd stSym stSymEnd (symMachStateWF_of_rel hRel) hExecAux with
    ⟨hExt, _, addE, hEffEq, hNoEff⟩
  have hNil := hNoEff rfl; subst hNil
  have hCallZero : FuncCorrectAt ctx 0 := by
    intro fuel hle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEv
    have hz : fuel = 0 := by omega
    subst hz; simp [evalFuncV2] at hEv
  have hRes := symExecRange_sim hCallZero
    (nFinal := nEnd) (remEffs := []) (fuelCur := 0) (fuelEnd := 0)
    hCurLe (Nat.le_refl 0) (sym32ArenaExt_refl nEnd) hPc hRel hExecR hEffEq (.nil _ linMem 0)
  exact ⟨hExt, by simpa using hEffEq, hRes⟩

/-! ## 4. Parameter Locations, Edge Slices, Prologue/Epilogue, and Main Gate 2 Soundness Theorem -/

private theorem idxPc_aligned (ctx : ProgCtx) {idx : Nat} (hle : idx ≤ ctx.prog.length) :
    (idxPc ctx idx).toNat % 4 = 0 := by
  by_cases hlt : idx < ctx.prog.length
  · rw [idxPc_toNat_lt ctx hlt]; have := ctx.hBaseAlign; omega
  · have heq : idx = ctx.prog.length := by omega
    have hCodeLen := progCtx_codeBytes_len ctx
    have h1 : idxPc ctx ctx.prog.length = ctx.basePc + UInt32.ofNat (4 * ctx.prog.length) := by
      unfold idxPc; rw [u32_ofNat_mul4]
    rw [heq, h1, UInt32.toNat_add]
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    have h4p : (UInt32.ofNat (4 * ctx.prog.length)).toNat = 4 * ctx.prog.length :=
      Nat.mod_eq_of_lt (by have := ctx.hCodeLen; omega)
    rw [h232, h4p]
    have hsum : ctx.basePc.toNat + 4 * ctx.prog.length ≤ 4294967296 := by
      have := ctx.hBaseBound; omega
    by_cases hlt2 : ctx.basePc.toNat + 4 * ctx.prog.length < 4294967296
    · rw [Nat.mod_eq_of_lt hlt2]; have := ctx.hBaseAlign; omega
    · have heq2 : ctx.basePc.toNat + 4 * ctx.prog.length = 4294967296 := by omega
      rw [heq2, Nat.mod_self]

/-- Concrete machine state holds the low/high 32-bit words of `vals` at parameter locations `locs`. -/
def LocsHoldValues (fsp : UInt32) (st : MachineState) : List ValLoc → List UInt64 → Prop
  | [], [] => True
  | loc :: locs, v :: vs =>
      (match loc with
       | .reg32 r => readReg st r = lo32 v
       | .spill32 s => readWordLE st.mem (fsp + UInt32.ofNat (s * 4)) = some (lo32 v)
       | .reg64 rlo rhi => readReg st rlo = lo32 v ∧ readReg st rhi = hi32 v
       | .spill64 s =>
           readWordLE st.mem (fsp + UInt32.ofNat (s * 4)) = some (lo32 v) ∧
           readWordLE st.mem (fsp + UInt32.ofNat ((s + 1) * 4)) = some (hi32 v)) ∧
      LocsHoldValues fsp st locs vs
  | _, _ => False

private theorem checkLocsMatchPairs_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8} {allowS11 : Bool}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem allowS11) :
    ∀ (locs : List ValLoc) (pairs : List (Nat × Nat)) (vals : List UInt64),
      checkLocsMatchPairs stSym locs pairs = true →
      pairs.length = vals.length →
      (∀ (j : Nat) (v : UInt64) (lo hi : Nat),
        vals[j]? = some v → pairs[j]? = some (lo, hi) →
        evalSym32 nodes ctx.memBase ps allEffs lo = lo32 v ∧
        evalSym32 nodes ctx.memBase ps allEffs hi = hi32 v) →
      LocsHoldValues (frameSp fc) st locs vals
  | [], [], [], _, _, _ => trivial
  | [], [], _ :: _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hchk, _, _ => by simp [checkLocsMatchPairs] at hchk
  | _ :: _, [], _, hchk, _, _ => by simp [checkLocsMatchPairs] at hchk
  | _ :: _, _ :: _, [], _, hlen, _ => by simp at hlen
  | loc :: locs, (elo, ehi) :: pairs, v :: vs, hchk, hlen, hp => by
      simp only [checkLocsMatchPairs, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hok, hrest⟩
      have h0 := hp 0 v elo ehi rfl rfl
      have htail := checkLocsMatchPairs_sim hRel locs pairs vs hrest (by simp at hlen; omega)
        (fun j v' lo hi hv hj => hp (j + 1) v' lo hi hv hj)
      refine ⟨?_, htail⟩
      cases loc with
      | reg32 r =>
          simp only [beq_iff_eq] at hok
          dsimp only; rw [(hRel.hRegs r elo hok).2, h0.1]
      | spill32 s =>
          simp only [beq_iff_eq] at hok
          dsimp only; rw [(hRel.hSpills s elo hok).2, h0.1]
      | reg64 rlo rhi =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact ⟨by rw [(hRel.hRegs rlo elo hok.1).2, h0.1],
                 by rw [(hRel.hRegs rhi ehi hok.2).2, h0.2]⟩
      | spill64 s =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact ⟨by rw [(hRel.hSpills s elo hok.1).2, h0.1],
                 by rw [(hRel.hSpills (s + 1) ehi hok.2).2, h0.2]⟩

private theorem initParamLocs_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {st : MachineState} {linMem : List UInt8} :
    ∀ (params : List Nat) (locs : List ValLoc) (idx : Nat)
      (nodes nEnd : List Sym32) (stSym stSymEnd : SymMachState),
      MachStateRel ctx fc nodes ps allEffs stSym st linMem false →
      LocsHoldValues (frameSp fc) st locs (ps.drop idx) →
      initParamLocs fc.f fc.fplan (decide (ctx.m.memSize > 0)) nodes params locs idx stSym = some (nEnd, stSymEnd) →
      Sym32ArenaExt nodes nEnd ∧ stSymEnd.effects = stSym.effects ∧
      MachStateRel ctx fc nEnd ps allEffs stSymEnd st linMem false
  | [], [], _, nodes, nEnd, stSym, stSymEnd, hRel, _, h => by
      simp only [initParamLocs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨sym32ArenaExt_refl nodes, rfl, hRel⟩
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [initParamLocs] at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [initParamLocs] at h
  | p :: params, loc :: locs, idx, nodes, nEnd, stSym, stSymEnd, hRel, hLocs, h => by
      have hDrop : ∃ v vs, ps.drop idx = v :: vs ∧ ps[idx]? = some v ∧ ps.drop (idx + 1) = vs := by
        cases hd : ps.drop idx with
        | nil => rw [hd] at hLocs; exact False.elim hLocs
        | cons v vs =>
            have hlt : idx < ps.length :=
              Nat.lt_of_not_ge (fun hge => by rw [List.drop_eq_nil_of_le hge] at hd; cases hd)
            have hget : ps[idx]? = some v := by
              have h1 : (ps.drop idx)[0]? = ps[idx + 0]? := List.getElem?_drop
              simp only [Nat.add_zero, hd, List.getElem?_cons_zero] at h1
              exact h1.symm
            have hdrop1 : ps.drop (idx + 1) = vs := by
              have h1 : (ps.drop idx).drop 1 = ps.drop (idx + 1) := List.drop_drop
              rw [← h1, hd]; rfl
            exact ⟨v, vs, rfl, hget, hdrop1⟩
      rcases hDrop with ⟨v, vs, hDropEq, hPsIdx, hDropSucc⟩
      rw [hDropEq] at hLocs
      rcases hLocs with ⟨hLoc0, hLocTail⟩
      simp only [initParamLocs] at h
      cases hty : fc.f.valueTypes[p]? with
      | none => simp [hty] at h
      | some ty =>
          simp only [hty] at h
          cases hcv : checkLocValid loc ty fc.fplan (decide (ctx.m.memSize > 0)) with
          | false => simp [hcv] at h
          | true =>
              simp only [hcv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              have hiLo := arenaIntern32_spec hRel.hWF (nd := .paramLo idx) trivial
              have hRel1 := machStateRel_ext hiLo.1 hiLo.2.1 hRel
              have hEvalLo : evalSym32 (arenaIntern32 nodes (.paramLo idx)).1 ctx.memBase ps allEffs
                  (arenaIntern32 nodes (.paramLo idx)).2 = lo32 v := by
                rw [evalSym32_paramLo hiLo.2.2.2]; simp [List.getD, hPsIdx]
              cases loc with
              | reg32 r =>
                  simp only [checkLocValid] at hcv
                  cases h64 : ty.is64 with
                  | true => simp [h64] at hcv
                  | false =>
                      simp only [h64, Bool.and_eq_true, bne_iff_ne] at hcv
                      rcases regWritable_props hcv.2 hcv.1 with ⟨hr32, hrSp, _, hrGp, hrTp, _, _⟩
                      cases hgr : stSym.regs[r]? with
                      | none => simp [hgr] at h
                      | some o =>
                          cases o with
                          | some _ => simp [hgr] at h
                          | none =>
                              simp only [hgr] at h
                              have hRelNext : MachStateRel ctx fc (arenaIntern32 nodes (.paramLo idx)).1 ps allEffs
                                  { stSym with regs := stSym.regs.set r (some (arenaIntern32 nodes (.paramLo idx)).2) }
                                  st linMem false :=
                                { hRel1 with
                                  hNoSpec := ⟨by simp [hRel.hNoSpec.1], fun r' id hr' => by
                                    by_cases he : r' = r
                                    · subst he; exact ⟨hr32, hcv.1, hrSp, hrGp, hrTp⟩
                                    · rw [List.getElem?_set_ne (Ne.symm he)] at hr'; exact hRel.hNoSpec.2 r' id hr'⟩
                                  hRegs := fun r' id hr' => by
                                    by_cases he : r' = r
                                    · subst he
                                      rw [List.getElem?_set_self (by rw [hRel.hNoSpec.1]; exact hr32)] at hr'; cases hr'
                                      exact ⟨hiLo.2.2.1, hLoc0.trans hEvalLo.symm⟩
                                    · rw [List.getElem?_set_ne (Ne.symm he)] at hr'; exact hRel1.hRegs r' id hr' }
                              rcases initParamLocs_sim params locs (idx + 1) _ nEnd _ stSymEnd hRelNext
                                  (by rw [hDropSucc]; exact hLocTail) h with ⟨heRest, hEffRest, hRelEnd⟩
                              exact ⟨sym32ArenaExt_trans hiLo.1 heRest, hEffRest, hRelEnd⟩
              | spill32 s =>
                  simp only [checkLocValid] at hcv
                  cases h64 : ty.is64 with
                  | true => simp [h64] at hcv
                  | false =>
                      simp only [h64, decide_eq_true_eq] at hcv
                      cases hgs : stSym.spills[s]? with
                      | none => simp [hgs] at h
                      | some o =>
                          cases o with
                          | some _ => simp [hgs] at h
                          | none =>
                              simp only [hgs] at h
                              have hRelNext : MachStateRel ctx fc (arenaIntern32 nodes (.paramLo idx)).1 ps allEffs
                                  { stSym with spills := stSym.spills.set s (some (arenaIntern32 nodes (.paramLo idx)).2) }
                                  st linMem false :=
                                { hRel1 with
                                  hSpillsL := by simp [hRel.hSpillsL]
                                  hSpills := fun s' id hs' => by
                                    by_cases he : s' = s
                                    · subst he
                                      rw [List.getElem?_set_self (by rw [hRel.hSpillsL]; exact hcv)] at hs'; cases hs'
                                      exact ⟨hiLo.2.2.1, by rw [hLoc0, hEvalLo]⟩
                                    · rw [List.getElem?_set_ne (Ne.symm he)] at hs'; exact hRel1.hSpills s' id hs' }
                              rcases initParamLocs_sim params locs (idx + 1) _ nEnd _ stSymEnd hRelNext
                                  (by rw [hDropSucc]; exact hLocTail) h with ⟨heRest, hEffRest, hRelEnd⟩
                              exact ⟨sym32ArenaExt_trans hiLo.1 heRest, hEffRest, hRelEnd⟩
              | reg64 rlo rhi =>
                  simp only [checkLocValid] at hcv
                  cases h64 : ty.is64 with
                  | false => simp [h64] at hcv
                  | true =>
                      simp only [h64, Bool.and_eq_true, bne_iff_ne] at hcv
                      rcases regWritable_props hcv.1.2 hcv.1.1.1.1 with ⟨hrlo32, hrloSp, _, hrloGp, hrloTp, _, _⟩
                      rcases regWritable_props hcv.2 hcv.1.1.1.2 with ⟨hrhi32, hrhiSp, _, hrhiGp, hrhiTp, _, _⟩
                      have hneLH : rlo ≠ rhi := hcv.1.1.2
                      cases hgl : stSym.regs[rlo]? with
                      | none => simp [hgl] at h
                      | some ol =>
                          cases ol with
                          | some _ => simp [hgl] at h
                          | none =>
                              cases hgh : stSym.regs[rhi]? with
                              | none => simp [hgl, hgh] at h
                              | some oh =>
                                  cases oh with
                                  | some _ => simp [hgl, hgh] at h
                                  | none =>
                                      simp only [hgl, hgh] at h
                                      have hiHi := arenaIntern32_spec hiLo.2.1 (nd := .paramHi idx) trivial
                                      have hRel2 := machStateRel_ext hiHi.1 hiHi.2.1 hRel1
                                      have hEvalLo2 : evalSym32 (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1
                                          ctx.memBase ps allEffs (arenaIntern32 nodes (.paramLo idx)).2 = lo32 v := by
                                        rw [evalSym32_ext hiHi.1 _ _ _ _ hiLo.2.2.1, hEvalLo]
                                      have hEvalHi : evalSym32 (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1
                                          ctx.memBase ps allEffs (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).2 = hi32 v := by
                                        rw [evalSym32_paramHi hiHi.2.2.2]; simp [List.getD, hPsIdx]
                                      have hRelNext : MachStateRel ctx fc
                                          (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1 ps allEffs
                                          { stSym with regs := ((stSym.regs.set rlo (some (arenaIntern32 nodes (.paramLo idx)).2)).set rhi
                                              (some (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).2)) }
                                          st linMem false :=
                                        { hRel2 with
                                          hNoSpec := ⟨by simp [hRel.hNoSpec.1], fun r' id hr' => by
                                            by_cases h1 : r' = rhi
                                            · subst h1; exact ⟨hrhi32, hcv.1.1.1.2, hrhiSp, hrhiGp, hrhiTp⟩
                                            · rw [List.getElem?_set_ne (Ne.symm h1)] at hr'
                                              by_cases h2 : r' = rlo
                                              · subst h2; exact ⟨hrlo32, hcv.1.1.1.1, hrloSp, hrloGp, hrloTp⟩
                                              · rw [List.getElem?_set_ne (Ne.symm h2)] at hr'; exact hRel.hNoSpec.2 r' id hr'⟩
                                          hRegs := fun r' id hr' => by
                                            by_cases h1 : r' = rhi
                                            · subst h1
                                              rw [List.getElem?_set_self (by simp [hRel.hNoSpec.1]; exact hrhi32)] at hr'; cases hr'
                                              exact ⟨hiHi.2.2.1, hLoc0.2.trans hEvalHi.symm⟩
                                            · rw [List.getElem?_set_ne (Ne.symm h1)] at hr'
                                              by_cases h2 : r' = rlo
                                              · subst h2
                                                rw [List.getElem?_set_self (by rw [hRel.hNoSpec.1]; exact hrlo32)] at hr'; cases hr'
                                                exact ⟨Nat.lt_of_lt_of_le hiLo.2.2.1 hiHi.1.1, hLoc0.1.trans hEvalLo2.symm⟩
                                              · rw [List.getElem?_set_ne (Ne.symm h2)] at hr'; exact hRel2.hRegs r' id hr' }
                                      rcases initParamLocs_sim params locs (idx + 1) _ nEnd _ stSymEnd hRelNext
                                          (by rw [hDropSucc]; exact hLocTail) h with ⟨heRest, hEffRest, hRelEnd⟩
                                      exact ⟨sym32ArenaExt_trans hiLo.1 (sym32ArenaExt_trans hiHi.1 heRest), hEffRest, hRelEnd⟩
              | spill64 s =>
                  simp only [checkLocValid] at hcv
                  cases h64 : ty.is64 with
                  | false => simp [h64] at hcv
                  | true =>
                      simp only [h64, decide_eq_true_eq] at hcv
                      cases hgl : stSym.spills[s]? with
                      | none => simp [hgl] at h
                      | some ol =>
                          cases ol with
                          | some _ => simp [hgl] at h
                          | none =>
                              cases hgh : stSym.spills[s + 1]? with
                              | none => simp [hgl, hgh] at h
                              | some oh =>
                                  cases oh with
                                  | some _ => simp [hgl, hgh] at h
                                  | none =>
                                      simp only [hgl, hgh] at h
                                      have hiHi := arenaIntern32_spec hiLo.2.1 (nd := .paramHi idx) trivial
                                      have hRel2 := machStateRel_ext hiHi.1 hiHi.2.1 hRel1
                                      have hEvalLo2 : evalSym32 (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1
                                          ctx.memBase ps allEffs (arenaIntern32 nodes (.paramLo idx)).2 = lo32 v := by
                                        rw [evalSym32_ext hiHi.1 _ _ _ _ hiLo.2.2.1, hEvalLo]
                                      have hEvalHi : evalSym32 (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1
                                          ctx.memBase ps allEffs (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).2 = hi32 v := by
                                        rw [evalSym32_paramHi hiHi.2.2.2]; simp [List.getD, hPsIdx]
                                      have hRelNext : MachStateRel ctx fc
                                          (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1 ps allEffs
                                          { stSym with spills := ((stSym.spills.set s (some (arenaIntern32 nodes (.paramLo idx)).2)).set (s + 1)
                                              (some (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).2)) }
                                          st linMem false :=
                                        { hRel2 with
                                          hSpillsL := by simp [hRel.hSpillsL]
                                          hSpills := fun s' id hs' => by
                                            by_cases h1 : s' = s + 1
                                            · subst h1
                                              rw [List.getElem?_set_self (by simp [hRel.hSpillsL]; exact hcv)] at hs'; cases hs'
                                              exact ⟨hiHi.2.2.1, by rw [hLoc0.2, hEvalHi]⟩
                                            · rw [List.getElem?_set_ne (Ne.symm h1)] at hs'
                                              by_cases h2 : s' = s
                                              · subst h2
                                                rw [List.getElem?_set_self (by rw [hRel.hSpillsL]; omega)] at hs'; cases hs'
                                                exact ⟨Nat.lt_of_lt_of_le hiLo.2.2.1 hiHi.1.1, by rw [hLoc0.1, hEvalLo2]⟩
                                              · rw [List.getElem?_set_ne (Ne.symm h2)] at hs'; exact hRel2.hSpills s' id hs' }
                                      rcases initParamLocs_sim params locs (idx + 1) _ nEnd _ stSymEnd hRelNext
                                          (by rw [hDropSucc]; exact hLocTail) h with ⟨heRest, hEffRest, hRelEnd⟩
                                      exact ⟨sym32ArenaExt_trans hiLo.1 (sym32ArenaExt_trans hiHi.1 heRest), hEffRest, hRelEnd⟩

private theorem checkEdgeJump_sim {ctx : ProgCtx} {sliceStart sliceEnd targetStart moveEnd : Nat}
    (hSlice : sliceStart ≤ sliceEnd) (hEndLe : sliceEnd ≤ ctx.prog.length)
    (hTargLe : targetStart ≤ ctx.prog.length)
    (hChk : checkEdgeJump ctx.prog sliceStart sliceEnd targetStart = (moveEnd, true)) :
    sliceStart ≤ moveEnd ∧ moveEnd ≤ sliceEnd ∧
    ∀ (st1 : MachineState),
      CodeLoaded st1.mem ctx.basePc ctx.codeBytes →
      st1.pc = idxPc ctx moveEnd →
      ∃ (sJump : Nat) (st2 : MachineState),
        RunInCode ctx.basePc ctx.codeBytes.length sJump st1 st2 ∧
        st2.pc = idxPc ctx targetStart ∧ st2.regs = st1.regs ∧ st2.mem = st1.mem := by
  have hCodeLen := progCtx_codeBytes_len ctx
  unfold checkEdgeJump at hChk
  by_cases hgt : sliceEnd > sliceStart
  · simp only [hgt, ↓reduceIte] at hChk
    cases hAt : ctx.prog[sliceEnd - 1]? with
    | none => simp [hAt] at hChk
    | some ins =>
        simp only [hAt] at hChk
        cases hj : asJalZeroImm ins with
        | none =>
            simp only [hj, Prod.mk.injEq, beq_iff_eq] at hChk
            rcases hChk with ⟨rfl, rfl⟩
            exact ⟨hSlice, Nat.le_refl _, fun st1 _ hpc => ⟨0, st1, .zero st1, hpc, rfl, rfl⟩⟩
        | some imm21 =>
            simp only [hj, Prod.mk.injEq, beq_iff_eq] at hChk
            rcases hChk with ⟨rfl, hDst⟩
            have hInsEq : ins = .jal regZero imm21 := by
              cases ins with
              | jal rd imm =>
                  simp only [asJalZeroImm] at hj
                  cases h0 : (rd == regZero) with
                  | false => simp [h0] at hj
                  | true =>
                      simp only [h0, ↓reduceIte, Option.some.injEq] at hj
                      rw [beq_iff_eq.mp h0, hj]
              | _ => simp [asJalZeroImm] at hj
            subst hInsEq
            refine ⟨by omega, by omega, fun st1 hCode hPc => ?_⟩
            have hLastLt : sliceEnd - 1 < ctx.prog.length := by omega
            have hPcNat := idxPc_toNat_lt ctx hLastLt
            have hTargPc : st1.pc + sext21 imm21 = idxPc ctx targetStart := by
              rw [hPc]; exact idxPc_add_delta ctx hDst
            have hTargMod : (st1.pc + sext21 imm21).toNat % 4 = 0 := by
              rw [hTargPc]; exact idxPc_aligned ctx hTargLe
            have hStep : stepUnified st1 = .ok { st1 with pc := idxPc ctx targetStart, steps := st1.steps + 1 } := by
              rw [stepUnified_of_decoded hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hAt hPc]
              dsimp only [stepInstr]; rw [hTargMod]; simp [hTargPc, writeReg, regZero]
            exact ⟨1, { st1 with pc := idxPc ctx targetStart, steps := st1.steps + 1 },
              runInCode_single (by rw [hPc, hPcNat]; omega) (by rw [hPc, hPcNat]; omega) hStep (fun _ _ _ => rfl),
              rfl, rfl, rfl⟩
  · simp only [hgt, ↓reduceIte, Prod.mk.injEq, beq_iff_eq] at hChk
    rcases hChk with ⟨rfl, rfl⟩
    exact ⟨hSlice, Nat.le_refl _, fun st1 _ hpc => ⟨0, st1, .zero st1, hpc, rfl, rfl⟩⟩

private theorem validateEdgeSlice_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {nodes nEnd : List Sym32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {stSym : SymMachState} {st : MachineState} {linMem : List UInt8}
    {sliceStart sliceEnd target : Nat} {expectedPairs : List (Nat × Nat)} {nextArgs : List UInt64}
    (hRel : MachStateRel ctx fc nodes ps allEffs stSym st linMem false)
    (hPc : st.pc = idxPc ctx sliceStart)
    (hValEdge : validateEdgeSlice nodes ctx.m ctx.plan fc.fplan ctx.prog sliceStart sliceEnd target expectedPairs stSym = some nEnd)
    (hTargLe : ∀ tb, fc.fplan.blocks[target]? = some tb → tb.startIdx ≤ ctx.prog.length)
    (hPairLen : expectedPairs.length = nextArgs.length)
    (hPairVals : ∀ (j : Nat) (v : UInt64) (lo hi : Nat),
      nextArgs[j]? = some v → expectedPairs[j]? = some (lo, hi) →
      lo < nodes.length ∧ hi < nodes.length ∧
      evalSym32 nodes ctx.memBase ps allEffs lo = lo32 v ∧
      evalSym32 nodes ctx.memBase ps allEffs hi = hi32 v) :
    ∃ (tb : Rv32iBlockPlan) (steps : Nat) (st2 : MachineState),
      fc.fplan.blocks[target]? = some tb ∧
      RunInCode ctx.basePc ctx.codeBytes.length steps st st2 ∧
      st2.pc = idxPc ctx tb.startIdx ∧
      CodeLoaded st2.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st2.mem ctx.memBase linMem ∧
      readReg st2 regSp = frameSp fc ∧
      FrameSavedIntact st2.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs ∧
      (∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg st2 r = fc.initRegs r) ∧
      (ctx.m.memSize > 0 → readReg st2 regS11 = ctx.memBase) ∧
      LocsHoldValues (frameSp fc) st2 tb.paramLocs nextArgs ∧
      MemEqOutside2 st2.mem st.mem
        (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  unfold validateEdgeSlice at hValEdge
  cases htb : fc.fplan.blocks[target]? with
  | none => simp [htb] at hValEdge
  | some tb =>
      simp only [htb] at hValEdge
      cases hbd : (decide (sliceStart > sliceEnd) || decide (sliceEnd > ctx.prog.length)) with
      | true => simp [hbd] at hValEdge
      | false =>
          simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hValEdge
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbd
          cases hce : checkEdgeJump ctx.prog sliceStart sliceEnd tb.startIdx with
          | mk moveEnd jumpOk =>
              simp only [hce] at hValEdge
              cases jumpOk with
              | false => simp at hValEdge
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hValEdge
                  cases hsr : symExecRange nodes ctx.m ctx.plan fc.fplan ctx.prog sliceStart moveEnd false false stSym with
                  | none => simp [hsr] at hValEdge
                  | some p1 =>
                      rcases p1 with ⟨n1, stSym1⟩; simp only [hsr] at hValEdge
                      cases hcm : checkLocsMatchPairs stSym1 tb.paramLocs expectedPairs with
                      | false => simp [hcm] at hValEdge
                      | true =>
                          simp only [hcm, ↓reduceIte, Option.some.injEq] at hValEdge; subst hValEdge
                          rcases checkEdgeJump_sim (by omega) (by omega) (hTargLe tb htb) hce with ⟨hStartMove, hMoveEnd, hJump⟩
                          rcases symExecRange_pure_sim hStartMove hPc hRel hsr with
                            ⟨hExt1, _, s1, st1, hRun1, hPc1, hRel1, hOut1⟩
                          have hLocs1 : LocsHoldValues (frameSp fc) st1 tb.paramLocs nextArgs :=
                            checkLocsMatchPairs_sim hRel1 tb.paramLocs expectedPairs nextArgs hcm hPairLen
                              (fun j v lo hi hv hj => by
                                rcases hPairVals j v lo hi hv hj with ⟨hlo, hhi, helo, hehi⟩
                                exact ⟨by rw [evalSym32_ext hExt1 _ _ _ lo hlo, helo],
                                       by rw [evalSym32_ext hExt1 _ _ _ hi hhi, hehi]⟩)
                          rcases hJump st1 hRel1.hCode hPc1 with ⟨s2, st2, hRun2, hPc2, hRegs2, hMem2⟩
                          have hReadEq : ∀ r, readReg st2 r = readReg st1 r := fun r => by simp [readReg, hRegs2]
                          have hLocs2 : LocsHoldValues (frameSp fc) st2 tb.paramLocs nextArgs := by
                            have hTr : ∀ ls vs, LocsHoldValues (frameSp fc) st1 ls vs → LocsHoldValues (frameSp fc) st2 ls vs := by
                              intro ls; induction ls with
                              | nil => intro vs hv; cases vs <;> exact hv
                              | cons l ls ih =>
                                  intro vs hv; cases vs with
                                  | nil => exact hv
                                  | cons v vs =>
                                      refine ⟨?_, ih vs hv.2⟩
                                      cases l <;> simp only [hReadEq, hMem2] at hv ⊢ <;> exact hv.1
                            exact hTr tb.paramLocs nextArgs hLocs1
                          exact ⟨tb, s1 + s2, st2, rfl, runInCode_trans hRun1 hRun2, hPc2,
                            by rw [hMem2]; exact hRel1.hCode,
                            by rw [hMem2]; exact hRel1.hLin,
                            by rw [hReadEq]; exact hRel1.hSp,
                            by rw [hMem2]; exact hRel1.hSaved,
                            fun r hcs hnc => by rw [hReadEq]; exact hRel1.hUnsaved r hcs hnc,
                            fun hm => by rw [hReadEq]; exact hRel1.hS11 hm rfl,
                            hLocs2, by rw [hMem2]; exact hOut1⟩

private theorem checkPrologueSaves_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {baseIdx : Nat} {linMem : List UInt8} :
    ∀ (regs : List Nat) (k : Nat) (st : MachineState),
      k + regs.length ≤ fc.fplan.savedRegs.length →
      (∀ j r, regs[j]? = some r → fc.fplan.savedRegs[k + j]? = some r) →
      (∀ r ∈ regs, isCalleeSavedReg r = true) →
      checkPrologueSaves ctx.prog fc.fplan.frameBytes baseIdx regs k = true →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase linMem →
      linMem.length = ctx.m.memSize →
      st.pc = idxPc ctx (baseIdx + k) →
      readReg st regSp = frameSp fc →
      (∀ r, isCalleeSavedReg r = true → readReg st r = fc.initRegs r) →
      readWordLE st.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 4)) = some fc.initRa →
      (∀ (j r : Nat), j < k → fc.fplan.savedRegs[j]? = some r →
        readWordLE st.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 8 - j * 4)) = some (fc.initRegs r)) →
      ∃ (st' : MachineState),
        RunInCode ctx.basePc ctx.codeBytes.length regs.length st st' ∧
        st'.pc = idxPc ctx (baseIdx + k + regs.length) ∧
        st'.regs = st.regs ∧
        CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded st'.mem ctx.memBase linMem ∧
        readWordLE st'.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 4)) = some fc.initRa ∧
        (∀ (j r : Nat), j < k + regs.length → fc.fplan.savedRegs[j]? = some r →
          readWordLE st'.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 8 - j * 4)) = some (fc.initRegs r)) ∧
        MemEqOutside st'.mem st.mem (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
  | [], k, st, _, _, _, _, hCode, hLin, _, hPc, _, _, hRa, hPrev =>
      ⟨st, .zero st, by simpa using hPc, rfl, hCode, hLin, hRa, by simpa using hPrev, fun _ _ => rfl⟩
  | r :: rest, k, st, hkLen, hMatch, hCs, hChk, hCode, hLin, hLinLen, hPc, hSp, hRegs, hRa, hPrev => by
      simp only [checkPrologueSaves] at hChk
      cases hAt : ctx.prog[baseIdx + k]? with
      | none => simp [hAt] at hChk
      | some ins =>
          simp only [hAt, Bool.and_eq_true, beq_iff_eq] at hChk
          rcases hChk with ⟨hEnc, hRest⟩
          have hProProps := frameCtx_pro_props fc
          have hFbLo := hProProps.1
          have hFbHi := hProProps.2.1
          have hFbFit := hProProps.2.2.2.2.2.1
          have hFspNat := hProProps.2.2.2.2.2.2.2.1
          have hFspMod := hProProps.2.2.2.2.2.2.2.2
          have hSpLt : fc.initSp.toNat < 4294967296 := fc.initSp.toBitVec.isLt
          have hBudLe := fc.hBudgetLe
          have hBudMin := fc.hBudgetMin
          have hrCs : isCalleeSavedReg r = true := hCs r (List.mem_cons_self ..)
          have hr32 : r < 32 := (calleeSaved_ne_special hrCs).1
          have hOffNat : fc.fplan.frameBytes - 8 - k * 4 < 2048 := by simp at hkLen; omega
          have hExpWf : (Instr.sw regSp r (UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4))).wf := by
            refine ⟨by decide, hr32, ?_⟩
            have : (UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4)).toNat = fc.fplan.frameBytes - 8 - k * 4 :=
              Nat.mod_eq_of_lt (by omega)
            omega
          have hInsWf : ins.wf := ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 (baseIdx + k) ins hAt).1
          have hInsEq := instr_eq_of_encode_eq hInsWf hExpWf hEnc
          subst hInsEq
          have hAddrNat : (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4)).toNat =
              (frameSp fc).toNat + (fc.fplan.frameBytes - 8 - k * 4) :=
            u32_add_ofNat_toNat (by simp at hkLen; omega)
          have hAddrMod : (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4)).toNat % 4 = 0 := by
            have := hProProps.2.2.1; simp at hkLen; omega
          have hWwEx : ∃ mem1, writeWordLE st.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4))
              (readReg st r) = some mem1 := by
            unfold writeWordLE; simp only [hAddrMod, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
          rcases hWwEx with ⟨mem1, hWw⟩
          have hOutW := writeWordLE_memEqOutside (by simp at hkLen; omega) hWw
          have hOutS : MemEqOutside mem1 st.mem (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat :=
            memEqOutside_mono hOutW (by simp at hkLen; omega) (by simp at hkLen; omega)
          have hCodeLen := progCtx_codeBytes_len ctx
          have hPcLt : baseIdx + k < ctx.prog.length := (List.getElem?_eq_some_iff.mp hAt).1
          have hPcNat := idxPc_toNat_lt ctx hPcLt
          let st1 : MachineState := { st with mem := mem1, pc := st.pc + 4, steps := st.steps + 1 }
          have hStep1 : stepUnified st = .ok st1 := by
            rw [stepUnified_of_decoded hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hAt hPc]
            dsimp only [stepInstr]; rw [hSp, sext12_ofNat_small hOffNat, hWw]
          have hRa1 : readWordLE mem1 (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 4)) = some fc.initRa := by
            have hRaA := u32_add_ofNat_toNat (base := frameSp fc) (k := fc.fplan.frameBytes - 4) (by omega)
            rw [readWordLE_of_memEqOutside (m1 := st.mem) (by omega) (fun a ha => by simp at hkLen; omega) hOutW]
            exact hRa
          have hPrev1 : ∀ (j r' : Nat), j < k + 1 → fc.fplan.savedRegs[j]? = some r' →
              readWordLE mem1 (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 8 - j * 4)) = some (fc.initRegs r') := by
            intro j r' hj hsr
            by_cases hjk : j = k
            · subst hjk
              have hrEq : r' = r := by
                have hm0 := hMatch 0 r rfl; simp only [Nat.add_zero] at hm0
                rw [hm0] at hsr; exact (Option.some.inj hsr).symm
              subst hrEq
              rw [readWordLE_writeWordLE_self (by simp at hkLen; omega) hWw, hRegs r' hrCs]
            · have hjA := u32_add_ofNat_toNat (base := frameSp fc) (k := fc.fplan.frameBytes - 8 - j * 4)
                (by simp at hkLen; omega)
              rw [readWordLE_of_memEqOutside (m1 := st.mem) (by simp at hkLen; omega)
                (fun a ha => by simp at hkLen; omega) hOutW]
              exact hPrev j r' (by omega) hsr
          rcases checkPrologueSaves_sim rest (k + 1) st1 (by simp at hkLen; omega)
              (fun j r' hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact hMatch (j + 1) r' hj)
              (fun r' hr' => hCs r' (List.mem_cons_of_mem _ hr'))
              hRest
              (codeLoaded_of_memEqOutside hCode ctx.hBaseBound fc.hCodeStack hOutS)
              (linearMemLoaded_of_memEqOutside hLin (by rw [hLinLen]; exact ctx.hMemBound)
                (by rw [hLinLen]; exact fc.hMemStack) hOutS)
              hLinLen (by dsimp only [st1]; rw [hPc, idxPc_add4, show baseIdx + k + 1 = baseIdx + (k + 1) by omega])
              hSp hRegs hRa1 hPrev1 with
            ⟨st', hRunRest, hPcEnd, hRegsEnd, hCodeEnd, hLinEnd, hRaEnd, hPrevEnd, hOutRest⟩
          refine ⟨st', ?_, by rw [hPcEnd]; congr 1; simp; omega, hRegsEnd, hCodeEnd, hLinEnd, hRaEnd,
            by simpa [show k + (rest.length + 1) = k + 1 + rest.length by omega] using hPrevEnd,
            fun a ha => (hOutRest a ha).trans (hOutS a ha)⟩
          have hOne := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
            (by rw [hPc, hPcNat]; omega) (by rw [hPc, hPcNat, hCodeLen]; omega) hStep1
            (fun a ha1 ha2 => hOutS a (by have hnd := fc.hCodeStack a.toNat; omega))
          have hComb := runInCode_trans hOne hRunRest
          simpa [Nat.add_comm] using hComb

private theorem initAbiEntryParams_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {args : List UInt64} {st : MachineState} {linMem : List UInt8} :
    ∀ (params : List Nat) (idx curReg : Nat) (nodes nEnd : List Sym32) (stSym stSymEnd : SymMachState),
      10 ≤ curReg →
      MachStateRel ctx fc nodes args [] stSym st linMem true →
      (∀ (k : Nat) (w : UInt32), (flattenU64Args fc.f params (args.drop idx))[k]? = some w →
        readReg st (curReg + k) = w) →
      params.length = (args.drop idx).length →
      initAbiEntryParams fc.f nodes params idx curReg stSym = some (nEnd, stSymEnd) →
      Sym32ArenaExt nodes nEnd ∧ stSymEnd.effects = stSym.effects ∧
      MachStateRel ctx fc nEnd args [] stSymEnd st linMem true
  | [], _, _, nodes, nEnd, stSym, stSymEnd, _, hRel, _, _, h => by
      simp only [initAbiEntryParams, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨sym32ArenaExt_refl nodes, rfl, hRel⟩
  | p :: ps, idx, curReg, nodes, nEnd, stSym, stSymEnd, hRegGe, hRel, hFlat, hLen, h => by
      have hDrop : ∃ v vs, args.drop idx = v :: vs ∧ args[idx]? = some v ∧ args.drop (idx + 1) = vs := by
        cases hd : args.drop idx with
        | nil => rw [hd] at hLen; simp at hLen
        | cons v vs =>
            have hlt : idx < args.length :=
              Nat.lt_of_not_ge (fun hge => by rw [List.drop_eq_nil_of_le hge] at hd; cases hd)
            have hget : args[idx]? = some v := by
              have h1 : (args.drop idx)[0]? = args[idx + 0]? := List.getElem?_drop
              simp only [Nat.add_zero, hd, List.getElem?_cons_zero] at h1; exact h1.symm
            have hdrop1 : args.drop (idx + 1) = vs := by
              have h1 : (args.drop idx).drop 1 = args.drop (idx + 1) := List.drop_drop
              rw [← h1, hd]; rfl
            exact ⟨v, vs, rfl, hget, hdrop1⟩
      rcases hDrop with ⟨v, vs, hDropEq, hArgIdx, hDropSucc⟩
      rw [hDropEq] at hFlat hLen
      simp only [initAbiEntryParams] at h
      cases hty : fc.f.valueTypes[p]? with
      | none => simp [hty] at h
      | some ty =>
          simp only [hty] at h
          have hiLo := arenaIntern32_spec hRel.hWF (nd := .paramLo idx) trivial
          have hRel1 := machStateRel_ext hiLo.1 hiLo.2.1 hRel
          have hEvalLo : evalSym32 (arenaIntern32 nodes (.paramLo idx)).1 ctx.memBase args []
              (arenaIntern32 nodes (.paramLo idx)).2 = lo32 v := by
            rw [evalSym32_paramLo hiLo.2.2.2]; simp [List.getD, hArgIdx]
          simp only [flattenU64Args, hty] at hFlat
          cases h64 : ty.is64 with
          | true =>
              simp only [h64, ↓reduceIte] at h hFlat
              by_cases hgt : curReg > 16
              · simp [hgt] at h
              · simp only [hgt, ↓reduceIte] at h
                have hiHi := arenaIntern32_spec hiLo.2.1 (nd := .paramHi idx) trivial
                have hRel2 := machStateRel_ext hiHi.1 hiHi.2.1 hRel1
                have hEvalLo2 : evalSym32 (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1
                    ctx.memBase args [] (arenaIntern32 nodes (.paramLo idx)).2 = lo32 v := by
                  rw [evalSym32_ext hiHi.1 _ _ _ _ hiLo.2.2.1, hEvalLo]
                have hEvalHi : evalSym32 (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1
                    ctx.memBase args [] (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).2 = hi32 v := by
                  rw [evalSym32_paramHi hiHi.2.2.2]; simp [List.getD, hArgIdx]
                have hReg0 : readReg st curReg = lo32 v := by simpa using hFlat 0 (lo32 v) rfl
                have hReg1 : readReg st (curReg + 1) = hi32 v := hFlat 1 (hi32 v) rfl
                have hRelNext : MachStateRel ctx fc
                    (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).1 args []
                    { stSym with regs := ((stSym.regs.set curReg (some (arenaIntern32 nodes (.paramLo idx)).2)).set (curReg + 1)
                        (some (arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)).2)) }
                    st linMem true :=
                  { hRel2 with
                    hNoSpec := ⟨by simp [hRel.hNoSpec.1], fun r' id hr' => by
                      by_cases h1 : r' = curReg + 1
                      · subst h1; unfold regZero regSp regGp regTp; omega
                      · rw [List.getElem?_set_ne (Ne.symm h1)] at hr'
                        by_cases h2 : r' = curReg
                        · subst h2; unfold regZero regSp regGp regTp; omega
                        · rw [List.getElem?_set_ne (Ne.symm h2)] at hr'; exact hRel.hNoSpec.2 r' id hr'⟩
                    hRegs := fun r' id hr' => by
                      by_cases h1 : r' = curReg + 1
                      · subst h1
                        rw [List.getElem?_set_self (by simp [hRel.hNoSpec.1]; omega)] at hr'; cases hr'
                        exact ⟨hiHi.2.2.1, hReg1.trans hEvalHi.symm⟩
                      · rw [List.getElem?_set_ne (Ne.symm h1)] at hr'
                        by_cases h2 : r' = curReg
                        · subst h2
                          rw [List.getElem?_set_self (by rw [hRel.hNoSpec.1]; omega)] at hr'; cases hr'
                          exact ⟨Nat.lt_of_lt_of_le hiLo.2.2.1 hiHi.1.1, hReg0.trans hEvalLo2.symm⟩
                        · rw [List.getElem?_set_ne (Ne.symm h2)] at hr'; exact hRel2.hRegs r' id hr' }
                rcases initAbiEntryParams_sim ps (idx + 1) (curReg + 2) _ nEnd _ stSymEnd (by omega) hRelNext
                    (fun k w hk => by
                      rw [show curReg + 2 + k = curReg + (k + 2) by omega]
                      exact hFlat (k + 2) w (by rw [hDropSucc] at hk; simpa using hk))
                    (by rw [hDropSucc]; simp at hLen; omega) h with ⟨heRest, hEffRest, hRelEnd⟩
                exact ⟨sym32ArenaExt_trans hiLo.1 (sym32ArenaExt_trans hiHi.1 heRest), hEffRest, hRelEnd⟩
          | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte] at h hFlat
              by_cases hgt : curReg > 17
              · simp [hgt] at h
              · simp only [hgt, ↓reduceIte] at h
                have hReg0 : readReg st curReg = lo32 v := by simpa using hFlat 0 (lo32 v) rfl
                have hRelNext : MachStateRel ctx fc (arenaIntern32 nodes (.paramLo idx)).1 args []
                    { stSym with regs := stSym.regs.set curReg (some (arenaIntern32 nodes (.paramLo idx)).2) }
                    st linMem true :=
                  { hRel1 with
                    hNoSpec := ⟨by simp [hRel.hNoSpec.1], fun r' id hr' => by
                      by_cases h2 : r' = curReg
                      · subst h2; unfold regZero regSp regGp regTp; omega
                      · rw [List.getElem?_set_ne (Ne.symm h2)] at hr'; exact hRel.hNoSpec.2 r' id hr'⟩
                    hRegs := fun r' id hr' => by
                      by_cases h2 : r' = curReg
                      · subst h2
                        rw [List.getElem?_set_self (by rw [hRel.hNoSpec.1]; omega)] at hr'; cases hr'
                        exact ⟨hiLo.2.2.1, hReg0.trans hEvalLo.symm⟩
                      · rw [List.getElem?_set_ne (Ne.symm h2)] at hr'; exact hRel1.hRegs r' id hr' }
                rcases initAbiEntryParams_sim ps (idx + 1) (curReg + 1) _ nEnd _ stSymEnd (by omega) hRelNext
                    (fun k w hk => by
                      rw [show curReg + 1 + k = curReg + (k + 1) by omega]
                      exact hFlat (k + 1) w (by rw [hDropSucc] at hk; simpa using hk))
                    (by rw [hDropSucc]; simp at hLen; omega) h with ⟨heRest, hEffRest, hRelEnd⟩
                exact ⟨sym32ArenaExt_trans hiLo.1 heRest, hEffRest, hRelEnd⟩

private theorem gatherEntryParamPairs_spec {f : FunctionV2} {mb : UInt32} {args : List UInt64} :
    ∀ (params : List Nat) (idx : Nat) (nodes nEnd : List Sym32) (pairs : List (Nat × Nat)),
      Sym32ArenaWF nodes →
      params.length = (args.drop idx).length →
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        params[j]? = some p → (args.drop idx)[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) →
      gatherEntryParamPairs f nodes params idx = some (nEnd, pairs) →
      Sym32ArenaExt nodes nEnd ∧ Sym32ArenaWF nEnd ∧ pairs.length = params.length ∧
      ∀ (j : Nat) (v : UInt64) (lo hi : Nat),
        (args.drop idx)[j]? = some v → pairs[j]? = some (lo, hi) →
        lo < nEnd.length ∧ hi < nEnd.length ∧
        evalSym32 nEnd mb args [] lo = lo32 v ∧
        evalSym32 nEnd mb args [] hi = hi32 v
  | [], _, nodes, nEnd, pairs, hWF, _, _, h => by
      simp only [gatherEntryParamPairs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨sym32ArenaExt_refl nodes, hWF, rfl, fun _ _ _ _ _ hj => by simp at hj⟩
  | p :: ps, idx, nodes, nEnd, pairs, hWF, hLen, hMask, h => by
      have hDrop : ∃ v vs, args.drop idx = v :: vs ∧ args[idx]? = some v ∧ args.drop (idx + 1) = vs := by
        cases hd : args.drop idx with
        | nil => rw [hd] at hLen; simp at hLen
        | cons v vs =>
            have hlt : idx < args.length :=
              Nat.lt_of_not_ge (fun hge => by rw [List.drop_eq_nil_of_le hge] at hd; cases hd)
            have hget : args[idx]? = some v := by
              have h1 : (args.drop idx)[0]? = args[idx + 0]? := List.getElem?_drop
              simp only [Nat.add_zero, hd, List.getElem?_cons_zero] at h1; exact h1.symm
            have hdrop1 : args.drop (idx + 1) = vs := by
              have h1 : (args.drop idx).drop 1 = args.drop (idx + 1) := List.drop_drop
              rw [← h1, hd]; rfl
            exact ⟨v, vs, rfl, hget, hdrop1⟩
      rcases hDrop with ⟨v, vs, hDropEq, hArgIdx, hDropSucc⟩
      rw [hDropEq] at hLen hMask
      simp only [gatherEntryParamPairs] at h
      cases hty : f.valueTypes[p]? with
      | none => simp [hty] at h
      | some ty =>
          simp only [hty] at h
          have hiLo := arenaIntern32_spec hWF (nd := .paramLo idx) trivial
          have hHiInfo : ∃ n2 hi,
              (if ty.is64 = true then arenaIntern32 (arenaIntern32 nodes (.paramLo idx)).1 (.paramHi idx)
               else c32 (arenaIntern32 nodes (.paramLo idx)).1 0) = (n2, hi) ∧
              Sym32ArenaExt (arenaIntern32 nodes (.paramLo idx)).1 n2 ∧ Sym32ArenaWF n2 ∧ hi < n2.length ∧
              evalSym32 n2 mb args [] hi = hi32 v := by
            cases h64 : ty.is64 with
            | true =>
                have hiHi := arenaIntern32_spec hiLo.2.1 (nd := .paramHi idx) trivial
                refine ⟨_, _, by simp, hiHi.1, hiHi.2.1, hiHi.2.2.1, ?_⟩
                rw [evalSym32_paramHi hiHi.2.2.2]; simp [List.getD, hArgIdx]
            | false =>
                have hc0 := c32_spec hiLo.2.1 0
                refine ⟨_, _, by simp, hc0.1, hc0.2.1, hc0.2.2.1, ?_⟩
                rw [hc0.2.2.2.2, hi32_eq_zero_of_masked_non64 h64 (hMask 0 p v ty rfl rfl hty)]
          rcases hHiInfo with ⟨n2, hi, hPair2, he2, hwf2, hhi2, hevHi⟩
          rw [hPair2] at h; dsimp only at h
          cases hrec : gatherEntryParamPairs f n2 ps (idx + 1) with
          | none => simp [hrec] at h
          | some p3 =>
              rcases p3 with ⟨n3, tail⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              rcases gatherEntryParamPairs_spec ps (idx + 1) n2 n3 tail hwf2
                  (by rw [hDropSucc]; simp at hLen; omega)
                  (fun j p' v' ty' hp' hv' hty' => by
                    rw [hDropSucc] at hv'; exact hMask (j + 1) p' v' ty' hp' hv' hty')
                  hrec with ⟨he3, hwf3, hlen3, htail3⟩
              refine ⟨sym32ArenaExt_trans hiLo.1 (sym32ArenaExt_trans he2 he3), hwf3, by simp [hlen3], ?_⟩
              intro j v' lo' hi' hv' hp'
              rw [hDropEq] at hv'
              cases j with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hv' hp'
                  subst hv'; rcases hp' with ⟨rfl, rfl⟩
                  refine ⟨Nat.lt_of_lt_of_le hiLo.2.2.1 (Nat.le_trans he2.1 he3.1),
                    Nat.lt_of_lt_of_le hhi2 he3.1, ?_, ?_⟩
                  · rw [evalSym32_ext (sym32ArenaExt_trans he2 he3) _ _ _ _ hiLo.2.2.1,
                      evalSym32_paramLo hiLo.2.2.2]
                    simp [List.getD, hArgIdx]
                  · rw [evalSym32_ext he3 _ _ _ hi hhi2, hevHi]
              | succ j' =>
                  simp only [List.getElem?_cons_succ] at hv' hp'
                  exact htail3 j' v' lo' hi' (by rw [hDropSucc]; exact hv') hp'

private theorem prologue_sim {ctx : ProgCtx} (fc : FrameCtx ctx)
    {b0 : BlockV2} {args : List UInt64} {linMem0 : List UInt8} {st0 : MachineState}
    (hb0 : fc.f.blocks[0]? = some b0)
    (hArgsLen : args.length = b0.params.length)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → fc.f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hLinLen : linMem0.length = ctx.m.memSize)
    (hCode : CodeLoaded st0.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st0.mem ctx.memBase linMem0)
    (hPc : st0.pc = idxPc ctx fc.fplan.entryIdx)
    (hSp0 : readReg st0 regSp = fc.initSp)
    (hRa0 : readReg st0 regRa = fc.initRa)
    (hRegs0 : ∀ r, isCalleeSavedReg r = true → readReg st0 r = fc.initRegs r)
    (hA0 : ctx.m.memSize > 0 → readReg st0 regA0 = ctx.memBase)
    (hFlat : ∀ (k : Nat) (w : UInt32), (flattenU64Args fc.f b0.params args)[k]? = some w →
      readReg st0 ((if ctx.m.memSize > 0 then regA1 else regA0) + k) = w) :
    ∃ (bp0 : Rv32iBlockPlan) (steps : Nat) (stAfter : MachineState),
      fc.fplan.blocks[0]? = some bp0 ∧
      RunInCode ctx.basePc ctx.codeBytes.length steps st0 stAfter ∧
      stAfter.pc = idxPc ctx bp0.startIdx ∧
      CodeLoaded stAfter.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded stAfter.mem ctx.memBase linMem0 ∧
      readReg stAfter regSp = frameSp fc ∧
      FrameSavedIntact stAfter.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs ∧
      (∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg stAfter r = fc.initRegs r) ∧
      (ctx.m.memSize > 0 → readReg stAfter regS11 = ctx.memBase) ∧
      LocsHoldValues (frameSp fc) stAfter bp0.paramLocs args ∧
      MemEqOutside2 stAfter.mem st0.mem
        (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  have hProProps := frameCtx_pro_props fc
  have hFbLo := hProProps.1
  have hFbHi := hProProps.2.1
  have hFbMod := hProProps.2.2.1
  have hSavedValid := hProProps.2.2.2.1
  have hFbFit := hProProps.2.2.2.2.2.1
  have hFspNat := hProProps.2.2.2.2.2.2.2.1
  have hFspMod := hProProps.2.2.2.2.2.2.2.2
  have hSpLt : fc.initSp.toNat < 4294967296 := fc.initSp.toBitVec.isLt
  have hBudLe := fc.hBudgetLe
  have hBudMin := fc.hBudgetMin
  have hCodeLen := progCtx_codeBytes_len ctx
  have hp := fc.hPro
  unfold validateFuncPrologue at hp; dsimp only at hp
  have h1f : (decide (fc.fplan.frameBytes < 16) || decide (fc.fplan.frameBytes > 1024) ||
      (fc.fplan.frameBytes % 16 != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  have h3f : (decide (ctx.m.memSize > 0) && !fc.fplan.savedRegs.contains regS11) = false := by
    cases h : decide (ctx.m.memSize > 0) with
    | false => simp
    | true => simp only [hProProps.2.2.2.2.1 (of_decide_eq_true h), Bool.not_true, Bool.and_false]
  have h4f : ¬((fc.fplan.spillSlots + fc.fplan.savedRegs.length + 1) * 4 > fc.fplan.frameBytes) := by omega
  have h5f : (fc.fplan.blocks.length != fc.f.blocks.length) = false :=
    bne_eq_false_iff_eq.mpr hProProps.2.2.2.2.2.2.1
  simp only [h1f, hSavedValid, Bool.not_true, h3f, h4f, h5f, Bool.false_eq_true, ↓reduceIte, hb0] at hp
  cases hbp0 : fc.fplan.blocks[0]? with
  | none => simp [hbp0] at hp
  | some bp0 =>
      simp only [hbp0] at hp
      cases hbd : (decide (fc.fplan.entryIdx + (2 + fc.fplan.savedRegs.length) > bp0.startIdx) ||
          decide (bp0.startIdx > ctx.prog.length)) with
      | true => simp [hbd] at hp
      | false =>
          simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hp
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbd
          cases hins0 : ctx.prog[fc.fplan.entryIdx]? with
          | none => simp [hins0] at hp
          | some ins0 =>
              cases hins1 : ctx.prog[fc.fplan.entryIdx + 1]? with
              | none => simp [hins0, hins1] at hp
              | some ins1 =>
                  simp only [hins0, hins1] at hp
                  cases he0 : (encodeInstr ins0 != encodeInstr (.addi regSp regSp ((0 - UInt32.ofNat fc.fplan.frameBytes) &&& 0xFFF))) with
                  | true => simp only [he0, ↓reduceIte] at hp; cases hp
                  | false =>
                      simp only [he0, Bool.false_eq_true, ↓reduceIte] at hp
                      cases he1 : (encodeInstr ins1 != encodeInstr (.sw regSp regRa (UInt32.ofNat (fc.fplan.frameBytes - 4)))) with
                      | true => simp only [he1, ↓reduceIte] at hp; cases hp
                      | false =>
                          simp only [he1, Bool.false_eq_true, ↓reduceIte] at hp
                          cases hpsv : checkPrologueSaves ctx.prog fc.fplan.frameBytes (fc.fplan.entryIdx + 2) fc.fplan.savedRegs 0 with
                          | false => simp only [hpsv, Bool.not_false, ↓reduceIte] at hp; cases hp
                          | true =>
                              simp only [hpsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                              -- Step 1: Execute `addi sp, sp, negFrameImm12`
                              have hNegWf : (Instr.addi regSp regSp ((0 - UInt32.ofNat fc.fplan.frameBytes) &&& 0xFFF)).wf :=
                                ⟨by decide, by decide, u32_and_0xFFF_lt _⟩
                              have hIns0Eq := instr_eq_of_encode_eq
                                ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 fc.fplan.entryIdx ins0 hins0).1
                                hNegWf (by simpa [bne_eq_false_iff_eq] using he0)
                              subst hIns0Eq
                              let st1 : MachineState :=
                                { st0 with regs := writeReg st0 regSp (frameSp fc),
                                           pc := idxPc ctx (fc.fplan.entryIdx + 1), steps := st0.steps + 1 }
                              have hStep1 : stepUnified st0 = .ok st1 := by
                                rw [stepUnified_of_decoded hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hins0 hPc]
                                dsimp only [stepInstr]
                                rw [hSp0, sext12_neg_frameBytes hFbLo hFbHi, u32_add_neg_eq_sub, hPc, idxPc_add4]
                                rfl
                              have hEntryLt : fc.fplan.entryIdx < ctx.prog.length := by omega
                              have hRun1 := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
                                (by rw [hPc, idxPc_toNat_lt ctx hEntryLt]; omega)
                                (by rw [hPc, idxPc_toNat_lt ctx hEntryLt, hCodeLen]; omega) hStep1 (fun _ _ _ => rfl)
                              -- Step 2: Execute `sw sp, ra, (frameBytes - 4)`
                              have hRaSwWf : (Instr.sw regSp regRa (UInt32.ofNat (fc.fplan.frameBytes - 4))).wf :=
                                ⟨by decide, by decide, by
                                  have h : (UInt32.ofNat (fc.fplan.frameBytes - 4)).toNat = fc.fplan.frameBytes - 4 := Nat.mod_eq_of_lt (by omega)
                                  omega⟩
                              have hIns1Eq := instr_eq_of_encode_eq
                                ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 (fc.fplan.entryIdx + 1) ins1 hins1).1
                                hRaSwWf (by simpa [bne_eq_false_iff_eq] using he1)
                              subst hIns1Eq
                              have hSp1 : readReg st1 regSp = frameSp fc :=
                                readReg_writeReg_self st0 regSp (frameSp fc) (by decide)
                              have hRa1 : readReg st1 regRa = fc.initRa := by
                                rw [readReg_writeReg_ne st0 regSp regRa _ (by decide)]; exact hRa0
                              have hRaAddrNat := u32_add_ofNat_toNat (base := frameSp fc) (k := fc.fplan.frameBytes - 4) (by omega)
                              have hRaAddrMod : (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 4)).toNat % 4 = 0 := by omega
                              have hWwRaEx : ∃ mem2, writeWordLE st0.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 4))
                                  fc.initRa = some mem2 := by
                                unfold writeWordLE; simp only [hRaAddrMod, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
                              rcases hWwRaEx with ⟨mem2, hWwRa⟩
                              have hOutRaW := writeWordLE_memEqOutside (by omega) hWwRa
                              have hOutRaS : MemEqOutside mem2 st0.mem (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat :=
                                memEqOutside_mono hOutRaW (by omega) (by omega)
                              let st2 : MachineState :=
                                { st1 with mem := mem2, pc := idxPc ctx (fc.fplan.entryIdx + 2), steps := st1.steps + 1 }
                              have hStep2 : stepUnified st1 = .ok st2 := by
                                have hCode1 : CodeLoaded st1.mem ctx.basePc ctx.codeBytes := hCode
                                rw [stepUnified_of_decoded hCode1 ctx.hDec ctx.hBaseAlign ctx.hBaseBound hins1 rfl]
                                dsimp only [stepInstr]
                                rw [hSp1, hRa1, sext12_ofNat_small (by omega), hWwRa, idxPc_add4]
                              have hEntry1Lt : fc.fplan.entryIdx + 1 < ctx.prog.length := by omega
                              have hRun2 := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
                                (by dsimp only [st1]; rw [idxPc_toNat_lt ctx hEntry1Lt]; omega)
                                (by dsimp only [st1]; rw [idxPc_toNat_lt ctx hEntry1Lt, hCodeLen]; omega) hStep2
                                (fun a ha1 ha2 => hOutRaS a (by have hnd := fc.hCodeStack a.toNat; omega))
                              -- Step 3: Execute `checkPrologueSaves`
                              have hRegs2 : ∀ r, isCalleeSavedReg r = true → readReg st2 r = fc.initRegs r := by
                                intro r hcs
                                have hneSp := (calleeSaved_ne_special hcs).2.2.2.1
                                exact (readReg_writeReg_ne st0 regSp r _ hneSp).trans (hRegs0 r hcs)
                              rcases checkPrologueSaves_sim fc.fplan.savedRegs 0 st2 (by omega)
                                  (fun j r hj => by simpa using hj) (checkSavedRegsValid_mem hSavedValid).1 hpsv
                                  (codeLoaded_of_memEqOutside hCode ctx.hBaseBound fc.hCodeStack hOutRaS)
                                  (linearMemLoaded_of_memEqOutside hLin (by rw [hLinLen]; exact ctx.hMemBound)
                                    (by rw [hLinLen]; exact fc.hMemStack) hOutRaS)
                                  hLinLen rfl hSp1 hRegs2
                                  (readWordLE_writeWordLE_self (by omega) hWwRa)
                                  (fun j _ hj => by omega) with
                                ⟨st3, hRun3, hPc3, hRegs3, hCode3, hLin3, hRa3, hSaved3, hOut3⟩
                              have hRead3 : ∀ r, readReg st3 r = readReg st2 r := fun r => by simp [readReg, hRegs3]
                              have hFrameIntact3 : FrameSavedIntact st3.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs :=
                                ⟨hRa3, fun k r hkr => hSaved3 k r (by simpa using (List.getElem?_eq_some_iff.mp hkr).1) hkr⟩
                              -- Step 4: Establish initial `MachStateRel` with `memBase` in `a0` (if hasMem) and ABI params
                              have hNilWF : Sym32ArenaWF [] := fun _ _ _ _ h => by simp at h
                              have hiMb := arenaIntern32_spec hNilWF (nd := .memBase) trivial
                              have hRel0 : MachStateRel ctx fc (arenaIntern32 [] .memBase).1 args []
                                  { regs := (List.replicate 32 none).set regA0 (if ctx.m.memSize > 0 then some (arenaIntern32 [] .memBase).2 else none)
                                    spills := List.replicate fc.fplan.spillSlots none
                                    effects := [] } st3 linMem0 true :=
                                { hWF := hiMb.2.1
                                  hNoSpec := ⟨by simp, fun r id hr => by
                                    by_cases h10 : r = regA0
                                    · subst h10; decide
                                    · rw [List.getElem?_set_ne (Ne.symm h10)] at hr
                                      simp only [List.getElem?_replicate] at hr; split at hr <;> cases hr⟩
                                  hSpillsL := by simp
                                  hCode := hCode3
                                  hLin := hLin3
                                  hLinLen := hLinLen
                                  hSp := (hRead3 regSp).trans hSp1
                                  hSaved := hFrameIntact3
                                  hUnsaved := fun r hcs _ => (hRead3 r).trans (hRegs2 r hcs)
                                  hRegs := fun r id hr => by
                                    by_cases h10 : r = regA0
                                    · subst h10
                                      rw [List.getElem?_set_self (by simp; decide)] at hr
                                      by_cases hm : ctx.m.memSize > 0
                                      · simp only [hm, ↓reduceIte, Option.some.injEq] at hr; subst hr
                                        refine ⟨hiMb.2.2.1, ?_⟩
                                        rw [hRead3 regA0, readReg_writeReg_ne st0 regSp regA0 _ (by decide),
                                          hA0 hm, evalSym32_memBase hiMb.2.2.2]
                                      · simp [hm] at hr
                                    · rw [List.getElem?_set_ne (Ne.symm h10)] at hr
                                      simp only [List.getElem?_replicate] at hr; split at hr <;> cases hr
                                  hSpills := fun s id hs => by
                                    simp only [List.getElem?_replicate] at hs; split at hs <;> cases hs
                                  hS11 := fun _ ha => by cases ha }
                              cases hiAbi : initAbiEntryParams fc.f (arenaIntern32 [] .memBase).1 b0.params 0
                                  (if ctx.m.memSize > 0 then regA1 else regA0)
                                  { regs := (List.replicate 32 none).set regA0 (if ctx.m.memSize > 0 then some (arenaIntern32 [] .memBase).2 else none)
                                    spills := List.replicate fc.fplan.spillSlots none
                                    effects := [] } with
                              | none => simp only [hiAbi] at hp; cases hp
                              | some p1 =>
                                  rcases p1 with ⟨n1, stSym1⟩; simp only [hiAbi] at hp
                                  rcases initAbiEntryParams_sim b0.params 0 (if ctx.m.memSize > 0 then regA1 else regA0) _ n1 _ stSym1
                                      (by unfold regA1 regA0; split <;> omega) hRel0
                                      (fun k w hk => by
                                        have hneSp : regSp ≠ (if ctx.m.memSize > 0 then regA1 else regA0) + k := by
                                          unfold regSp regA1 regA0; split <;> omega
                                        rw [hRead3]
                                        exact (readReg_writeReg_ne st0 regSp _ _ hneSp.symm).trans
                                          (hFlat k w (by simpa using hk)))
                                      (by simpa using hArgsLen.symm) hiAbi with ⟨heAbi, _, hRel1⟩
                                  -- Step 5: Execute prologue move slice (`entry + fixedProLen .. bp0.startIdx`)
                                  cases hsr : symExecRange n1 ctx.m ctx.plan fc.fplan ctx.prog
                                      (fc.fplan.entryIdx + (2 + fc.fplan.savedRegs.length)) bp0.startIdx false true stSym1 with
                                  | none => simp only [hsr] at hp; cases hp
                                  | some p2 =>
                                      rcases p2 with ⟨n2, stSym2⟩; simp only [hsr] at hp
                                      rcases symExecRange_pure_sim (by omega)
                                          (by rw [hPc3]; congr 1; omega) hRel1 hsr with
                                        ⟨heMove, _, s4, st4, hRun4, hPc4, hRel4, hOut4⟩
                                      have hS11Ok : (decide (ctx.m.memSize > 0) &&
                                          (stSym2.regs[regS11]? != some (some (arenaIntern32 [] .memBase).2))) = false := by
                                        cases h : (decide (ctx.m.memSize > 0) &&
                                          (stSym2.regs[regS11]? != some (some (arenaIntern32 [] .memBase).2))) with
                                        | true => simp only [h, ↓reduceIte] at hp; cases hp
                                        | false => rfl
                                      simp only [hS11Ok, Bool.false_eq_true, ↓reduceIte] at hp
                                      have hS11Val : ctx.m.memSize > 0 → readReg st4 regS11 = ctx.memBase := by
                                        intro hm
                                        have hEq : stSym2.regs[regS11]? = some (some (arenaIntern32 [] .memBase).2) := by
                                          cases hne : (stSym2.regs[regS11]? != some (some (arenaIntern32 [] .memBase).2)) with
                                          | false => exact bne_eq_false_iff_eq.mp hne
                                          | true =>
                                              have hT : (decide (ctx.m.memSize > 0) &&
                                                  (stSym2.regs[regS11]? != some (some (arenaIntern32 [] .memBase).2))) = true := by
                                                simp only [decide_eq_true hm, hne, Bool.and_self]
                                              rw [hT] at hS11Ok; cases hS11Ok
                                        rw [(hRel4.hRegs regS11 _ hEq).2,
                                          evalSym32_ext (sym32ArenaExt_trans heAbi heMove) _ _ _ _ hiMb.2.2.1,
                                          evalSym32_memBase hiMb.2.2.2]
                                      cases hgp : gatherEntryParamPairs fc.f n2 b0.params 0 with
                                      | none => simp only [hgp] at hp; cases hp
                                      | some p3 =>
                                          rcases p3 with ⟨n3, expectedPairs⟩; simp only [hgp] at hp
                                          rcases gatherEntryParamPairs_spec (mb := ctx.memBase) b0.params 0 n2 n3 expectedPairs
                                              hRel4.hWF (by simpa using hArgsLen.symm) (by simpa using hArgsMask) hgp with
                                            ⟨he3, hwf3, hPairLen, hPairVals⟩
                                          have hLocs4 : LocsHoldValues (frameSp fc) st4 bp0.paramLocs args :=
                                            checkLocsMatchPairs_sim (machStateRel_ext he3 hwf3 hRel4) bp0.paramLocs
                                              expectedPairs args hp (hPairLen.trans hArgsLen.symm)
                                              (fun j v lo hi hv hj => by
                                                rcases hPairVals j v lo hi (by simpa using hv) hj with ⟨_, _, hlo, hhi⟩
                                                exact ⟨hlo, hhi⟩)
                                          have hOutAll : MemEqOutside2 st4.mem st0.mem
                                              (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
                                              ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
                                            memEqOutside2_trans hOut4
                                              (memEqOutside2_of_left (fun a ha => (hOut3 a ha).trans (hOutRaS a ha)))
                                          exact ⟨bp0, 1 + 1 + fc.fplan.savedRegs.length + s4, st4, rfl,
                                            runInCode_trans (runInCode_trans (runInCode_trans hRun1 hRun2) hRun3) hRun4,
                                            hPc4, hRel4.hCode, hRel4.hLin, hRel4.hSp, hRel4.hSaved, hRel4.hUnsaved,
                                            hS11Val, hLocs4, hOutAll⟩

private theorem checkEpilogueRestores_sim {ctx : ProgCtx} {fc : FrameCtx ctx}
    {baseIdx : Nat} :
    ∀ (regs : List Nat) (k : Nat) (st : MachineState),
      k + regs.length ≤ fc.fplan.savedRegs.length →
      (∀ j r, regs[j]? = some r → fc.fplan.savedRegs[k + j]? = some r) →
      (∀ r ∈ regs, isCalleeSavedReg r = true) →
      checkEpilogueRestores ctx.prog fc.fplan.frameBytes baseIdx regs k = true →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      st.pc = idxPc ctx (baseIdx + k) →
      readReg st regSp = frameSp fc →
      FrameSavedIntact st.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs →
      (∀ (j r : Nat), j < k → fc.fplan.savedRegs[j]? = some r → readReg st r = fc.initRegs r) →
      (∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg st r = fc.initRegs r) →
      ∃ (st' : MachineState),
        RunInCode ctx.basePc ctx.codeBytes.length regs.length st st' ∧
        st'.pc = idxPc ctx (baseIdx + k + regs.length) ∧
        st'.mem = st.mem ∧
        readReg st' regSp = frameSp fc ∧
        readReg st' regA0 = readReg st regA0 ∧
        readReg st' regA1 = readReg st regA1 ∧
        (∀ (j r : Nat), j < k + regs.length → fc.fplan.savedRegs[j]? = some r → readReg st' r = fc.initRegs r) ∧
        (∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg st' r = fc.initRegs r)
  | [], k, st, _, _, _, _, _, hPc, hSp, _, hPrev, hUns =>
      ⟨st, .zero st, by simpa using hPc, rfl, hSp, rfl, rfl, by simpa using hPrev, hUns⟩
  | r :: rest, k, st, hkLen, hMatch, hCs, hChk, hCode, hPc, hSp, hSaved, hPrev, hUns => by
      simp only [checkEpilogueRestores] at hChk
      cases hAt : ctx.prog[baseIdx + k]? with
      | none => simp [hAt] at hChk
      | some ins =>
          simp only [hAt, Bool.and_eq_true, beq_iff_eq] at hChk
          rcases hChk with ⟨hEnc, hRest⟩
          have hProProps := frameCtx_pro_props fc
          have hFbHi := hProProps.2.1
          have hSavedValid := hProProps.2.2.2.1
          have hrCs : isCalleeSavedReg r = true := hCs r (List.mem_cons_self ..)
          rcases calleeSaved_ne_special hrCs with ⟨hr32, hr0, _, hrSp, _, _, hrA0, hrA1⟩
          have hOffNat : fc.fplan.frameBytes - 8 - k * 4 < 2048 := by simp at hkLen; omega
          have hExpWf : (Instr.lw r regSp (UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4))).wf :=
            ⟨hr32, by decide, by
              have h : (UInt32.ofNat (fc.fplan.frameBytes - 8 - k * 4)).toNat = fc.fplan.frameBytes - 8 - k * 4 := Nat.mod_eq_of_lt (by omega)
              omega⟩
          have hInsEq := instr_eq_of_encode_eq
            ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 (baseIdx + k) ins hAt).1 hExpWf hEnc
          subst hInsEq
          have hSrk : fc.fplan.savedRegs[k]? = some r := by simpa using hMatch 0 r rfl
          have hReadMem := hSaved.2 k r hSrk
          let st1 : MachineState :=
            { st with regs := writeReg st r (fc.initRegs r), pc := st.pc + 4, steps := st.steps + 1 }
          have hStep1 : stepUnified st = .ok st1 := by
            rw [stepUnified_of_decoded hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hAt hPc]
            dsimp only [stepInstr]; rw [hSp, sext12_ofNat_small hOffNat, hReadMem]
          have hCodeLen := progCtx_codeBytes_len ctx
          have hPcLt : baseIdx + k < ctx.prog.length := (List.getElem?_eq_some_iff.mp hAt).1
          have hPcNat := idxPc_toNat_lt ctx hPcLt
          have hPrev1 : ∀ (j r' : Nat), j < k + 1 → fc.fplan.savedRegs[j]? = some r' → readReg st1 r' = fc.initRegs r' := by
            intro j r' hj hsr
            by_cases hjk : j = k
            · subst hjk; rw [hSrk] at hsr; cases hsr
              exact readReg_writeReg_self st r (fc.initRegs r) hr0
            · have hne : r' ≠ r := fun heq => hjk ((checkSavedRegsValid_mem hSavedValid).2 j k r' r hsr hSrk heq)
              rw [readReg_writeReg_ne st r r' _ hne]; exact hPrev j r' (by omega) hsr
          have hUns1 : ∀ r', isCalleeSavedReg r' = true → fc.fplan.savedRegs.contains r' = false →
              readReg st1 r' = fc.initRegs r' := by
            intro r' hcs' hnc'
            have hne : r' ≠ r := fun heq => by
              subst heq
              have hIn : r' ∈ fc.fplan.savedRegs := List.mem_of_getElem? hSrk
              rw [List.contains_iff_mem.mpr hIn] at hnc'; cases hnc'
            rw [readReg_writeReg_ne st r r' _ hne]; exact hUns r' hcs' hnc'
          rcases checkEpilogueRestores_sim rest (k + 1) st1 (by simp at hkLen; omega)
              (fun j r' hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact hMatch (j + 1) r' hj)
              (fun r' hr' => hCs r' (List.mem_cons_of_mem _ hr'))
              hRest hCode (by dsimp only [st1]; rw [hPc, idxPc_add4, show baseIdx + k + 1 = baseIdx + (k + 1) by omega])
              (by rw [readReg_writeReg_ne st r regSp _ (Ne.symm hrSp)]; exact hSp) hSaved hPrev1 hUns1 with
            ⟨st', hRunRest, hPcEnd, hMemEnd, hSpEnd, hA0End, hA1End, hPrevEnd, hUnsEnd⟩
          have hOne := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
            (by rw [hPc, hPcNat]; omega) (by rw [hPc, hPcNat, hCodeLen]; omega) hStep1
            (fun _ _ _ => rfl)
          have hComb := runInCode_trans hOne hRunRest
          refine ⟨st', by simpa [Nat.add_comm] using hComb, by rw [hPcEnd]; congr 1; simp; omega, hMemEnd, hSpEnd,
            hA0End.trans (readReg_writeReg_ne st r regA0 _ (Ne.symm hrA0)),
            hA1End.trans (readReg_writeReg_ne st r regA1 _ (Ne.symm hrA1)),
            by simpa [show k + (rest.length + 1) = k + 1 + rest.length by omega] using hPrevEnd, hUnsEnd⟩

private theorem epilogue_sim {ctx : ProgCtx} (fc : FrameCtx ctx)
    {epStart : Nat} {st2 : MachineState} {retVal : UInt64}
    (hRest : checkEpilogueRestores ctx.prog fc.fplan.frameBytes epStart fc.fplan.savedRegs 0 = true)
    (hRaIns : ∃ iRa, ctx.prog[epStart + fc.fplan.savedRegs.length]? = some iRa ∧
      encodeInstr iRa = encodeInstr (.lw regRa regSp (UInt32.ofNat (fc.fplan.frameBytes - 4))))
    (hSpIns : ∃ iSp, ctx.prog[epStart + fc.fplan.savedRegs.length + 1]? = some iSp ∧
      encodeInstr iSp = encodeInstr (.addi regSp regSp (UInt32.ofNat fc.fplan.frameBytes)))
    (hRetIns : ∃ iRet, ctx.prog[epStart + fc.fplan.savedRegs.length + 2]? = some iRet ∧
      encodeInstr iRet = encodeInstr (.jalr regZero regRa 0))
    (hCode : CodeLoaded st2.mem ctx.basePc ctx.codeBytes)
    (hPc : st2.pc = idxPc ctx epStart)
    (hSp : readReg st2 regSp = frameSp fc)
    (hSaved : FrameSavedIntact st2.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs)
    (hUns : ∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg st2 r = fc.initRegs r)
    (hA0 : readReg st2 regA0 = lo32 retVal)
    (hA1 : fc.f.retTy.is64 = true → readReg st2 regA1 = hi32 retVal) :
    ∃ (steps : Nat) (stFinal : MachineState),
      RunInCode ctx.basePc ctx.codeBytes.length steps st2 stFinal ∧
      stFinal.pc = fc.initRa ∧
      stFinal.mem = st2.mem ∧
      readReg stFinal regSp = fc.initSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = fc.initRegs r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (fc.f.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) := by
  have hProProps := frameCtx_pro_props fc
  have hFbHi := hProProps.2.1
  have hSavedValid := hProProps.2.2.2.1
  have hCodeLen := progCtx_codeBytes_len ctx
  rcases hRaIns with ⟨iRa, hAtRa, hEncRa⟩
  rcases hSpIns with ⟨iSp, hAtSp, hEncSp⟩
  rcases hRetIns with ⟨iRet, hAtRet, hEncRet⟩
  rcases checkEpilogueRestores_sim fc.fplan.savedRegs 0 st2 (by omega)
      (fun j r hj => by simpa using hj) (checkSavedRegsValid_mem hSavedValid).1 hRest hCode
      (by simpa using hPc) hSp hSaved (fun j _ hj => by omega) hUns with
    ⟨st3, hRun3, hPc3, hMem3, hSp3, hA03, hA13, hRest3, hUns3⟩
  have hAllCs3 : ∀ r, isCalleeSavedReg r = true → readReg st3 r = fc.initRegs r := by
    intro r hcs
    cases hcont : fc.fplan.savedRegs.contains r with
    | false => exact hUns3 r hcs hcont
    | true =>
        rcases List.getElem?_of_mem (List.contains_iff_mem.mp hcont) with ⟨k, hkr⟩
        have hkLt : k < fc.fplan.savedRegs.length := (List.getElem?_eq_some_iff.mp hkr).1
        exact hRest3 k r (by omega) hkr
  -- Restore `ra`
  have hRaWf : (Instr.lw regRa regSp (UInt32.ofNat (fc.fplan.frameBytes - 4))).wf :=
    ⟨by decide, by decide, by
      have h : (UInt32.ofNat (fc.fplan.frameBytes - 4)).toNat = fc.fplan.frameBytes - 4 := Nat.mod_eq_of_lt (by omega)
      omega⟩
  have hRaEq := instr_eq_of_encode_eq
    ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 _ iRa hAtRa).1 hRaWf hEncRa
  subst hRaEq
  let st4 : MachineState :=
    { st3 with regs := writeReg st3 regRa fc.initRa,
               pc := idxPc ctx (epStart + fc.fplan.savedRegs.length + 1), steps := st3.steps + 1 }
  have hPc3' : st3.pc = idxPc ctx (epStart + fc.fplan.savedRegs.length) := by simpa using hPc3
  have hStep4 : stepUnified st3 = .ok st4 := by
    have hRwRa : readWordLE st3.mem (frameSp fc + UInt32.ofNat (fc.fplan.frameBytes - 4)) = some fc.initRa := by
      rw [hMem3]; exact hSaved.1
    rw [stepUnified_of_decoded (by rw [hMem3]; exact hCode) ctx.hDec ctx.hBaseAlign ctx.hBaseBound hAtRa hPc3']
    dsimp only [stepInstr]; rw [hSp3, sext12_ofNat_small (by omega), hRwRa, hPc3', idxPc_add4]
  have hRaLt : epStart + fc.fplan.savedRegs.length < ctx.prog.length := (List.getElem?_eq_some_iff.mp hAtRa).1
  have hRun4 := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
    (by rw [hPc3', idxPc_toNat_lt ctx hRaLt]; omega)
    (by rw [hPc3', idxPc_toNat_lt ctx hRaLt, hCodeLen]; omega) hStep4 (fun _ _ _ => rfl)
  -- Restore `sp`
  have hSpWf : (Instr.addi regSp regSp (UInt32.ofNat fc.fplan.frameBytes)).wf :=
    ⟨by decide, by decide, by
      have h : (UInt32.ofNat fc.fplan.frameBytes).toNat = fc.fplan.frameBytes := Nat.mod_eq_of_lt (by omega)
      omega⟩
  have hSpEq := instr_eq_of_encode_eq
    ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 _ iSp hAtSp).1 hSpWf hEncSp
  subst hSpEq
  have hSp4 : readReg st4 regSp = frameSp fc :=
    (readReg_writeReg_ne st3 regRa regSp _ (by decide)).trans hSp3
  let st5 : MachineState :=
    { st4 with regs := writeReg st4 regSp fc.initSp,
               pc := idxPc ctx (epStart + fc.fplan.savedRegs.length + 2), steps := st4.steps + 1 }
  have hStep5 : stepUnified st4 = .ok st5 := by
    rw [stepUnified_of_decoded (by dsimp only [st4]; rw [hMem3]; exact hCode) ctx.hDec ctx.hBaseAlign ctx.hBaseBound hAtSp rfl]
    dsimp only [stepInstr]; rw [hSp4, sext12_ofNat_small (by omega), frameSp, u32_sub_add_cancel, idxPc_add4]
  have hSpLtI : epStart + fc.fplan.savedRegs.length + 1 < ctx.prog.length := (List.getElem?_eq_some_iff.mp hAtSp).1
  have hRun5 := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
    (by dsimp only [st4]; rw [idxPc_toNat_lt ctx hSpLtI]; omega)
    (by dsimp only [st4]; rw [idxPc_toNat_lt ctx hSpLtI, hCodeLen]; omega) hStep5 (fun _ _ _ => rfl)
  -- Return `jalr zero, ra, 0`
  have hRetWf : (Instr.jalr regZero regRa 0).wf := ⟨by decide, by decide, by decide⟩
  have hRetEq := instr_eq_of_encode_eq
    ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 _ iRet hAtRet).1 hRetWf hEncRet
  subst hRetEq
  have hRa5 : readReg st5 regRa = fc.initRa :=
    (readReg_writeReg_ne st4 regSp regRa _ (by decide)).trans (readReg_writeReg_self st3 regRa fc.initRa (by decide))
  let st6 : MachineState := { st5 with pc := fc.initRa, steps := st5.steps + 1 }
  have hStep6 : stepUnified st5 = .ok st6 := by
    rw [stepUnified_of_decoded (by dsimp only [st5, st4]; rw [hMem3]; exact hCode) ctx.hDec ctx.hBaseAlign ctx.hBaseBound hAtRet rfl]
    dsimp only [stepInstr]
    have hTarg : (readReg st5 regRa + sext12 0) &&& 0xFFFFFFFE = fc.initRa := by
      rw [hRa5, show sext12 0 = 0 from rfl, UInt32.add_zero, u32_and_0xFFFFFFFE_of_aligned fc.hRaAlign]
    rw [hTarg]; simp [fc.hRaAlign, writeReg, regZero, st6]
  have hRetLt : epStart + fc.fplan.savedRegs.length + 2 < ctx.prog.length := (List.getElem?_eq_some_iff.mp hAtRet).1
  have hRun6 := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
    (by dsimp only [st5]; rw [idxPc_toNat_lt ctx hRetLt]; omega)
    (by dsimp only [st5]; rw [idxPc_toNat_lt ctx hRetLt, hCodeLen]; omega) hStep6 (fun _ _ _ => rfl)
  refine ⟨fc.fplan.savedRegs.length + 1 + 1 + 1, st6,
    runInCode_trans (runInCode_trans (runInCode_trans hRun3 hRun4) hRun5) hRun6, rfl, hMem3,
    readReg_writeReg_self st4 regSp fc.initSp (by decide), ?_, ?_, ?_⟩
  · intro r hcs
    have hneSp := (calleeSaved_ne_special hcs).2.2.2.1
    have hneRa := (calleeSaved_ne_special hcs).2.2.1
    exact (readReg_writeReg_ne st4 regSp r _ hneSp).trans
      ((readReg_writeReg_ne st3 regRa r _ hneRa).trans (hAllCs3 r hcs))
  · exact (readReg_writeReg_ne st4 regSp regA0 _ (by decide)).trans
      ((readReg_writeReg_ne st3 regRa regA0 _ (by decide)).trans (hA03.trans hA0))
  · intro h64
    exact (readReg_writeReg_ne st4 regSp regA1 _ (by decide)).trans
      ((readReg_writeReg_ne st3 regRa regA1 _ (by decide)).trans (hA13.trans (hA1 h64)))

private theorem validateFunctionV2_go_mem {m : ModuleV2} {f : FunctionV2} :
    ∀ (bs : List BlockV2) (defG : List Bool),
      validateFunctionV2.go m f bs defG = true →
      ∀ b ∈ bs, ∃ d0 d1, validateSingleBlockV2 m f b d0 = some d1
  | [], _, _, _, hm => by cases hm
  | b0 :: bs, defG, h, b, hm => by
      unfold validateFunctionV2.go at h
      cases hs : validateSingleBlockV2 m f b0 defG with
      | none => simp [hs] at h
      | some defG' =>
          simp only [hs] at h
          cases hm with
          | head => exact ⟨defG, defG', hs⟩
          | tail _ ht => exact validateFunctionV2_go_mem bs defG' h b ht

private theorem progCtx_block_valid (ctx : ProgCtx) {fi bi : Nat} {f : FunctionV2} {b : BlockV2}
    (hf : ctx.m.functions[fi]? = some f) (hb : f.blocks[bi]? = some b) :
    ∃ d0 d1, validateSingleBlockV2 ctx.m f b d0 = some d1 := by
  have hMod := ctx.hValMod
  unfold validateModuleV2 at hMod
  simp only [Bool.and_eq_true] at hMod
  have hvf : validateFunctionV2 ctx.m f = true := List.all_eq_true.mp hMod.2 f (List.mem_of_getElem? hf)
  unfold validateFunctionV2 at hvf
  cases h1 : (!isValidAsciiName f.name || f.blocks.isEmpty) with
  | true => simp [h1] at hvf
  | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hvf
      cases hb0 : f.blocks[0]? with
      | none => simp [hb0] at hvf
      | some b0 =>
          simp only [hb0] at hvf
          cases hpc : (b0.params.length != f.paramCount) with
          | true => simp [hpc] at hvf
          | false =>
              simp only [hpc, Bool.false_eq_true, ↓reduceIte] at hvf
              exact validateFunctionV2_go_mem f.blocks _ hvf b (List.mem_of_getElem? hb)

private theorem block_startIdx_le_prog {ctx : ProgCtx} {fc : FrameCtx ctx} {bi : Nat} {tb : Rv32iBlockPlan}
    (htb : fc.fplan.blocks[bi]? = some tb) : tb.startIdx ≤ ctx.prog.length := by
  have hProProps := frameCtx_pro_props fc
  have hbiLt : bi < fc.f.blocks.length := by
    have := (List.getElem?_eq_some_iff.mp htb).1; rw [hProProps.2.2.2.2.2.2.1] at this; exact this
  have hvb := List.all_eq_true.mp fc.hBlocks bi (List.mem_range.mpr hbiLt)
  unfold validateSingleRv32iBlock at hvb
  have hbf : ∃ b, fc.f.blocks[bi]? = some b := ⟨fc.f.blocks[bi], List.getElem?_eq_getElem hbiLt⟩
  rcases hbf with ⟨b, hbf⟩
  simp only [hbf, htb] at hvb
  by_cases hgt : tb.startIdx > ctx.prog.length
  · have hbd : (decide (tb.startIdx > tb.endIdx) || decide (tb.endIdx > ctx.prog.length) ||
        (tb.paramLocs.length != b.params.length)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp [hbd] at hvb
  · omega

/-- Intra-function CFG block simulation by induction on block fuel (handles arbitrary loops
    with zero stack growth across jumps/branches). -/
private theorem execBlock_sim {ctx : ProgCtx} (fc : FrameCtx ctx)
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel) :
    ∀ (fuelBlock : Nat), fuelBlock ≤ maxFuel →
    ∀ (bi : Nat) (block : BlockV2) (bplan : Rv32iBlockPlan)
      (paramVals env0 : List UInt64) (linMem0 finalMem : List UInt8) (retVal : UInt64) (finalFuel : Nat)
      (st0 : MachineState),
      fc.f.blocks[bi]? = some block →
      fc.fplan.blocks[bi]? = some bplan →
      paramVals.length = block.params.length →
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        block.params[j]? = some p → paramVals[j]? = some v → fc.f.valueTypes[p]? = some ty → maskVal ty v = v) →
      bindParams fc.f.valueTypes.length fc.f.valueTypes block.params paramVals = .ok env0 →
      linMem0.length = ctx.m.memSize →
      evalV2Core ctx.m fuelBlock linMem0 (.block fc.fi bi env0) = .ok (retVal, finalMem, finalFuel) →
      evalV2CorePeak (planFrameWeight ctx.plan) ctx.m fuelBlock linMem0 (.block fc.fi bi env0) ≤ fc.stackBudget - fc.fplan.frameBytes →
      CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st0.mem ctx.memBase linMem0 →
      st0.pc = idxPc ctx bplan.startIdx →
      readReg st0 regSp = frameSp fc →
      FrameSavedIntact st0.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs →
      (∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg st0 r = fc.initRegs r) →
      (ctx.m.memSize > 0 → readReg st0 regS11 = ctx.memBase) →
      LocsHoldValues (frameSp fc) st0 bplan.paramLocs paramVals →
      ∃ (steps : Nat) (stFinal : MachineState),
        RunInCode ctx.basePc ctx.codeBytes.length steps st0 stFinal ∧
        stFinal.pc = fc.initRa ∧
        readReg stFinal regSp = fc.initSp ∧
        (∀ r, isCalleeSavedReg r = true → readReg stFinal r = fc.initRegs r) ∧
        readReg stFinal regA0 = lo32 retVal ∧
        (fc.f.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
        CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded stFinal.mem ctx.memBase finalMem ∧
        MemEqOutside2 stFinal.mem st0.mem
          (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  intro fuelBlock
  induction fuelBlock using Nat.strongRecOn with
  | ind fuelBlock ih =>
      intro hFuelLe bi block bplan paramVals env0 linMem0 finalMem retVal finalFuel st0
        hBlk hBplan hPLen hPMask hBp hLinLen hEv hBlockPeak hCode0 hLin0 hPc0 hSp0 hSaved0 hUns0 hS110 hLocs0
      have hbiLt : bi < fc.f.blocks.length := (List.getElem?_eq_some_iff.mp hBlk).1
      have hvb := List.all_eq_true.mp fc.hBlocks bi (List.mem_range.mpr hbiLt)
      unfold validateSingleRv32iBlock at hvb; dsimp only at hvb
      simp only [hBlk, hBplan] at hvb
      cases hbd : (decide (bplan.startIdx > bplan.endIdx) || decide (bplan.endIdx > ctx.prog.length) ||
          (bplan.paramLocs.length != block.params.length)) with
      | true => simp [hbd] at hvb
      | false =>
          simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hvb
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbd
          cases hLow : lowerIrBlockSym [] ctx.m fc.f block with
          | none => simp [hLow] at hvb
          | some pLow =>
              rcases pLow with ⟨n1, irSym⟩; simp only [hLow] at hvb
              rcases progCtx_block_valid ctx fc.hFunc hBlk with ⟨d0, d1, hValBlk⟩
              rcases lowerIrBlockSym_sim fc.hFunc hBlk
                  (by rw [hLinLen]; have := ctx.hMemBound; omega)
                  hPMask hValBlk hBp hLow hEv hBlockPeak with
                ⟨allEffs, memEnd, fuelEnd, hWF1, hAllEffLen, hMemEndLen, hFuelEndLe, hExec1, hTermSpec⟩
              have hiMb := arenaIntern32_spec hWF1 (nd := .memBase) trivial
              have hRel0 : MachStateRel ctx fc (arenaIntern32 n1 .memBase).1 paramVals allEffs
                  { regs := (List.replicate 32 none).set regS11 (if ctx.m.memSize > 0 then some (arenaIntern32 n1 .memBase).2 else none)
                    spills := List.replicate fc.fplan.spillSlots none
                    effects := [] } st0 linMem0 false :=
                { hWF := hiMb.2.1
                  hNoSpec := ⟨by simp, fun r id hr => by
                    by_cases h27 : r = regS11
                    · subst h27; decide
                    · rw [List.getElem?_set_ne (Ne.symm h27)] at hr
                      simp only [List.getElem?_replicate] at hr; split at hr <;> cases hr⟩
                  hSpillsL := by simp
                  hCode := hCode0
                  hLin := hLin0
                  hLinLen := hLinLen
                  hSp := hSp0
                  hSaved := hSaved0
                  hUnsaved := hUns0
                  hRegs := fun r id hr => by
                    by_cases h27 : r = regS11
                    · subst h27
                      rw [List.getElem?_set_self (by simp; decide)] at hr
                      by_cases hm : ctx.m.memSize > 0
                      · simp only [hm, ↓reduceIte, Option.some.injEq] at hr; subst hr
                        exact ⟨hiMb.2.2.1, by rw [hS110 hm, evalSym32_memBase hiMb.2.2.2]⟩
                      · simp [hm] at hr
                    · rw [List.getElem?_set_ne (Ne.symm h27)] at hr
                      simp only [List.getElem?_replicate] at hr; split at hr <;> cases hr
                  hSpills := fun s id hs => by
                    simp only [List.getElem?_replicate] at hs; split at hs <;> cases hs
                  hS11 := fun hm _ => hS110 hm }
              cases hInit : initParamLocs fc.f fc.fplan (decide (ctx.m.memSize > 0))
                  (arenaIntern32 n1 .memBase).1 block.params bplan.paramLocs 0
                  { regs := (List.replicate 32 none).set regS11 (if ctx.m.memSize > 0 then some (arenaIntern32 n1 .memBase).2 else none)
                    spills := List.replicate fc.fplan.spillSlots none
                    effects := [] } with
              | none => simp only [hInit] at hvb; cases hvb
              | some pInit =>
                  rcases pInit with ⟨n3, stSym1⟩; simp only [hInit] at hvb
                  rcases initParamLocs_sim block.params bplan.paramLocs 0 _ n3 _ stSym1 hRel0 (by simpa using hLocs0) hInit with
                    ⟨heInit, hEff1Nil, hRel1⟩
                  have he13 := sym32ArenaExt_trans hiMb.1 heInit
                  cases hTerm : block.term with
                  | trap =>
                      rw [hTerm] at hTermSpec; cases hTermSpec
                  | ret rv =>
                      rw [hTerm] at hvb hTermSpec; dsimp only at hvb hTermSpec
                      rcases hTermSpec with ⟨hMemEq, _, _, hRetLoLt, hRetHiLt, hRetLoEv, hRetHiEv⟩
                      subst hMemEq
                      by_cases hShort : bplan.endIdx < bplan.startIdx + (fc.fplan.savedRegs.length + 3)
                      · simp [hShort] at hvb
                      · simp only [hShort, ↓reduceIte] at hvb
                        cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx
                            (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) true false stSym1 with
                        | none => simp [hsr] at hvb
                        | some pExec =>
                            rcases pExec with ⟨n4, stSym2⟩; simp only [hsr] at hvb
                            have hEffEq : stSym2.effects = irSym.effects := by
                              cases h : (stSym2.effects != irSym.effects) with
                              | true => simp [h] at hvb
                              | false => exact bne_eq_false_iff_eq.mp h
                            simp only [hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hvb
                            have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                ((bplan.endIdx - (fc.fplan.savedRegs.length + 3)) - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                            rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                              ⟨he34, _, _, _, _⟩
                            have he14 := sym32ArenaExt_trans he13 he34
                            rcases symExecRange_sim hCallIH (nFinal := n4) (remEffs := irSym.effects)
                                (fuelCur := fuelBlock) (fuelEnd := fuelEnd)
                                (by omega) hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                (by rw [hEffEq, hEff1Nil]; rfl)
                                (by rw [hEff1Nil]; exact execMachEffects_ext he14 hExec1) with
                              ⟨sBody, st2, hRunBody, hPc2, hRel2, hOutBody⟩
                            cases hra0 : readSymReg n4 stSym2 regA0 with
                            | none => simp [hra0] at hvb
                            | some pA0 =>
                                rcases pA0 with ⟨n5, a0Sym⟩; simp only [hra0] at hvb
                                rcases readSymReg_spec hRel2 hra0 with ⟨he45, hwf5, _, hValA0⟩
                                have hA0Eq : a0Sym = irSym.retPair.1 := by
                                  cases h : (a0Sym != irSym.retPair.1) with
                                  | true => simp [h] at hvb
                                  | false => exact bne_eq_false_iff_eq.mp h
                                simp only [hA0Eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hvb
                                have hA0Concrete : readReg st2 regA0 = lo32 retVal := by
                                  rw [hValA0, hA0Eq, evalSym32_ext (sym32ArenaExt_trans he14 he45) _ _ _ _ hRetLoLt, hRetLoEv]
                                have hA1Concrete : fc.f.retTy.is64 = true → readReg st2 regA1 = hi32 retVal := by
                                  intro h64
                                  simp only [h64, ↓reduceIte] at hvb
                                  cases hra1 : readSymReg n5 stSym2 regA1 with
                                  | none => simp only [hra1] at hvb; cases hvb
                                  | some pA1 =>
                                      rcases pA1 with ⟨n6, a1Sym⟩; simp only [hra1] at hvb
                                      cases heq : (a1Sym == irSym.retPair.2) with
                                      | false => simp only [heq, Bool.not_false, ↓reduceIte] at hvb; cases hvb
                                      | true =>
                                          rcases readSymReg_spec (machStateRel_ext he45 hwf5 hRel2) hra1 with ⟨he56, _, _, hValA1⟩
                                          rw [hValA1, beq_iff_eq.mp heq,
                                            evalSym32_ext (sym32ArenaExt_trans (sym32ArenaExt_trans he14 he45) he56) _ _ _ _ hRetHiLt, hRetHiEv]
                                have hAfterA1 :
                                    (if !checkEpilogueRestores ctx.prog fc.fplan.frameBytes
                                          (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) fc.fplan.savedRegs 0 then false
                                     else
                                       let raIdx := (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) + fc.fplan.savedRegs.length
                                       match ctx.prog[raIdx]?, ctx.prog[raIdx + 1]?, ctx.prog[raIdx + 2]? with
                                       | some iRa, some iSp, some iRet =>
                                           (encodeInstr iRa == encodeInstr (.lw regRa regSp (UInt32.ofNat (fc.fplan.frameBytes - 4)))) &&
                                           (encodeInstr iSp == encodeInstr (.addi regSp regSp (UInt32.ofNat fc.fplan.frameBytes))) &&
                                           (encodeInstr iRet == encodeInstr (.jalr regZero regRa 0))
                                       | _, _, _ => false) = true := by
                                  cases h64 : fc.f.retTy.is64 with
                                  | false => simp only [h64, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hvb; exact hvb
                                  | true =>
                                      simp only [h64, ↓reduceIte] at hvb
                                      cases hra1 : readSymReg n5 stSym2 regA1 with
                                      | none => simp only [hra1] at hvb; cases hvb
                                      | some pA1 =>
                                          rcases pA1 with ⟨n6, a1Sym⟩; simp only [hra1] at hvb
                                          cases heq : (a1Sym == irSym.retPair.2) with
                                          | false => simp only [heq, Bool.not_false, ↓reduceIte] at hvb; cases hvb
                                          | true => simp only [heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvb; exact hvb
                                cases hEpi : checkEpilogueRestores ctx.prog fc.fplan.frameBytes
                                    (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) fc.fplan.savedRegs 0 with
                                | false => simp only [hEpi, Bool.not_false, ↓reduceIte] at hAfterA1; cases hAfterA1
                                | true =>
                                    simp only [hEpi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAfterA1
                                    cases hiRa : ctx.prog[bplan.endIdx - (fc.fplan.savedRegs.length + 3) + fc.fplan.savedRegs.length]? with
                                    | none => simp only [hiRa] at hAfterA1; cases hAfterA1
                                    | some iRa =>
                                        cases hiSp : ctx.prog[bplan.endIdx - (fc.fplan.savedRegs.length + 3) + fc.fplan.savedRegs.length + 1]? with
                                        | none => simp only [hiRa, hiSp] at hAfterA1; cases hAfterA1
                                        | some iSp =>
                                            cases hiRet : ctx.prog[bplan.endIdx - (fc.fplan.savedRegs.length + 3) + fc.fplan.savedRegs.length + 2]? with
                                            | none => simp only [hiRa, hiSp, hiRet] at hAfterA1; cases hAfterA1
                                            | some iRet =>
                                                simp only [hiRa, hiSp, hiRet, Bool.and_eq_true, beq_iff_eq] at hAfterA1
                                                rcases epilogue_sim fc hEpi ⟨iRa, hiRa, hAfterA1.1.1⟩ ⟨iSp, hiSp, hAfterA1.1.2⟩
                                                    ⟨iRet, hiRet, hAfterA1.2⟩ hRel2.hCode hPc2 hRel2.hSp hRel2.hSaved hRel2.hUnsaved
                                                    hA0Concrete hA1Concrete with
                                                  ⟨sEpi, stFinal, hRunEpi, hPcF, hMemF, hSpF, hCsF, hA0F, hA1F⟩
                                                exact ⟨sBody + sEpi, stFinal, runInCode_trans hRunBody hRunEpi, hPcF, hSpF, hCsF,
                                                  hA0F, hA1F, by rw [hMemF]; exact hRel2.hCode,
                                                  by rw [hMemF]; exact hRel2.hLin, by rw [hMemF]; exact hOutBody⟩
                  | jump target _ =>
                      rw [hTerm] at hvb hTermSpec; dsimp only at hvb hTermSpec
                      rcases hTermSpec with ⟨tb, nextArgs, nextEnv, fuelNext, hFuelNextEq, hTbBlk, hNextLen,
                        hEdgeLen, hNextMask, hEdgeVals, hNextBp, hNextEv, hNextPeak⟩
                      cases htbPlan : fc.fplan.blocks[target]? with
                      | none => simp [htbPlan] at hvb
                      | some tbPlan =>
                          simp only [htbPlan] at hvb
                          cases hce : checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tbPlan.startIdx with
                          | mk bodyEnd jumpOk =>
                              simp only [hce] at hvb
                              cases jumpOk with
                              | false => simp at hvb
                              | true =>
                                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvb
                                  cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bodyEnd true false stSym1 with
                                  | none => simp [hsr] at hvb
                                  | some pExec =>
                                      rcases pExec with ⟨n4, stSym2⟩
                                      simp only [hsr, Bool.and_eq_true, beq_iff_eq] at hvb
                                      rcases hvb with ⟨hEffEq, hMatchLocs⟩
                                      rcases checkEdgeJump_sim (by omega) (by omega) (block_startIdx_le_prog htbPlan) hce with
                                        ⟨hStartBody, _, hJump⟩
                                      have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                          (bodyEnd - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                                      rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                                        ⟨he34, _, _, _, _⟩
                                      have he14 := sym32ArenaExt_trans he13 he34
                                      rcases symExecRange_sim hCallIH (nFinal := n4) (remEffs := irSym.effects)
                                          (fuelCur := fuelBlock) (fuelEnd := fuelEnd)
                                          hStartBody hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                          (by rw [hEffEq, hEff1Nil]; rfl)
                                          (by rw [hEff1Nil]; exact execMachEffects_ext he14 hExec1) with
                                        ⟨sBody, st2, hRunBody, hPc2, hRel2, hOutBody⟩
                                      have hLocs2 := checkLocsMatchPairs_sim hRel2 tbPlan.paramLocs irSym.edge1Pairs nextArgs
                                        hMatchLocs hEdgeLen (fun j v lo hi hv hj => by
                                          rcases hEdgeVals j v lo hi hv hj with ⟨hlo, hhi, helo, hehi⟩
                                          exact ⟨by rw [evalSym32_ext he14 _ _ _ lo hlo, helo],
                                                 by rw [evalSym32_ext he14 _ _ _ hi hhi, hehi]⟩)
                                      rcases hJump st2 hRel2.hCode hPc2 with ⟨sJ, st3, hRunJ, hPc3, hRegs3, hMem3⟩
                                      have hRead3 : ∀ r, readReg st3 r = readReg st2 r := fun r => by simp [readReg, hRegs3]
                                      have hLocs3 : LocsHoldValues (frameSp fc) st3 tbPlan.paramLocs nextArgs := by
                                        have hTr : ∀ ls vs, LocsHoldValues (frameSp fc) st2 ls vs → LocsHoldValues (frameSp fc) st3 ls vs := by
                                          intro ls; induction ls with
                                          | nil => intro vs hv; cases vs <;> exact hv
                                          | cons l ls ihL =>
                                              intro vs hv; cases vs with
                                              | nil => exact hv
                                              | cons v vs =>
                                                  refine ⟨?_, ihL vs hv.2⟩
                                                  cases l <;> simp only [hRead3, hMem3] at hv ⊢ <;> exact hv.1
                                        exact hTr _ _ hLocs2
                                      rcases ih fuelNext (by omega) (by omega) target tb tbPlan nextArgs nextEnv memEnd finalMem
                                          retVal finalFuel st3 hTbBlk htbPlan hNextLen hNextMask hNextBp (hMemEndLen.trans hLinLen)
                                          hNextEv hNextPeak (by rw [hMem3]; exact hRel2.hCode) (by rw [hMem3]; exact hRel2.hLin) hPc3
                                          (by rw [hRead3]; exact hRel2.hSp) (by rw [hMem3]; exact hRel2.hSaved)
                                          (fun r hcs hnc => by rw [hRead3]; exact hRel2.hUnsaved r hcs hnc)
                                          (fun hm => by rw [hRead3]; exact hRel2.hS11 hm rfl) hLocs3 with
                                        ⟨sRest, stFinal, hRunRest, hPcF, hSpF, hCsF, hA0F, hA1F, hCodeF, hLinF, hOutRest⟩
                                      exact ⟨sBody + sJ + sRest, stFinal,
                                        runInCode_trans (runInCode_trans hRunBody hRunJ) hRunRest,
                                        hPcF, hSpF, hCsF, hA0F, hA1F, hCodeF, hLinF,
                                        memEqOutside2_trans (by rw [← hMem3]; exact hOutRest) hOutBody⟩
                  | brIf _ tt _ et _ =>
                      rw [hTerm] at hvb hTermSpec; dsimp only at hvb hTermSpec
                      rcases hTermSpec with ⟨taken, tb, nextArgs, nextEnv, fuelNext, hFuelNextEq, hCondLt, hCondEv,
                        hTbBlk, hNextLen, hEdgeLen, hNextMask, hEdgeVals, hNextBp, hNextEv, hNextPeak⟩
                      cases hBrBd : (decide (bplan.brIdx < bplan.startIdx) ||
                          decide (bplan.brIdx + 1 > bplan.elseStubIdx) ||
                          decide (bplan.elseStubIdx > bplan.endIdx)) with
                      | true => simp [hBrBd] at hvb
                      | false =>
                          simp only [hBrBd, Bool.false_eq_true, ↓reduceIte] at hvb
                          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBrBd
                          cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bplan.brIdx true false stSym1 with
                          | none => simp [hsr] at hvb
                          | some pExec =>
                              rcases pExec with ⟨n4, stSym2⟩; simp only [hsr] at hvb
                              have hEffEq : stSym2.effects = irSym.effects := by
                                cases h : (stSym2.effects != irSym.effects) with
                                | true => simp [h] at hvb
                                | false => exact bne_eq_false_iff_eq.mp h
                              simp only [hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hvb
                              have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                  (bplan.brIdx - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                              rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                                ⟨he34, _, _, _, _⟩
                              have he14 := sym32ArenaExt_trans he13 he34
                              rcases symExecRange_sim hCallIH (nFinal := n4) (remEffs := irSym.effects)
                                  (fuelCur := fuelBlock) (fuelEnd := fuelEnd)
                                  (by omega) hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                  (by rw [hEffEq, hEff1Nil]; rfl)
                                  (by rw [hEff1Nil]; exact execMachEffects_ext he14 hExec1) with
                                ⟨sBody, st2, hRunBody, hPc2, hRel2, hOutBody⟩
                              cases hBrAt : ctx.prog[bplan.brIdx]? with
                              | none => simp [hBrAt] at hvb
                              | some brIns =>
                                  simp only [hBrAt] at hvb
                                  cases hBrZ : asBranchZero brIns with
                                  | none => simp [hBrZ] at hvb
                                  | some pBr =>
                                      rcases pBr with ⟨isBne, condReg, imm13⟩; simp only [hBrZ] at hvb
                                      cases hRc : readSymReg n4 stSym2 condReg with
                                      | none => simp [hRc] at hvb
                                      | some pC =>
                                          rcases pC with ⟨n5, cSym⟩; simp only [hRc] at hvb
                                          rcases readSymReg_spec hRel2 hRc with ⟨he45, hwf5, _, hValCond⟩
                                          have hBrChk : ((cSym != irSym.condSym) ||
                                              (UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4)) = false := by
                                            cases h : ((cSym != irSym.condSym) ||
                                              (UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4)) with
                                            | true => simp [h] at hvb
                                            | false => rfl
                                          simp only [hBrChk, Bool.false_eq_true, ↓reduceIte] at hvb
                                          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBrChk
                                          rcases hBrChk with ⟨hcSymEq, hStubPc⟩
                                          have hCondConcrete : (readReg st2 condReg != 0) = taken := by
                                            rw [hValCond, hcSymEq, evalSym32_ext (sym32ArenaExt_trans he14 he45) _ _ _ _ hCondLt, hCondEv]
                                          have hCodeLen := progCtx_codeBytes_len ctx
                                          have hBrLt : bplan.brIdx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hBrAt).1
                                          have hBrPcNat := idxPc_toNat_lt ctx hBrLt
                                          have hRel5 := machStateRel_ext he45 hwf5 hRel2
                                          have hRel5Sec : MachStateRel ctx fc n5 paramVals allEffs
                                              { regs := stSym2.regs, spills := stSym2.spills, effects := [] } st2 memEnd false :=
                                            { hRel5 with }
                                          have hStubTarg : st2.pc + sext13 imm13 = idxPc ctx bplan.elseStubIdx := by
                                            rw [hPc2]; exact idxPc_add_delta ctx hStubPc
                                          have hBrNextPc : st2.pc + 4 = idxPc ctx (bplan.brIdx + 1) := by
                                            rw [hPc2]; exact idxPc_add4 ctx bplan.brIdx
                                          have hBrStep : stepUnified st2 =
                                              .ok { st2 with pc := idxPc ctx (if isBne == taken then bplan.elseStubIdx else bplan.brIdx + 1),
                                                             steps := st2.steps + 1 } := by
                                            rw [stepUnified_of_decoded hRel2.hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hBrAt hPc2]
                                            have hAlStub : (idxPc ctx bplan.elseStubIdx).toNat % 4 = 0 := idxPc_aligned ctx (by omega)
                                            have hAlFall : (idxPc ctx (bplan.brIdx + 1)).toNat % 4 = 0 := idxPc_aligned ctx (by omega)
                                            cases brIns with
                                            | beq rs1 rs2 imm =>
                                                simp only [asBranchZero] at hBrZ
                                                dsimp only [stepInstr]
                                                have hBrCond : isBne = false ∧ imm = imm13 ∧
                                                    (readReg st2 rs1 == readReg st2 rs2) = !taken := by
                                                  cases h2 : (rs2 == regZero) with
                                                  | true =>
                                                      simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                      rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                      refine ⟨rfl, rfl, ?_⟩
                                                      rw [beq_iff_eq.mp h2, show readReg st2 regZero = 0 from rfl]
                                                      cases taken <;> simp [bne] at hCondConcrete ⊢ <;> exact hCondConcrete
                                                  | false =>
                                                      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBrZ
                                                      cases h1 : (rs1 == regZero) with
                                                      | false => simp [h1] at hBrZ
                                                      | true =>
                                                          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                          rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                          refine ⟨rfl, rfl, ?_⟩
                                                          have hbc : (0 == readReg st2 rs2) = (readReg st2 rs2 == 0) := by
                                                            cases h : (0 == readReg st2 rs2) with
                                                            | true => simp [(beq_iff_eq.mp h).symm]
                                                            | false => exact (beq_false_of_ne (Ne.symm (beq_eq_false_iff_ne.mp h))).symm
                                                          rw [beq_iff_eq.mp h1, show readReg st2 regZero = 0 from rfl, hbc]
                                                          cases taken <;> simp [bne] at hCondConcrete ⊢ <;> exact hCondConcrete
                                                rcases hBrCond with ⟨rfl, rfl, hEq⟩
                                                rw [hEq, hStubTarg, hBrNextPc]
                                                cases taken <;> simp [hAlStub, hAlFall]
                                            | bne rs1 rs2 imm =>
                                                simp only [asBranchZero] at hBrZ
                                                dsimp only [stepInstr]
                                                have hBrCond : isBne = true ∧ imm = imm13 ∧
                                                    (readReg st2 rs1 != readReg st2 rs2) = taken := by
                                                  cases h2 : (rs2 == regZero) with
                                                  | true =>
                                                      simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                      rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                      refine ⟨rfl, rfl, ?_⟩
                                                      rw [beq_iff_eq.mp h2, show readReg st2 regZero = 0 from rfl]; exact hCondConcrete
                                                  | false =>
                                                      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBrZ
                                                      cases h1 : (rs1 == regZero) with
                                                      | false => simp [h1] at hBrZ
                                                      | true =>
                                                          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                          rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                          refine ⟨rfl, rfl, ?_⟩
                                                          have hbc : (0 == readReg st2 rs2) = (readReg st2 rs2 == 0) := by
                                                            cases h : (0 == readReg st2 rs2) with
                                                            | true => simp [(beq_iff_eq.mp h).symm]
                                                            | false => exact (beq_false_of_ne (Ne.symm (beq_eq_false_iff_ne.mp h))).symm
                                                          rw [beq_iff_eq.mp h1, show readReg st2 regZero = 0 from rfl]
                                                          unfold bne; rw [hbc]; exact hCondConcrete
                                                rcases hBrCond with ⟨rfl, rfl, hNe⟩
                                                rw [hNe, hStubTarg, hBrNextPc]
                                                cases taken <;> simp [hAlStub, hAlFall]
                                            | _ => simp [asBranchZero] at hBrZ
                                          let stBr : MachineState :=
                                            { st2 with pc := idxPc ctx (if isBne == taken then bplan.elseStubIdx else bplan.brIdx + 1),
                                                       steps := st2.steps + 1 }
                                          have hRunBr := runInCode_single (basePc := ctx.basePc) (codeLen := ctx.codeBytes.length)
                                            (by rw [hPc2, hBrPcNat]; omega) (by rw [hPc2, hBrPcNat, hCodeLen]; omega) hBrStep (fun _ _ _ => rfl)
                                          have hRelBr : MachStateRel ctx fc n5 paramVals allEffs stSym2 stBr memEnd false :=
                                            { hRel5 with }
                                          have hRelBrSec : MachStateRel ctx fc n5 paramVals allEffs
                                              { regs := stSym2.regs, spills := stSym2.spills, effects := [] } stBr memEnd false :=
                                            { hRel5Sec with }
                                          have hLiftPairs : ∀ (pairs : List (Nat × Nat)),
                                              (∀ (j : Nat) (v : UInt64) (lo hi : Nat),
                                                nextArgs[j]? = some v → pairs[j]? = some (lo, hi) →
                                                lo < n1.length ∧ hi < n1.length ∧
                                                evalSym32 n1 ctx.memBase paramVals allEffs lo = lo32 v ∧
                                                evalSym32 n1 ctx.memBase paramVals allEffs hi = hi32 v) →
                                              ∀ (nX : List Sym32), Sym32ArenaExt n1 nX →
                                              ∀ (j : Nat) (v : UInt64) (lo hi : Nat),
                                                nextArgs[j]? = some v → pairs[j]? = some (lo, hi) →
                                                lo < nX.length ∧ hi < nX.length ∧
                                                evalSym32 nX ctx.memBase paramVals allEffs lo = lo32 v ∧
                                                evalSym32 nX ctx.memBase paramVals allEffs hi = hi32 v := by
                                            intro pairs hp nX heX j v lo hi hv hj
                                            rcases hp j v lo hi hv hj with ⟨hlo, hhi, helo, hehi⟩
                                            exact ⟨Nat.lt_of_lt_of_le hlo heX.1, Nat.lt_of_lt_of_le hhi heX.1,
                                              by rw [evalSym32_ext heX _ _ _ lo hlo, helo],
                                              by rw [evalSym32_ext heX _ _ _ hi hhi, hehi]⟩
                                          have he15 := sym32ArenaExt_trans he14 he45
                                          have hFinishEdge : ∀ {slStart slEnd tgt : Nat} {pairs : List (Nat × Nat)}
                                              {nIn nOut : List Sym32} {stSymE : SymMachState},
                                              Sym32ArenaExt n5 nIn → Sym32ArenaWF nIn →
                                              MachStateRel ctx fc nIn paramVals allEffs stSymE stBr memEnd false →
                                              stBr.pc = idxPc ctx slStart →
                                              tgt = (if taken then tt else et) →
                                              pairs = (if taken then irSym.edge1Pairs else irSym.edge2Pairs) →
                                              validateEdgeSlice nIn ctx.m ctx.plan fc.fplan ctx.prog slStart slEnd tgt pairs stSymE = some nOut →
                                              ∃ (steps : Nat) (stFinal : MachineState),
                                                RunInCode ctx.basePc ctx.codeBytes.length steps st0 stFinal ∧
                                                stFinal.pc = fc.initRa ∧
                                                readReg stFinal regSp = fc.initSp ∧
                                                (∀ r, isCalleeSavedReg r = true → readReg stFinal r = fc.initRegs r) ∧
                                                readReg stFinal regA0 = lo32 retVal ∧
                                                (fc.f.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
                                                CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
                                                LinearMemLoaded stFinal.mem ctx.memBase finalMem ∧
                                                MemEqOutside2 stFinal.mem st0.mem
                                                  (fc.initSp.toNat - fc.stackBudget) fc.initSp.toNat
                                                  ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
                                            intro slStart slEnd tgt pairs nIn nOut stSymE he5In _ hRelE hPcE htgt hpairs hValE
                                            subst htgt; subst hpairs
                                            rcases validateEdgeSlice_sim hRelE hPcE hValE (fun _ h => block_startIdx_le_prog h)
                                                hEdgeLen (hLiftPairs _ hEdgeVals nIn (sym32ArenaExt_trans he15 he5In)) with
                                              ⟨tbPlan, sEdge, st3, htbPlan, hRunEdge, hPc3, hCode3, hLin3, hSp3, hSaved3, hUns3, hS113, hLocs3, hOutEdge⟩
                                            rcases ih fuelNext (by omega) (by omega) (if taken then tt else et) tb tbPlan
                                                nextArgs nextEnv memEnd finalMem retVal finalFuel st3 hTbBlk htbPlan hNextLen hNextMask
                                                hNextBp (hMemEndLen.trans hLinLen) hNextEv hNextPeak hCode3 hLin3 hPc3 hSp3 hSaved3 hUns3 hS113 hLocs3 with
                                              ⟨sRest, stFinal, hRunRest, hPcF, hSpF, hCsF, hA0F, hA1F, hCodeF, hLinF, hOutRest⟩
                                            exact ⟨sBody + 1 + sEdge + sRest, stFinal,
                                              runInCode_trans (runInCode_trans (runInCode_trans hRunBody hRunBr) hRunEdge) hRunRest,
                                              hPcF, hSpF, hCsF, hA0F, hA1F, hCodeF, hLinF,
                                              memEqOutside2_trans hOutRest (memEqOutside2_trans hOutEdge hOutBody)⟩
                                          cases isBne with
                                          | false =>
                                              simp only [Bool.not_false, ↓reduceIte] at hvb
                                              cases he1 : validateEdgeSlice n5 ctx.m ctx.plan fc.fplan ctx.prog
                                                  (bplan.brIdx + 1) bplan.elseStubIdx tt irSym.edge1Pairs stSym2 with
                                              | none => simp [he1] at hvb
                                              | some n6 =>
                                                  simp only [he1] at hvb
                                                  cases he2 : validateEdgeSlice n6 ctx.m ctx.plan fc.fplan ctx.prog
                                                      bplan.elseStubIdx bplan.endIdx et irSym.edge2Pairs
                                                      { regs := stSym2.regs, spills := stSym2.spills, effects := [] } with
                                                  | none => simp [he2] at hvb
                                                  | some n7 =>
                                                      cases taken with
                                                      | true =>
                                                          exact hFinishEdge (sym32ArenaExt_refl n5) hwf5 hRelBr rfl rfl rfl he1
                                                      | false =>
                                                          -- Need Sym32ArenaExt n5 n6 and Sym32ArenaWF n6 from he1!
                                                          have h56 : Sym32ArenaExt n5 n6 ∧ Sym32ArenaWF n6 := by
                                                            unfold validateEdgeSlice at he1
                                                            cases htb' : fc.fplan.blocks[tt]? with
                                                            | none => simp [htb'] at he1
                                                            | some tb' =>
                                                                simp only [htb'] at he1
                                                                cases hbd' : (decide (bplan.brIdx + 1 > bplan.elseStubIdx) || decide (bplan.elseStubIdx > ctx.prog.length)) with
                                                                | true => simp [hbd'] at he1
                                                                | false =>
                                                                    simp only [hbd', Bool.false_eq_true, ↓reduceIte] at he1
                                                                    cases hce' : checkEdgeJump ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tb'.startIdx with
                                                                    | mk me' jok' =>
                                                                        simp only [hce'] at he1
                                                                        cases jok' with
                                                                        | false => simp at he1
                                                                        | true =>
                                                                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he1
                                                                            cases hsr' : symExecRange n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) me' false false stSym2 with
                                                                            | none => simp [hsr'] at he1
                                                                            | some p' =>
                                                                                rcases p' with ⟨n6', st6'⟩; simp only [hsr'] at he1
                                                                                cases hcm' : checkLocsMatchPairs st6' tb'.paramLocs irSym.edge1Pairs with
                                                                                | false => simp [hcm'] at he1
                                                                                | true =>
                                                                                    simp only [hcm', ↓reduceIte, Option.some.injEq] at he1; subst he1
                                                                                    have hA : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog false false n5 (bplan.brIdx + 1) (me' - (bplan.brIdx + 1)) stSym2 = some (n6', st6') := hsr'
                                                                                    rcases symExecRangeAux_wf_ext _ _ n5 n6' stSym2 st6' (symMachStateWF_of_rel hRel5) hA with ⟨he56', hwf6', _, _, _⟩
                                                                                    exact ⟨he56', hwf6'.1⟩
                                                          exact hFinishEdge h56.1 h56.2 (machStateRel_ext h56.1 h56.2 hRelBrSec) rfl rfl rfl he2
                                          | true =>
                                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvb
                                              cases he1 : validateEdgeSlice n5 ctx.m ctx.plan fc.fplan ctx.prog
                                                  (bplan.brIdx + 1) bplan.elseStubIdx et irSym.edge2Pairs stSym2 with
                                              | none => simp [he1] at hvb
                                              | some n6 =>
                                                  simp only [he1] at hvb
                                                  cases he2 : validateEdgeSlice n6 ctx.m ctx.plan fc.fplan ctx.prog
                                                      bplan.elseStubIdx bplan.endIdx tt irSym.edge1Pairs
                                                      { regs := stSym2.regs, spills := stSym2.spills, effects := [] } with
                                                  | none => simp [he2] at hvb
                                                  | some n7 =>
                                                      cases taken with
                                                      | false =>
                                                          exact hFinishEdge (sym32ArenaExt_refl n5) hwf5 hRelBr rfl rfl rfl he1
                                                      | true =>
                                                          have h56 : Sym32ArenaExt n5 n6 ∧ Sym32ArenaWF n6 := by
                                                            unfold validateEdgeSlice at he1
                                                            cases htb' : fc.fplan.blocks[et]? with
                                                            | none => simp [htb'] at he1
                                                            | some tb' =>
                                                                simp only [htb'] at he1
                                                                cases hbd' : (decide (bplan.brIdx + 1 > bplan.elseStubIdx) || decide (bplan.elseStubIdx > ctx.prog.length)) with
                                                                | true => simp [hbd'] at he1
                                                                | false =>
                                                                    simp only [hbd', Bool.false_eq_true, ↓reduceIte] at he1
                                                                    cases hce' : checkEdgeJump ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tb'.startIdx with
                                                                    | mk me' jok' =>
                                                                        simp only [hce'] at he1
                                                                        cases jok' with
                                                                        | false => simp at he1
                                                                        | true =>
                                                                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he1
                                                                            cases hsr' : symExecRange n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) me' false false stSym2 with
                                                                            | none => simp [hsr'] at he1
                                                                            | some p' =>
                                                                                rcases p' with ⟨n6', st6'⟩; simp only [hsr'] at he1
                                                                                cases hcm' : checkLocsMatchPairs st6' tb'.paramLocs irSym.edge2Pairs with
                                                                                | false => simp [hcm'] at he1
                                                                                | true =>
                                                                                    simp only [hcm', ↓reduceIte, Option.some.injEq] at he1; subst he1
                                                                                    have hA : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog false false n5 (bplan.brIdx + 1) (me' - (bplan.brIdx + 1)) stSym2 = some (n6', st6') := hsr'
                                                                                    rcases symExecRangeAux_wf_ext _ _ n5 n6' stSym2 st6' (symMachStateWF_of_rel hRel5) hA with ⟨he56', hwf6', _, _, _⟩
                                                                                    exact ⟨he56', hwf6'.1⟩
                                                          exact hFinishEdge h56.1 h56.2 (machStateRel_ext h56.1 h56.2 hRelBrSec) rfl rfl rfl he2

/-- Full function-level simulation by induction on `maxFuel` (handles arbitrary mutual recursion
    and arbitrary loops with exact peak-stack accounting). -/
private theorem execFunc_sim (ctx : ProgCtx) : ∀ (maxFuel : Nat), FuncCorrectAt ctx maxFuel
  | 0 => by
      intro fuel hle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEv
      have hz : fuel = 0 := by omega
      subst hz; simp [evalFuncV2] at hEv
  | k + 1 => by
      have ih := execFunc_sim ctx k
      intro fuel hFuelLe fi f fplan b0 args linMem0 linMem1 retVal remFuel st0 stackBudget
        hf hfp hb0 hArgsLen hArgsMask hLinLen hEv hCode hLin hPc hSpAl hRaAl hBudLe hBudPeak
        hCodeStack hMemStack hA0 hFlat
      by_cases hle : fuel ≤ k
      · exact ih fuel hle fi f fplan b0 args linMem0 linMem1 retVal remFuel st0 stackBudget
          hf hfp hb0 hArgsLen hArgsMask hLinLen hEv hCode hLin hPc hSpAl hRaAl hBudLe hBudPeak
          hCodeStack hMemStack hA0 hFlat
      · have hfeq : fuel = k + 1 := by omega
        subst hfeq
        unfold evalFuncV2 at hEv
        simp only [hf, hb0] at hEv
        cases hbp : bindParams f.valueTypes.length f.valueTypes b0.params args with
        | error e => simp [hbp] at hEv
        | ok env0 =>
            simp only [hbp] at hEv
            rcases progCtx_func_valid ctx hf hfp with ⟨hPro, hBlocks⟩
            unfold evalFuncV2Peak planFrameWeight at hBudPeak
            simp only [hf, hb0, hbp, hfp] at hBudPeak
            have hBudMin : fplan.frameBytes ≤ stackBudget := by omega
            have hBlockPeak : evalV2CorePeak (planFrameWeight ctx.plan) ctx.m k linMem0 (.block fi 0 env0) ≤
                stackBudget - fplan.frameBytes := by
              unfold planFrameWeight; omega
            let fc : FrameCtx ctx :=
              { fi := fi, f := f, fplan := fplan,
                initSp := readReg st0 regSp, initRa := readReg st0 regRa,
                initRegs := fun r => readReg st0 r, stackBudget := stackBudget,
                hFunc := hf, hFplan := hfp, hPro := hPro, hBlocks := hBlocks,
                hSpAlign := hSpAl, hRaAlign := hRaAl, hBudgetLe := hBudLe,
                hBudgetMin := hBudMin, hCodeStack := hCodeStack, hMemStack := hMemStack }
            rcases prologue_sim fc hb0 hArgsLen hArgsMask hLinLen hCode hLin hPc rfl rfl (fun _ _ => rfl) hA0 hFlat with
              ⟨bp0, sPro, st1, hbp0, hRunPro, hPc1, hCode1, hLin1, hSp1, hSaved1, hUns1, hS111, hLocs1, hOutPro⟩
            rcases execBlock_sim fc ih k (Nat.le_refl k) 0 b0 bp0 args env0 linMem0 linMem1 retVal remFuel st1
                hb0 hbp0 hArgsLen hArgsMask hbp hLinLen hEv hBlockPeak hCode1 hLin1 hPc1 hSp1 hSaved1 hUns1 hS111 hLocs1 with
              ⟨sBlk, stFinal, hRunBlk, hPcF, hSpF, hCsF, hA0F, hA1F, hCodeF, hLinF, hOutBlk⟩
            exact ⟨sPro + sBlk, stFinal, runInCode_trans hRunPro hRunBlk, hPcF, hSpF, hCsF,
              hA0F, hA1F, hCodeF, hLinF, memEqOutside2_trans hOutBlk hOutPro⟩

/-- Every function in a Gate-2-validated plan has frame size `≤ 1024` bytes, so the exact peak
    active stack bytes never exceed `evalModuleV2CallDepth * 1024`. -/
theorem validateRv32iV2_peakStack_le_callDepth
    {m : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8}
    (hVal : validateRv32iV2 m plan codeBytes = true)
    (fi : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak (planFrameWeight plan) m fi args initMem fuel ≤
      evalModuleV2CallDepth m fi args initMem fuel * 1024 := by
  apply evalFuncV2Peak_le_callDepth_mul
  intro idx hIdxLt
  unfold planFrameWeight
  cases hfp : plan.funcs[idx]? with
  | none => exact Nat.le_refl 1024
  | some fplan =>
      dsimp only
      unfold validateRv32iV2 at hVal
      cases hvm : validateModuleV2 m with
      | false => simp [hvm] at hVal
      | true =>
          simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
          cases hfl : (plan.funcs.length != m.functions.length) with
          | true => simp [hfl] at hVal
          | false =>
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hVal
              by_cases hcl : codeBytes.length > 65536
              · simp [hcl] at hVal
              · simp only [hcl, ↓reduceIte] at hVal
                unfold decodeCodeBytes at hVal
                cases hempty : codeBytes.isEmpty with
                | true => simp [hempty] at hVal
                | false =>
                    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hVal
                    cases hdec : decodeProgram codeBytes with
                    | none => simp [hdec] at hVal
                    | some prog =>
                        simp only [hdec] at hVal
                        have hAll := List.all_eq_true.mp hVal idx (List.mem_range.mpr hIdxLt)
                        have hf : m.functions[idx]? = some (m.functions[idx]'hIdxLt) := List.getElem?_eq_getElem hIdxLt
                        simp only [hf, hfp, Bool.and_eq_true] at hAll
                        have hPro := hAll.1
                        unfold validateFuncPrologue at hPro; dsimp only at hPro
                        by_cases hgt : fplan.frameBytes > 1024
                        · have h1 : (decide (fplan.frameBytes < 16) || decide (fplan.frameBytes > 1024) || (fplan.frameBytes % 16 != 0)) = true := by
                            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                          simp [h1] at hPro
                        · omega

/--
  **Gate 2 Soundness Theorem (`validateRv32iV2_sound`)**

  Whenever `validateRv32iV2 m plan codeBytes = true` and `evalModuleV2 m fi args initMem fuel = .ok (retVal, finalMem)`
  on canonically masked arguments `args`, executing the exact raw `.text` machine-code bytes `codeBytes`
  directly under unified von Neumann RV32I operational semantics (`runUntilPcUnified`) from entry `fplan.entryIdx`
  with a disjoint stack budget covering the exact peak active call-stack bytes
  `evalFuncV2Peak (planFrameWeight plan) m fi args initMem fuel ≤ stackBudget`
  (independent of loop iteration count; in particular `evalModuleV2CallDepth m fi args initMem fuel * 1024 ≤ stackBudget` suffices):
  * terminates in some `steps` with zero traps (and for every step budget `stepFuel ≥ steps`),
  * reaches `stFinal.pc = initRa`,
  * restores `sp` and all callee-saved registers `s0..s11`,
  * returns `a0 = lo32 retVal` (and `a1 = hi32 retVal` when `f.retTy.is64`),
  * updates linear memory at `[memBase, memBase + m.memSize)` identically to `finalMem`,
  * preserves `.text` (`CodeLoaded`) and all memory outside `[initSp - stackBudget, initSp)` and `[memBase, memBase + m.memSize)`.
-/
theorem validateRv32iV2_sound
    {m : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8}
    {fi : Nat} {f : FunctionV2} {fplan : Rv32iFuncPlan} {b0 : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hVal : validateRv32iV2 m plan codeBytes = true)
    (hf : m.functions[fi]? = some f)
    (hfp : plan.funcs[fi]? = some fplan)
    (hb0 : f.blocks[0]? = some b0)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 m fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + codeBytes.length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + m.memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
      memBase.toNat (memBase.toNat + m.memSize))
    (hCode : CodeLoaded st0.mem basePc codeBytes)
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hRaOut : (readReg st0 regRa).toNat < basePc.toNat ∨
      basePc.toNat + codeBytes.length ≤ (readReg st0 regRa).toNat)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeight plan) m fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + m.memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : m.memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args f b0.params args
             let startReg := if m.memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (f.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
      CodeLoaded stFinal.mem basePc codeBytes ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + m.memSize) := by
  unfold validateRv32iV2 at hVal
  cases hvm : validateModuleV2 m with
  | false => simp [hvm] at hVal
  | true =>
      simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
      cases hfl : (plan.funcs.length != m.functions.length) with
      | true => simp [hfl] at hVal
      | false =>
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hVal
          by_cases hcl : codeBytes.length > 65536
          · simp [hcl] at hVal
          · simp only [hcl, ↓reduceIte] at hVal
            unfold decodeCodeBytes at hVal
            cases hempty : codeBytes.isEmpty with
            | true => simp [hempty] at hVal
            | false =>
                simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hVal
                cases hdec : decodeProgram codeBytes with
                | none => simp [hdec] at hVal
                | some prog =>
                    simp only [hdec] at hVal
                    let ctx : ProgCtx :=
                      { m := m, plan := plan, codeBytes := codeBytes, prog := prog,
                        basePc := basePc, memBase := memBase,
                        hValMod := hvm, hFuncLen := bne_eq_false_iff_eq.mp hfl,
                        hCodeLen := by omega, hDec := hdec, hPlanFuncs := hVal,
                        hBaseAlign := hBaseAlign, hBaseBound := hBaseBound,
                        hMemAlign := hMemAlign, hMemBound := hMemBound, hCodeMem := hCodeMem }
                    unfold evalModuleV2 at hEval
                    simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf] at hEval
                    cases hAr : (args.length != f.paramCount) with
                    | true => simp [hAr] at hEval
                    | false =>
                        simp only [hAr, Bool.false_eq_true, ↓reduceIte] at hEval
                        cases hMs : (initMem.length != m.memSize) with
                        | true => simp [hMs] at hEval
                        | false =>
                            simp only [hMs, Bool.false_eq_true, ↓reduceIte] at hEval
                            cases hevf : evalFuncV2 m fi args initMem fuel with
                            | error e => simp [hevf] at hEval
                            | ok r =>
                                rcases r with ⟨rv, fm, remF⟩
                                simp only [hevf, Except.ok.injEq, Prod.mk.injEq] at hEval
                                rcases hEval with ⟨rfl, rfl⟩
                                have hB0Len : b0.params.length = f.paramCount := by
                                  unfold validateModuleV2 at hvm; simp only [Bool.and_eq_true] at hvm
                                  have hvf := List.all_eq_true.mp hvm.2 f (List.mem_of_getElem? hf)
                                  unfold validateFunctionV2 at hvf
                                  cases h1 : (!isValidAsciiName f.name || f.blocks.isEmpty) with
                                  | true => simp [h1] at hvf
                                  | false =>
                                      simp only [h1, Bool.false_eq_true, ↓reduceIte, hb0] at hvf
                                      cases hpc : (b0.params.length != f.paramCount) with
                                      | true => simp [hpc] at hvf
                                      | false => exact bne_eq_false_iff_eq.mp hpc
                                have hArgsLen : args.length = b0.params.length :=
                                  (bne_eq_false_iff_eq.mp hAr).trans hB0Len.symm
                                rcases execFunc_sim ctx fuel fuel (Nat.le_refl fuel) fi f fplan b0 args initMem fm rv remF st0
                                    stackBudget hf hfp hb0 hArgsLen hArgsMask (bne_eq_false_iff_eq.mp hMs) hevf
                                    hCode hLin hPc0 hSpAlign hRaAlign hBudgetLe hBudgetPeak hCodeStack hMemStack hA0 hFlat with
                                  ⟨steps, stFinal, hRun, hEndPc, hEndSp, hEndCs, hEndA0, hEndA1, hEndCode, hEndLin, hEndOut⟩
                                exact ⟨steps, stFinal,
                                  runInCode_to_runUntilPcUnified hRun hEndPc hRaOut,
                                  hEndPc, hEndSp, hEndCs, hEndA0, hEndA1, hEndCode, hEndLin, hEndOut⟩

/-! ## Trapped-Execution Gate 2 Soundness (`validateRv32iV2_sound_trapped`) -/

/-- Intra-function CFG block simulation for trapped runs (`evalV2Core = .error .trapped`). -/
private theorem execBlock_sim_trap {ctx : ProgCtx} (fc : FrameCtx ctx)
    {maxFuel : Nat} (hCallIH : FuncCorrectAt ctx maxFuel) (hCallTrapIH : FuncTrappedAt ctx maxFuel) :
    ∀ (fuelBlock : Nat), fuelBlock ≤ maxFuel →
    ∀ (bi : Nat) (block : BlockV2) (bplan : Rv32iBlockPlan)
      (paramVals env0 : List UInt64) (linMem0 : List UInt8) (st0 : MachineState),
      fc.f.blocks[bi]? = some block →
      fc.fplan.blocks[bi]? = some bplan →
      paramVals.length = block.params.length →
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        block.params[j]? = some p → paramVals[j]? = some v → fc.f.valueTypes[p]? = some ty → maskVal ty v = v) →
      bindParams fc.f.valueTypes.length fc.f.valueTypes block.params paramVals = .ok env0 →
      linMem0.length = ctx.m.memSize →
      evalV2Core ctx.m fuelBlock linMem0 (.block fc.fi bi env0) = .error .trapped →
      evalV2CorePeak (planFrameWeight ctx.plan) ctx.m fuelBlock linMem0 (.block fc.fi bi env0) ≤ fc.stackBudget - fc.fplan.frameBytes →
      CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st0.mem ctx.memBase linMem0 →
      st0.pc = idxPc ctx bplan.startIdx →
      readReg st0 regSp = frameSp fc →
      FrameSavedIntact st0.mem (frameSp fc) fc.fplan fc.initRa fc.initRegs →
      (∀ r, isCalleeSavedReg r = true → fc.fplan.savedRegs.contains r = false → readReg st0 r = fc.initRegs r) →
      (ctx.m.memSize > 0 → readReg st0 regS11 = ctx.memBase) →
      LocsHoldValues (frameSp fc) st0 bplan.paramLocs paramVals →
      TrappedOutcome ctx fc st0 := by
  intro fuelBlock
  induction fuelBlock using Nat.strongRecOn with
  | ind fuelBlock ih =>
      intro hFuelLe bi block bplan paramVals env0 linMem0 st0
        hBlk hBplan hPLen hPMask hBp hLinLen hEv hBlockPeak hCode0 hLin0 hPc0 hSp0 hSaved0 hUns0 hS110 hLocs0
      have hbiLt : bi < fc.f.blocks.length := (List.getElem?_eq_some_iff.mp hBlk).1
      have hvb := List.all_eq_true.mp fc.hBlocks bi (List.mem_range.mpr hbiLt)
      unfold validateSingleRv32iBlock at hvb; dsimp only at hvb
      simp only [hBlk, hBplan] at hvb
      cases hbd : (decide (bplan.startIdx > bplan.endIdx) || decide (bplan.endIdx > ctx.prog.length) ||
          (bplan.paramLocs.length != block.params.length)) with
      | true => simp [hbd] at hvb
      | false =>
          simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hvb
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbd
          cases hLow : lowerIrBlockSym [] ctx.m fc.f block with
          | none => simp [hLow] at hvb
          | some pLow =>
              rcases pLow with ⟨n1, irSym⟩; simp only [hLow] at hvb
              rcases progCtx_block_valid ctx fc.hFunc hBlk with ⟨d0, d1, hValBlk⟩
              have hTrapSim := lowerIrBlockSym_sim_trapped (mb := ctx.memBase) fc.hFunc hBlk
                (by rw [hLinLen]; have := ctx.hMemBound; omega)
                hPMask hValBlk hBp hLow hEv hBlockPeak
              -- Helper for building the initial symbolic machine state
              have hBuildRel1 : ∀ (allEffs : List (UInt32 × UInt32)), Sym32ArenaWF n1 →
                  ∃ n3 stSym1,
                    Sym32ArenaExt n1 n3 ∧ stSym1.effects = [] ∧
                    MachStateRel ctx fc n3 paramVals allEffs stSym1 st0 linMem0 false ∧
                    (match block.term with
                     | .trap =>
                         (if bplan.endIdx ≤ bplan.startIdx then false
                          else match symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx (bplan.endIdx - 1) true false stSym1 with
                               | none => false
                               | some (_, st2) =>
                                   if st2.effects != irSym.effects then false
                                   else match ctx.prog[bplan.endIdx - 1]? with
                                        | some iTrap => encodeInstr iTrap == encodeInstr (.jal regZero 0)
                                        | none => false) = true
                     | .ret _ =>
                         (if bplan.endIdx < bplan.startIdx + (fc.fplan.savedRegs.length + 3) then false
                          else match symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx
                              (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) true false stSym1 with
                               | none => false
                               | some (_, st2) => st2.effects == irSym.effects) = true
                     | .jump target _ =>
                         (match fc.fplan.blocks[target]? with
                          | none => false
                          | some tb =>
                              let (bodyEnd, jumpOk) := checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tb.startIdx
                              if !jumpOk then false
                              else match symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bodyEnd true false stSym1 with
                                   | none => false
                                   | some (_, st2) => (st2.effects == irSym.effects) && checkLocsMatchPairs st2 tb.paramLocs irSym.edge1Pairs) = true
                     | .brIf _ tt _ et _ =>
                         (if bplan.brIdx < bplan.startIdx || bplan.brIdx + 1 > bplan.elseStubIdx || bplan.elseStubIdx > bplan.endIdx then false
                          else match symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bplan.brIdx true false stSym1 with
                               | none => false
                               | some (n4, st2) =>
                                   if st2.effects != irSym.effects then false
                                   else match ctx.prog[bplan.brIdx]? with
                                        | none => false
                                        | some brIns =>
                                            match asBranchZero brIns with
                                            | none => false
                                            | some (isBne, condReg, imm13) =>
                                                match readSymReg n4 st2 condReg with
                                                | none => false
                                                | some (n5, cSym) =>
                                                    if cSym != irSym.condSym || UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4 then false
                                                    else
                                                      let stSecond : SymMachState := { regs := st2.regs, spills := st2.spills, effects := [] }
                                                      if !isBne then
                                                        match validateEdgeSlice n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tt irSym.edge1Pairs st2 with
                                                        | some n6 => (validateEdgeSlice n6 ctx.m ctx.plan fc.fplan ctx.prog bplan.elseStubIdx bplan.endIdx et irSym.edge2Pairs stSecond).isSome
                                                        | none => false
                                                      else
                                                        match validateEdgeSlice n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx et irSym.edge2Pairs st2 with
                                                        | some n6 => (validateEdgeSlice n6 ctx.m ctx.plan fc.fplan ctx.prog bplan.elseStubIdx bplan.endIdx tt irSym.edge1Pairs stSecond).isSome
                                                        | none => false) = true) := by
                intro allEffs hWF1
                have hiMb := arenaIntern32_spec hWF1 (nd := .memBase) trivial
                have hRel0 : MachStateRel ctx fc (arenaIntern32 n1 .memBase).1 paramVals allEffs
                    { regs := (List.replicate 32 none).set regS11 (if ctx.m.memSize > 0 then some (arenaIntern32 n1 .memBase).2 else none)
                      spills := List.replicate fc.fplan.spillSlots none
                      effects := [] } st0 linMem0 false :=
                  { hWF := hiMb.2.1
                    hNoSpec := ⟨by simp, fun r id hr => by
                      by_cases h27 : r = regS11
                      · subst h27; decide
                      · rw [List.getElem?_set_ne (Ne.symm h27)] at hr
                        simp only [List.getElem?_replicate] at hr; split at hr <;> cases hr⟩
                    hSpillsL := by simp
                    hCode := hCode0
                    hLin := hLin0
                    hLinLen := hLinLen
                    hSp := hSp0
                    hSaved := hSaved0
                    hUnsaved := hUns0
                    hRegs := fun r id hr => by
                      by_cases h27 : r = regS11
                      · subst h27
                        rw [List.getElem?_set_self (by simp; decide)] at hr
                        by_cases hm : ctx.m.memSize > 0
                        · simp only [hm, ↓reduceIte, Option.some.injEq] at hr; subst hr
                          exact ⟨hiMb.2.2.1, by rw [hS110 hm, evalSym32_memBase hiMb.2.2.2]⟩
                        · simp [hm] at hr
                      · rw [List.getElem?_set_ne (Ne.symm h27)] at hr
                        simp only [List.getElem?_replicate] at hr; split at hr <;> cases hr
                    hSpills := fun s id hs => by
                      simp only [List.getElem?_replicate] at hs; split at hs <;> cases hs
                    hS11 := fun hm _ => hS110 hm }
                cases hInit : initParamLocs fc.f fc.fplan (decide (ctx.m.memSize > 0))
                    (arenaIntern32 n1 .memBase).1 block.params bplan.paramLocs 0
                    { regs := (List.replicate 32 none).set regS11 (if ctx.m.memSize > 0 then some (arenaIntern32 n1 .memBase).2 else none)
                      spills := List.replicate fc.fplan.spillSlots none
                      effects := [] } with
                | none => simp only [hInit] at hvb; cases hvb
                | some pInit =>
                    rcases pInit with ⟨n3, stSym1⟩; simp only [hInit] at hvb
                    rcases initParamLocs_sim block.params bplan.paramLocs 0 _ n3 _ stSym1 hRel0 (by simpa using hLocs0) hInit with
                      ⟨heInit, hEff1Nil, hRel1⟩
                    refine ⟨n3, stSym1, sym32ArenaExt_trans hiMb.1 heInit, hEff1Nil, hRel1, ?_⟩
                    cases hTerm : block.term with
                    | trap => rw [hTerm] at hvb; exact hvb
                    | ret _ =>
                        rw [hTerm] at hvb; dsimp only at hvb
                        by_cases hShort : bplan.endIdx < bplan.startIdx + (fc.fplan.savedRegs.length + 3)
                        · simp [hShort] at hvb
                        · simp only [hShort, ↓reduceIte] at hvb ⊢
                          cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx
                              (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) true false stSym1 with
                          | none => simp [hsr] at hvb
                          | some p2 =>
                              rcases p2 with ⟨n4, st2⟩; simp only [hsr] at hvb
                              cases hEf : (st2.effects != irSym.effects) with
                              | true => simp [hEf] at hvb
                              | false => exact beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hEf)
                    | jump _ _ => rw [hTerm] at hvb; exact hvb
                    | brIf _ _ _ _ _ => rw [hTerm] at hvb; exact hvb
              -- Note: extract `hWF1` directly from `lowerIrBlockSym` via `sym32ArenaWF` helper?
              -- Actually `ExecMachEffectsTrap` already fires during the body prefix BEFORE the terminator.
              rcases hTrapSim with hCallTr | hTermTr
              · rcases hCallTr with ⟨allEffs, hExecTr⟩
                -- Extract `Sym32ArenaWF n1` from `lowerIrBlockSym`
                have hWF1 : Sym32ArenaWF n1 :=
                  lowerIrBlockSym_wf (fun i _ _ _ h => by simp at h) hLow
                rcases hBuildRel1 allEffs hWF1 with ⟨n3, stSym1, he13, hEff1Nil, hRel1, hvbT⟩
                cases hTerm : block.term with
                | trap =>
                    rw [hTerm] at hvbT; dsimp only at hvbT
                    by_cases hLe : bplan.endIdx ≤ bplan.startIdx
                    · simp [hLe] at hvbT
                    · simp only [hLe, ↓reduceIte] at hvbT
                      cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx (bplan.endIdx - 1) true false stSym1 with
                      | none => simp [hsr] at hvbT
                      | some pExec =>
                          rcases pExec with ⟨n4, stSym2⟩; simp only [hsr] at hvbT
                          have hEffEq : stSym2.effects = irSym.effects := by
                            cases h : (stSym2.effects != irSym.effects) with
                            | true => simp [h] at hvbT
                            | false => exact bne_eq_false_iff_eq.mp h
                          have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                              ((bplan.endIdx - 1) - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                          rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                            ⟨he34, _, _, _, _⟩
                          exact symExecRange_sim_trap hCallIH hCallTrapIH hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                            (by rw [hEffEq, hEff1Nil]; rfl)
                            (by rw [hEff1Nil]; exact execMachEffectsTrap_ext (sym32ArenaExt_trans he13 he34) hExecTr)
                | ret _ =>
                    rw [hTerm] at hvbT; dsimp only at hvbT
                    by_cases hShort : bplan.endIdx < bplan.startIdx + (fc.fplan.savedRegs.length + 3)
                    · simp [hShort] at hvbT
                    · simp only [hShort, ↓reduceIte] at hvbT
                      cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx
                          (bplan.endIdx - (fc.fplan.savedRegs.length + 3)) true false stSym1 with
                      | none => simp [hsr] at hvbT
                      | some pExec =>
                          rcases pExec with ⟨n4, stSym2⟩; simp only [hsr, beq_iff_eq] at hvbT
                          have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                              ((bplan.endIdx - (fc.fplan.savedRegs.length + 3)) - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                          rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                            ⟨he34, _, _, _, _⟩
                          exact symExecRange_sim_trap hCallIH hCallTrapIH hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                            (by rw [hvbT, hEff1Nil]; rfl)
                            (by rw [hEff1Nil]; exact execMachEffectsTrap_ext (sym32ArenaExt_trans he13 he34) hExecTr)
                | jump target _ =>
                    rw [hTerm] at hvbT; dsimp only at hvbT
                    cases htbPlan : fc.fplan.blocks[target]? with
                    | none => simp [htbPlan] at hvbT
                    | some tbPlan =>
                        simp only [htbPlan] at hvbT
                        cases hce : checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tbPlan.startIdx with
                        | mk bodyEnd jumpOk =>
                            simp only [hce] at hvbT
                            cases jumpOk with
                            | false => simp at hvbT
                            | true =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvbT
                                cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bodyEnd true false stSym1 with
                                | none => simp [hsr] at hvbT
                                | some pExec =>
                                    rcases pExec with ⟨n4, stSym2⟩
                                    simp only [hsr, Bool.and_eq_true, beq_iff_eq] at hvbT
                                    have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                        (bodyEnd - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                                    rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                                      ⟨he34, _, _, _, _⟩
                                    exact symExecRange_sim_trap hCallIH hCallTrapIH hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                      (by rw [hvbT.1, hEff1Nil]; rfl)
                                      (by rw [hEff1Nil]; exact execMachEffectsTrap_ext (sym32ArenaExt_trans he13 he34) hExecTr)
                | brIf _ tt _ et _ =>
                    rw [hTerm] at hvbT; dsimp only at hvbT
                    cases hBrBd : (decide (bplan.brIdx < bplan.startIdx) ||
                        decide (bplan.brIdx + 1 > bplan.elseStubIdx) ||
                        decide (bplan.elseStubIdx > bplan.endIdx)) with
                    | true => simp [hBrBd] at hvbT
                    | false =>
                        simp only [hBrBd, Bool.false_eq_true, ↓reduceIte] at hvbT
                        cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bplan.brIdx true false stSym1 with
                        | none => simp [hsr] at hvbT
                        | some pExec =>
                            rcases pExec with ⟨n4, stSym2⟩; simp only [hsr] at hvbT
                            have hEffEq : stSym2.effects = irSym.effects := by
                              cases h : (stSym2.effects != irSym.effects) with
                              | true => simp [h] at hvbT
                              | false => exact bne_eq_false_iff_eq.mp h
                            have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                (bplan.brIdx - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                            rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                              ⟨he34, _, _, _, _⟩
                            exact symExecRange_sim_trap hCallIH hCallTrapIH hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                              (by rw [hEffEq, hEff1Nil]; rfl)
                              (by rw [hEff1Nil]; exact execMachEffectsTrap_ext (sym32ArenaExt_trans he13 he34) hExecTr)
              · rcases hTermTr with ⟨allEffs, memEnd, fuelEnd, hWF1, hAllEffLen, hMemEndLen, hFuelEndLe, hExec1, hTermSpec⟩
                rcases hBuildRel1 allEffs hWF1 with ⟨n3, stSym1, he13, hEff1Nil, hRel1, hvbT⟩
                cases hTerm : block.term with
                | ret _ => rw [hTerm] at hTermSpec; cases hTermSpec
                | trap =>
                    rw [hTerm] at hvbT; dsimp only at hvbT
                    by_cases hLe : bplan.endIdx ≤ bplan.startIdx
                    · simp [hLe] at hvbT
                    · simp only [hLe, ↓reduceIte] at hvbT
                      cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx (bplan.endIdx - 1) true false stSym1 with
                      | none => simp [hsr] at hvbT
                      | some pExec =>
                          rcases pExec with ⟨n4, stSym2⟩; simp only [hsr] at hvbT
                          have hEffEq : stSym2.effects = irSym.effects := by
                            cases h : (stSym2.effects != irSym.effects) with
                            | true => simp [h] at hvbT
                            | false => exact bne_eq_false_iff_eq.mp h
                          simp only [hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hvbT
                          cases hTrapAt : ctx.prog[bplan.endIdx - 1]? with
                          | none => simp [hTrapAt] at hvbT
                          | some iTrap =>
                              simp only [hTrapAt, beq_iff_eq] at hvbT
                              have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                  ((bplan.endIdx - 1) - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                              rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                                ⟨he34, _, _, _, _⟩
                              have he14 := sym32ArenaExt_trans he13 he34
                              rcases symExecRange_sim hCallIH (nFinal := n4) (remEffs := irSym.effects)
                                  (fuelCur := fuelBlock) (fuelEnd := fuelEnd)
                                  (by omega) hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                  (by rw [hEffEq, hEff1Nil]; rfl)
                                  (by rw [hEff1Nil]; exact execMachEffects_ext he14 hExec1) with
                                ⟨sBody, st2, hRunBody, hPc2, hRel2, hOutBody⟩
                              have hTrapIdxLt : bplan.endIdx - 1 < ctx.prog.length := (List.getElem?_eq_some_iff.mp hTrapAt).1
                              have hCodeLen := progCtx_codeBytes_len ctx
                              have hTrapPcNat := idxPc_toNat_lt ctx hTrapIdxLt
                              have hEnc := jal_zero_0_encoding
                              have hWord : readWordLE st2.mem (idxPc ctx (bplan.endIdx - 1)) = some 0x0000006F := by
                                have hDecSpec := decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec
                                have hCLen : ctx.codeBytes.length = 4 * ctx.prog.length := by rw [hDecSpec.1, Nat.mul_comm]
                                have hBB := ctx.hBaseBound
                                rcases hDecSpec.2 _ iTrap hTrapAt with ⟨_, hlt3, hdecIns⟩
                                have hPcEq : idxPc ctx (bplan.endIdx - 1) = ctx.basePc + UInt32.ofNat (4 * (bplan.endIdx - 1)) := by
                                  unfold idxPc; rw [u32_ofNat_mul4]
                                have hPcNat' : (idxPc ctx (bplan.endIdx - 1)).toNat = ctx.basePc.toNat + 4 * (bplan.endIdx - 1) := by
                                  rw [hPcEq]; exact u32_add_ofNat_toNat (by omega)
                                have hMod' : (idxPc ctx (bplan.endIdx - 1)).toNat % 4 = 0 := by have := ctx.hBaseAlign; omega
                                have hPlus : ∀ d ≤ 3, idxPc ctx (bplan.endIdx - 1) + UInt32.ofNat d =
                                    ctx.basePc + UInt32.ofNat (4 * (bplan.endIdx - 1) + d) := by
                                  intro d hd; apply u32_eq_of_toNat_eq
                                  rw [u32_add_ofNat_toNat (by omega), u32_add_ofNat_toNat (by omega), hPcNat']; omega
                                have hB : ∀ d (hd : d ≤ 3), st2.mem (idxPc ctx (bplan.endIdx - 1) + UInt32.ofNat d) =
                                    ctx.codeBytes[4 * (bplan.endIdx - 1) + d]'(by omega) := fun d hd => by
                                  rw [hPlus d hd]; exact hRel2.hCode (4 * (bplan.endIdx - 1) + d) (by omega)
                                have h0 := hB 0 (by omega)
                                rw [show idxPc ctx (bplan.endIdx - 1) + UInt32.ofNat 0 = idxPc ctx (bplan.endIdx - 1) from UInt32.add_zero _] at h0
                                have h1 : st2.mem (idxPc ctx (bplan.endIdx - 1) + 1) = ctx.codeBytes[4 * (bplan.endIdx - 1) + 1]'(by omega) := hB 1 (by omega)
                                have h2 : st2.mem (idxPc ctx (bplan.endIdx - 1) + 2) = ctx.codeBytes[4 * (bplan.endIdx - 1) + 2]'(by omega) := hB 2 (by omega)
                                have h3 : st2.mem (idxPc ctx (bplan.endIdx - 1) + 3) = ctx.codeBytes[4 * (bplan.endIdx - 1) + 3]'(by omega) := hB 3 (by omega)
                                unfold readWordLE; rw [beq_iff_eq.mpr hMod']; simp only [↓reduceIte, h0, h1, h2, h3]
                                congr 1
                                have hTrapWf0 : (Instr.jal regZero 0).wf := ⟨by decide, by decide⟩
                                have hTrapEq0 := instr_eq_of_encode_eq
                                  ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 _ iTrap hTrapAt).1 hTrapWf0 hvbT
                                exact decodeInstr_jal_zero_0_word _ (by
                                  simpa [hTrapEq0] using hdecIns (by omega) (by omega) (by omega) (by omega))
                              have hTrapWf : (Instr.jal regZero 0).wf := ⟨by decide, by decide⟩
                              have hTrapEq := instr_eq_of_encode_eq
                                ((decodeProgram_spec ctx.codeBytes ctx.prog ctx.hDec).2 _ iTrap hTrapAt).1 hTrapWf hvbT
                              subst hTrapEq
                              have hStepPark : stepUnified st2 = .ok { st2 with steps := st2.steps + 1 } := by
                                rw [stepUnified_of_decoded hRel2.hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hTrapAt hPc2]
                                have hSext0 : sext21 0 = 0 := rfl
                                have hModT : st2.pc.toNat % 4 = 0 := by rw [hPc2, hTrapPcNat]; have := ctx.hBaseAlign; omega
                                simp only [stepInstr, hSext0, UInt32.add_zero, hModT,
                                  beq_self_eq_true, ↓reduceIte, writeReg, regZero]
                              refine ⟨sBody, idxPc ctx (bplan.endIdx - 1), st2,
                                by rw [hTrapPcNat]; have := ctx.hBaseAlign; omega,
                                by rw [hTrapPcNat]; omega,
                                by rw [hTrapPcNat, hCodeLen]; omega,
                                hRunBody, hPc2, hRel2.hCode, hOutBody, hWord, hEnc.2, hStepPark⟩
                | jump target _ =>
                    rw [hTerm] at hvbT hTermSpec; dsimp only at hvbT hTermSpec
                    rcases hTermSpec with ⟨tb, nextArgs, nextEnv, fuelNext, hFuelNextEq, hTbBlk, hNextLen,
                      hEdgeLen, hNextMask, hEdgeVals, hNextBp, hNextEv, hNextPeak⟩
                    cases htbPlan : fc.fplan.blocks[target]? with
                    | none => simp [htbPlan] at hvbT
                    | some tbPlan =>
                        simp only [htbPlan] at hvbT
                        cases hce : checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tbPlan.startIdx with
                        | mk bodyEnd jumpOk =>
                            simp only [hce] at hvbT
                            cases jumpOk with
                            | false => simp at hvbT
                            | true =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvbT
                                cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bodyEnd true false stSym1 with
                                | none => simp [hsr] at hvbT
                                | some pExec =>
                                    rcases pExec with ⟨n4, stSym2⟩
                                    simp only [hsr, Bool.and_eq_true, beq_iff_eq] at hvbT
                                    rcases hvbT with ⟨hEffEq, hMatchLocs⟩
                                    rcases checkEdgeJump_sim (by omega) (by omega) (block_startIdx_le_prog htbPlan) hce with
                                      ⟨hStartBody, _, hJump⟩
                                    have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                        (bodyEnd - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                                    rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                                      ⟨he34, _, _, _, _⟩
                                    have he14 := sym32ArenaExt_trans he13 he34
                                    rcases symExecRange_sim hCallIH (nFinal := n4) (remEffs := irSym.effects)
                                        (fuelCur := fuelBlock) (fuelEnd := fuelEnd)
                                        hStartBody hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                        (by rw [hEffEq, hEff1Nil]; rfl)
                                        (by rw [hEff1Nil]; exact execMachEffects_ext he14 hExec1) with
                                      ⟨sBody, st2, hRunBody, hPc2, hRel2, hOutBody⟩
                                    have hLocs2 := checkLocsMatchPairs_sim hRel2 tbPlan.paramLocs irSym.edge1Pairs nextArgs
                                      hMatchLocs hEdgeLen (fun j v lo hi hv hj => by
                                        rcases hEdgeVals j v lo hi hv hj with ⟨hlo, hhi, helo, hehi⟩
                                        exact ⟨by rw [evalSym32_ext he14 _ _ _ lo hlo, helo],
                                               by rw [evalSym32_ext he14 _ _ _ hi hhi, hehi]⟩)
                                    rcases hJump st2 hRel2.hCode hPc2 with ⟨sJ, st3, hRunJ, hPc3, hRegs3, hMem3⟩
                                    have hRead3 : ∀ r, readReg st3 r = readReg st2 r := fun r => by simp [readReg, hRegs3]
                                    have hLocs3 : LocsHoldValues (frameSp fc) st3 tbPlan.paramLocs nextArgs := by
                                      have hTr : ∀ ls vs, LocsHoldValues (frameSp fc) st2 ls vs → LocsHoldValues (frameSp fc) st3 ls vs := by
                                        intro ls; induction ls with
                                        | nil => intro vs hv; cases vs <;> exact hv
                                        | cons l ls ihL =>
                                            intro vs hv; cases vs with
                                            | nil => exact hv
                                            | cons v vs =>
                                                refine ⟨?_, ihL vs hv.2⟩
                                                cases l <;> simp only [hRead3, hMem3] at hv ⊢ <;> exact hv.1
                                      exact hTr _ _ hLocs2
                                    rcases ih fuelNext (by omega) (by omega) target tb tbPlan nextArgs nextEnv memEnd st3
                                        hTbBlk htbPlan hNextLen hNextMask hNextBp (hMemEndLen.trans hLinLen)
                                        hNextEv hNextPeak (by rw [hMem3]; exact hRel2.hCode) (by rw [hMem3]; exact hRel2.hLin) hPc3
                                        (by rw [hRead3]; exact hRel2.hSp) (by rw [hMem3]; exact hRel2.hSaved)
                                        (fun r hcs hnc => by rw [hRead3]; exact hRel2.hUnsaved r hcs hnc)
                                        (fun hm => by rw [hRead3]; exact hRel2.hS11 hm rfl) hLocs3 with
                                      ⟨sRest, trapPc, stFinal, hTAl, hTLo, hTHi, hRunRest, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
                                    exact ⟨sBody + sJ + sRest, trapPc, stFinal, hTAl, hTLo, hTHi,
                                      runInCode_trans (runInCode_trans hRunBody hRunJ) hRunRest,
                                      hTPc, hTCode, memEqOutside2_trans (by rw [← hMem3]; exact hTOut) hOutBody,
                                      hTWord, hTDec, hTPark⟩
                | brIf _ tt _ et _ =>
                    rw [hTerm] at hvbT hTermSpec; dsimp only at hvbT hTermSpec
                    rcases hTermSpec with ⟨taken, tb, nextArgs, nextEnv, fuelNext, hFuelNextEq, hCondLt, hCondEv,
                      hTbBlk, hNextLen, hEdgeLen, hNextMask, hEdgeVals, hNextBp, hNextEv, hNextPeak⟩
                    cases hBrBd : (decide (bplan.brIdx < bplan.startIdx) ||
                        decide (bplan.brIdx + 1 > bplan.elseStubIdx) ||
                        decide (bplan.elseStubIdx > bplan.endIdx)) with
                    | true => simp [hBrBd] at hvbT
                    | false =>
                        simp only [hBrBd, Bool.false_eq_true, ↓reduceIte] at hvbT
                        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBrBd
                        cases hsr : symExecRange n3 ctx.m ctx.plan fc.fplan ctx.prog bplan.startIdx bplan.brIdx true false stSym1 with
                        | none => simp [hsr] at hvbT
                        | some pExec =>
                            rcases pExec with ⟨n4, stSym2⟩; simp only [hsr] at hvbT
                            have hEffEq : stSym2.effects = irSym.effects := by
                              cases h : (stSym2.effects != irSym.effects) with
                              | true => simp [h] at hvbT
                              | false => exact bne_eq_false_iff_eq.mp h
                            simp only [hEffEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hvbT
                            have hExecAux : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog true false n3 bplan.startIdx
                                (bplan.brIdx - bplan.startIdx) stSym1 = some (n4, stSym2) := hsr
                            rcases symExecRangeAux_wf_ext _ _ n3 n4 stSym1 stSym2 (symMachStateWF_of_rel hRel1) hExecAux with
                              ⟨he34, _, _, _, _⟩
                            have he14 := sym32ArenaExt_trans he13 he34
                            rcases symExecRange_sim hCallIH (nFinal := n4) (remEffs := irSym.effects)
                                (fuelCur := fuelBlock) (fuelEnd := fuelEnd)
                                (by omega) hFuelLe (sym32ArenaExt_refl n4) hPc0 hRel1 hsr
                                (by rw [hEffEq, hEff1Nil]; rfl)
                                (by rw [hEff1Nil]; exact execMachEffects_ext he14 hExec1) with
                              ⟨sBody, st2, hRunBody, hPc2, hRel2, hOutBody⟩
                            cases hBrAt : ctx.prog[bplan.brIdx]? with
                            | none => simp [hBrAt] at hvbT
                            | some brIns =>
                                simp only [hBrAt] at hvbT
                                cases hBrZ : asBranchZero brIns with
                                | none => simp [hBrZ] at hvbT
                                | some pBr =>
                                    rcases pBr with ⟨isBne, condReg, imm13⟩; simp only [hBrZ] at hvbT
                                    cases hRc : readSymReg n4 stSym2 condReg with
                                    | none => simp [hRc] at hvbT
                                    | some pC =>
                                        rcases pC with ⟨n5, cSym⟩; simp only [hRc] at hvbT
                                        rcases readSymReg_spec hRel2 hRc with ⟨he45, hwf5, _, hValCond⟩
                                        have hBrChk : ((cSym != irSym.condSym) ||
                                            (UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4)) = false := by
                                          cases h : ((cSym != irSym.condSym) ||
                                            (UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4)) with
                                          | true => simp [h] at hvbT
                                          | false => rfl
                                        simp only [hBrChk, Bool.false_eq_true, ↓reduceIte] at hvbT
                                        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBrChk
                                        rcases hBrChk with ⟨hcSymEq, hStubPc⟩
                                        have hCondConcrete : (readReg st2 condReg != 0) = taken := by
                                          rw [hValCond, hcSymEq, evalSym32_ext (sym32ArenaExt_trans he14 he45) _ _ _ _ hCondLt, hCondEv]
                                        have hCodeLen := progCtx_codeBytes_len ctx
                                        have hBrLt : bplan.brIdx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hBrAt).1
                                        have hBrPcNat := idxPc_toNat_lt ctx hBrLt
                                        have hRel5 := machStateRel_ext he45 hwf5 hRel2
                                        have hRel5Sec : MachStateRel ctx fc n5 paramVals allEffs
                                            { regs := stSym2.regs, spills := stSym2.spills, effects := [] } st2 memEnd false :=
                                          { hRel5 with }
                                        have hStubTarg : st2.pc + sext13 imm13 = idxPc ctx bplan.elseStubIdx := by
                                          rw [hPc2]; exact idxPc_add_delta ctx hStubPc
                                        have hBrNextPc : st2.pc + 4 = idxPc ctx (bplan.brIdx + 1) := by
                                          rw [hPc2]; exact idxPc_add4 ctx bplan.brIdx
                                        have hBrStep : stepUnified st2 =
                                            .ok { st2 with pc := idxPc ctx (if isBne == taken then bplan.elseStubIdx else bplan.brIdx + 1),
                                                           steps := st2.steps + 1 } := by
                                          rw [stepUnified_of_decoded hRel2.hCode ctx.hDec ctx.hBaseAlign ctx.hBaseBound hBrAt hPc2]
                                          have hAlStub : (idxPc ctx bplan.elseStubIdx).toNat % 4 = 0 := idxPc_aligned ctx (by omega)
                                          have hAlFall : (idxPc ctx (bplan.brIdx + 1)).toNat % 4 = 0 := idxPc_aligned ctx (by omega)
                                          cases brIns with
                                          | beq rs1 rs2 imm =>
                                              simp only [asBranchZero] at hBrZ
                                              dsimp only [stepInstr]
                                              have hBrCond : isBne = false ∧ imm = imm13 ∧
                                                  (readReg st2 rs1 == readReg st2 rs2) = !taken := by
                                                cases h2 : (rs2 == regZero) with
                                                | true =>
                                                    simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                    rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                    refine ⟨rfl, rfl, ?_⟩
                                                    rw [beq_iff_eq.mp h2, show readReg st2 regZero = 0 from rfl]
                                                    cases taken <;> simp [bne] at hCondConcrete ⊢ <;> exact hCondConcrete
                                                | false =>
                                                    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBrZ
                                                    cases h1 : (rs1 == regZero) with
                                                    | false => simp [h1] at hBrZ
                                                    | true =>
                                                        simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                        rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                        refine ⟨rfl, rfl, ?_⟩
                                                        have hbc : (0 == readReg st2 rs2) = (readReg st2 rs2 == 0) := by
                                                          cases h : (0 == readReg st2 rs2) with
                                                          | true => simp [(beq_iff_eq.mp h).symm]
                                                          | false => exact (beq_false_of_ne (Ne.symm (beq_eq_false_iff_ne.mp h))).symm
                                                        rw [beq_iff_eq.mp h1, show readReg st2 regZero = 0 from rfl, hbc]
                                                        cases taken <;> simp [bne] at hCondConcrete ⊢ <;> exact hCondConcrete
                                              rcases hBrCond with ⟨rfl, rfl, hEq⟩
                                              rw [hEq, hStubTarg, hBrNextPc]
                                              cases taken <;> simp [hAlStub, hAlFall]
                                          | bne rs1 rs2 imm =>
                                              simp only [asBranchZero] at hBrZ
                                              dsimp only [stepInstr]
                                              have hBrCond : isBne = true ∧ imm = imm13 ∧
                                                  (readReg st2 rs1 != readReg st2 rs2) = taken := by
                                                cases h2 : (rs2 == regZero) with
                                                | true =>
                                                    simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                    rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                    refine ⟨rfl, rfl, ?_⟩
                                                    rw [beq_iff_eq.mp h2, show readReg st2 regZero = 0 from rfl]; exact hCondConcrete
                                                | false =>
                                                    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hBrZ
                                                    cases h1 : (rs1 == regZero) with
                                                    | false => simp [h1] at hBrZ
                                                    | true =>
                                                        simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hBrZ
                                                        rcases hBrZ with ⟨rfl, rfl, rfl⟩
                                                        refine ⟨rfl, rfl, ?_⟩
                                                        have hbc : (0 == readReg st2 rs2) = (readReg st2 rs2 == 0) := by
                                                          cases h : (0 == readReg st2 rs2) with
                                                          | true => simp [(beq_iff_eq.mp h).symm]
                                                          | false => exact (beq_false_of_ne (Ne.symm (beq_eq_false_iff_ne.mp h))).symm
                                                        rw [beq_iff_eq.mp h1, show readReg st2 regZero = 0 from rfl]
                                                        unfold bne; rw [hbc]; exact hCondConcrete
                                              rcases hBrCond with ⟨rfl, rfl, hNe⟩
                                              rw [hNe, hStubTarg, hBrNextPc]
                                              cases taken <;> simp [hAlStub, hAlFall]
                                          | _ => simp [asBranchZero] at hBrZ
                                        let stBr : MachineState :=
                                          { st2 with pc := idxPc ctx (if isBne == taken then bplan.elseStubIdx else bplan.brIdx + 1),
                                                     steps := st2.steps + 1 }
                                        have hRunBr : RunInCode ctx.basePc ctx.codeBytes.length 1 st2 stBr :=
                                          runInCode_single (by rw [hPc2, hBrPcNat]; omega)
                                            (by rw [hPc2, hBrPcNat, hCodeLen]; omega) hBrStep (fun _ _ _ => rfl)
                                        have hRelBr : MachStateRel ctx fc n5 paramVals allEffs stSym2 stBr memEnd false :=
                                          { hRel5 with }
                                        have hRelBrSec : MachStateRel ctx fc n5 paramVals allEffs
                                            { regs := stSym2.regs, spills := stSym2.spills, effects := [] } stBr memEnd false :=
                                          { hRel5Sec with }
                                        have hLiftPairs : ∀ (pairs : List (Nat × Nat)),
                                            (∀ (j : Nat) (v : UInt64) (lo hi : Nat),
                                              nextArgs[j]? = some v → pairs[j]? = some (lo, hi) →
                                              lo < n1.length ∧ hi < n1.length ∧
                                              evalSym32 n1 ctx.memBase paramVals allEffs lo = lo32 v ∧
                                              evalSym32 n1 ctx.memBase paramVals allEffs hi = hi32 v) →
                                            ∀ (nX : List Sym32), Sym32ArenaExt n1 nX →
                                            ∀ (j : Nat) (v : UInt64) (lo hi : Nat),
                                              nextArgs[j]? = some v → pairs[j]? = some (lo, hi) →
                                              lo < nX.length ∧ hi < nX.length ∧
                                              evalSym32 nX ctx.memBase paramVals allEffs lo = lo32 v ∧
                                              evalSym32 nX ctx.memBase paramVals allEffs hi = hi32 v := by
                                          intro pairs hp nX heX j v lo hi hv hj
                                          rcases hp j v lo hi hv hj with ⟨hlo, hhi, helo, hehi⟩
                                          exact ⟨Nat.lt_of_lt_of_le hlo heX.1, Nat.lt_of_lt_of_le hhi heX.1,
                                            by rw [evalSym32_ext heX _ _ _ lo hlo, helo],
                                            by rw [evalSym32_ext heX _ _ _ hi hhi, hehi]⟩
                                        have he15 := sym32ArenaExt_trans he14 he45
                                        have hFinishEdge : ∀ {slStart slEnd tgt : Nat} {pairs : List (Nat × Nat)}
                                            {nIn nOut : List Sym32} {stSymE : SymMachState},
                                            Sym32ArenaExt n5 nIn → Sym32ArenaWF nIn →
                                            MachStateRel ctx fc nIn paramVals allEffs stSymE stBr memEnd false →
                                            stBr.pc = idxPc ctx slStart →
                                            tgt = (if taken then tt else et) →
                                            pairs = (if taken then irSym.edge1Pairs else irSym.edge2Pairs) →
                                            validateEdgeSlice nIn ctx.m ctx.plan fc.fplan ctx.prog slStart slEnd tgt pairs stSymE = some nOut →
                                            TrappedOutcome ctx fc st0 := by
                                          intro slStart slEnd tgt pairs nIn nOut stSymE he5In _ hRelE hPcE htgt hpairs hValE
                                          subst htgt; subst hpairs
                                          rcases validateEdgeSlice_sim hRelE hPcE hValE (fun _ h => block_startIdx_le_prog h)
                                              hEdgeLen (hLiftPairs _ hEdgeVals nIn (sym32ArenaExt_trans he15 he5In)) with
                                            ⟨tbPlan, sEdge, st3, htbPlan, hRunEdge, hPc3, hCode3, hLin3, hSp3, hSaved3, hUns3, hS113, hLocs3, hOutEdge⟩
                                          rcases ih fuelNext (by omega) (by omega) (if taken then tt else et) tb tbPlan
                                              nextArgs nextEnv memEnd st3 hTbBlk htbPlan hNextLen hNextMask
                                              hNextBp (hMemEndLen.trans hLinLen) hNextEv hNextPeak hCode3 hLin3 hPc3 hSp3 hSaved3 hUns3 hS113 hLocs3 with
                                            ⟨sRest, trapPc, stFinal, hTAl, hTLo, hTHi, hRunRest, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
                                          exact ⟨sBody + 1 + sEdge + sRest, trapPc, stFinal, hTAl, hTLo, hTHi,
                                            runInCode_trans (runInCode_trans (runInCode_trans hRunBody hRunBr) hRunEdge) hRunRest,
                                            hTPc, hTCode, memEqOutside2_trans hTOut (memEqOutside2_trans hOutEdge hOutBody),
                                            hTWord, hTDec, hTPark⟩
                                        cases hBne : isBne with
                                        | false =>
                                            simp only [hBne, Bool.not_false, ↓reduceIte] at hvbT
                                            cases he1 : validateEdgeSlice n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tt irSym.edge1Pairs stSym2 with
                                            | none => simp [he1] at hvbT
                                            | some n6 =>
                                                simp only [he1] at hvbT
                                                cases he2 : validateEdgeSlice n6 ctx.m ctx.plan fc.fplan ctx.prog bplan.elseStubIdx bplan.endIdx et irSym.edge2Pairs { regs := stSym2.regs, spills := stSym2.spills, effects := [] } with
                                                | none => simp [he2] at hvbT
                                                | some n7 =>
                                                    cases taken with
                                                    | true =>
                                                        exact hFinishEdge (sym32ArenaExt_refl n5) hwf5 hRelBr (by dsimp only [stBr]; simp [hBne]) rfl rfl he1
                                                    | false =>
                                                        have h56 : Sym32ArenaExt n5 n6 ∧ Sym32ArenaWF n6 := by
                                                          unfold validateEdgeSlice at he1
                                                          cases htb' : fc.fplan.blocks[tt]? with
                                                          | none => simp [htb'] at he1
                                                          | some tb' =>
                                                              simp only [htb'] at he1
                                                              cases hbd' : (decide (bplan.brIdx + 1 > bplan.elseStubIdx) || decide (bplan.elseStubIdx > ctx.prog.length)) with
                                                              | true => simp [hbd'] at he1
                                                              | false =>
                                                                  simp only [hbd', Bool.false_eq_true, ↓reduceIte] at he1
                                                                  cases hce' : checkEdgeJump ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tb'.startIdx with
                                                                  | mk me' jok' =>
                                                                      simp only [hce'] at he1
                                                                      cases jok' with
                                                                      | false => simp at he1
                                                                      | true =>
                                                                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he1
                                                                          cases hsr' : symExecRange n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) me' false false stSym2 with
                                                                          | none => simp [hsr'] at he1
                                                                          | some p' =>
                                                                              rcases p' with ⟨n6', st6'⟩; simp only [hsr'] at he1
                                                                              cases hcm' : checkLocsMatchPairs st6' tb'.paramLocs irSym.edge1Pairs with
                                                                              | false => simp [hcm'] at he1
                                                                              | true =>
                                                                                  simp only [hcm', ↓reduceIte, Option.some.injEq] at he1; subst he1
                                                                                  have hA : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog false false n5 (bplan.brIdx + 1) (me' - (bplan.brIdx + 1)) stSym2 = some (n6', st6') := hsr'
                                                                                  rcases symExecRangeAux_wf_ext _ _ n5 n6' stSym2 st6' (symMachStateWF_of_rel hRel5) hA with ⟨he56', hwf6', _, _, _⟩
                                                                                  exact ⟨he56', hwf6'.1⟩
                                                        exact hFinishEdge h56.1 h56.2 (machStateRel_ext h56.1 h56.2 hRelBrSec) (by dsimp only [stBr]; simp [hBne]) rfl rfl he2
                                        | true =>
                                            simp only [hBne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvbT
                                            cases he1 : validateEdgeSlice n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx et irSym.edge2Pairs stSym2 with
                                            | none => simp [he1] at hvbT
                                            | some n6 =>
                                                simp only [he1] at hvbT
                                                cases he2 : validateEdgeSlice n6 ctx.m ctx.plan fc.fplan ctx.prog bplan.elseStubIdx bplan.endIdx tt irSym.edge1Pairs { regs := stSym2.regs, spills := stSym2.spills, effects := [] } with
                                                | none => simp [he2] at hvbT
                                                | some n7 =>
                                                    cases taken with
                                                    | false =>
                                                        exact hFinishEdge (sym32ArenaExt_refl n5) hwf5 hRelBr (by dsimp only [stBr]; simp [hBne]) rfl rfl he1
                                                    | true =>
                                                        have h56 : Sym32ArenaExt n5 n6 ∧ Sym32ArenaWF n6 := by
                                                          unfold validateEdgeSlice at he1
                                                          cases htb' : fc.fplan.blocks[et]? with
                                                          | none => simp [htb'] at he1
                                                          | some tb' =>
                                                              simp only [htb'] at he1
                                                              cases hbd' : (decide (bplan.brIdx + 1 > bplan.elseStubIdx) || decide (bplan.elseStubIdx > ctx.prog.length)) with
                                                              | true => simp [hbd'] at he1
                                                              | false =>
                                                                  simp only [hbd', Bool.false_eq_true, ↓reduceIte] at he1
                                                                  cases hce' : checkEdgeJump ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tb'.startIdx with
                                                                  | mk me' jok' =>
                                                                      simp only [hce'] at he1
                                                                      cases jok' with
                                                                      | false => simp at he1
                                                                      | true =>
                                                                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he1
                                                                          cases hsr' : symExecRange n5 ctx.m ctx.plan fc.fplan ctx.prog (bplan.brIdx + 1) me' false false stSym2 with
                                                                          | none => simp [hsr'] at he1
                                                                          | some p' =>
                                                                              rcases p' with ⟨n6', st6'⟩; simp only [hsr'] at he1
                                                                              cases hcm' : checkLocsMatchPairs st6' tb'.paramLocs irSym.edge2Pairs with
                                                                              | false => simp [hcm'] at he1
                                                                              | true =>
                                                                                  simp only [hcm', ↓reduceIte, Option.some.injEq] at he1; subst he1
                                                                                  have hA : symExecRangeAux ctx.m ctx.plan fc.fplan ctx.prog false false n5 (bplan.brIdx + 1) (me' - (bplan.brIdx + 1)) stSym2 = some (n6', st6') := hsr'
                                                                                  rcases symExecRangeAux_wf_ext _ _ n5 n6' stSym2 st6' (symMachStateWF_of_rel hRel5) hA with ⟨he56', hwf6', _, _, _⟩
                                                                                  exact ⟨he56', hwf6'.1⟩
                                                        exact hFinishEdge h56.1 h56.2 (machStateRel_ext h56.1 h56.2 hRelBrSec) (by dsimp only [stBr]; simp [hBne]) rfl rfl he2

/-- Full function-level trapped simulation by induction on `maxFuel`. -/
private theorem execFunc_sim_trap (ctx : ProgCtx) : ∀ (maxFuel : Nat), FuncTrappedAt ctx maxFuel
  | 0 => by
      intro fuel hle _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEv
      have hz : fuel = 0 := by omega
      subst hz; simp [evalFuncV2] at hEv
  | k + 1 => by
      have ihTrap := execFunc_sim_trap ctx k
      have ihOk := execFunc_sim ctx k
      intro fuel hFuelLe fi f fplan b0 args linMem0 st0 stackBudget
        hf hfp hb0 hArgsLen hArgsMask hLinLen hEv hCode hLin hPc hSpAl hRaAl hBudLe hBudPeak
        hCodeStack hMemStack hA0 hFlat
      by_cases hle : fuel ≤ k
      · exact ihTrap fuel hle fi f fplan b0 args linMem0 st0 stackBudget
          hf hfp hb0 hArgsLen hArgsMask hLinLen hEv hCode hLin hPc hSpAl hRaAl hBudLe hBudPeak
          hCodeStack hMemStack hA0 hFlat
      · have hfeq : fuel = k + 1 := by omega
        subst hfeq
        unfold evalFuncV2 at hEv
        simp only [hf, hb0] at hEv
        cases hbp : bindParams f.valueTypes.length f.valueTypes b0.params args with
        | error e =>
            simp only [hbp] at hEv
            exfalso
            unfold bindParams at hbp
            by_cases hl : (b0.params.length != args.length) = true
            · simp [hl] at hbp; subst hbp; cases hEv
            · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hbp
              have hne : ∀ (ps : List Nat) (vs : List UInt64) (acc : List UInt64),
                  bindParams.go f.valueTypes ps vs acc = Except.error e → e ≠ .trapped := by
                intro ps; induction ps with
                | nil => intro vs acc h; cases vs <;> simp [bindParams.go] at h; subst h; decide
                | cons p ps ihp =>
                    intro vs acc h; cases vs with
                    | nil => simp [bindParams.go] at h; subst h; decide
                    | cons v vs =>
                        simp only [bindParams.go] at h
                        cases hvt : f.valueTypes[p]? with
                        | none => simp [hvt] at h; subst h; decide
                        | some ty =>
                            simp only [hvt] at h
                            by_cases hp : p < acc.length
                            · simp only [hp, ↓reduceIte] at h; exact ihp vs _ h
                            · simp only [hp, ↓reduceIte] at h; cases h; decide
              exact hne b0.params args _ hbp (Except.error.inj hEv)
        | ok env0 =>
            simp only [hbp] at hEv
            rcases progCtx_func_valid ctx hf hfp with ⟨hPro, hBlocks⟩
            unfold evalFuncV2Peak planFrameWeight at hBudPeak
            simp only [hf, hb0, hbp, hfp] at hBudPeak
            have hBudMin : fplan.frameBytes ≤ stackBudget := by omega
            have hBlockPeak : evalV2CorePeak (planFrameWeight ctx.plan) ctx.m k linMem0 (.block fi 0 env0) ≤
                stackBudget - fplan.frameBytes := by
              unfold planFrameWeight; omega
            let fc : FrameCtx ctx :=
              { fi := fi, f := f, fplan := fplan,
                initSp := readReg st0 regSp, initRa := readReg st0 regRa,
                initRegs := fun r => readReg st0 r, stackBudget := stackBudget,
                hFunc := hf, hFplan := hfp, hPro := hPro, hBlocks := hBlocks,
                hSpAlign := hSpAl, hRaAlign := hRaAl, hBudgetLe := hBudLe,
                hBudgetMin := hBudMin, hCodeStack := hCodeStack, hMemStack := hMemStack }
            rcases prologue_sim fc hb0 hArgsLen hArgsMask hLinLen hCode hLin hPc rfl rfl (fun _ _ => rfl) hA0 hFlat with
              ⟨bp0, sPro, st1, hbp0, hRunPro, hPc1, hCode1, hLin1, hSp1, hSaved1, hUns1, hS111, hLocs1, hOutPro⟩
            rcases execBlock_sim_trap fc ihOk ihTrap k (Nat.le_refl k) 0 b0 bp0 args env0 linMem0 st1
                hb0 hbp0 hArgsLen hArgsMask hbp hLinLen hEv hBlockPeak hCode1 hLin1 hPc1 hSp1 hSaved1 hUns1 hS111 hLocs1 with
              ⟨sBlk, trapPc, stFinal, hTAl, hTLo, hTHi, hRunBlk, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
            exact ⟨sPro + sBlk, trapPc, stFinal, hTAl, hTLo, hTHi,
              runInCode_trans hRunPro hRunBlk, hTPc, hTCode,
              memEqOutside2_trans hTOut hOutPro, hTWord, hTDec, hTPark⟩

/--
  **Gate 2 Trapped Soundness Theorem (`validateRv32iV2_sound_trapped`)**

  Whenever `validateRv32iV2 m plan codeBytes = true` and `evalModuleV2 m fi args initMem fuel = .error .trapped`
  on canonically masked arguments `args` with a disjoint stack budget covering `evalFuncV2Peak`,
  executing the exact raw `.text` machine-code bytes `codeBytes` directly under unified von Neumann
  RV32I operational semantics (`runUntilPcUnified`) from entry `fplan.entryIdx`:
  * reaches a 4-byte-aligned `trapPc` strictly inside `[basePc, basePc + codeBytes.length)`,
  * preserves `.text` (`CodeLoaded`) and all memory outside `[initSp - stackBudget, initSp)` and `[memBase, memBase + m.memSize)`,
  * holds the exact RV32I `jal x0, 0` word `0x0000006F` (`decodeInstr 0x0000006F = some (.jal regZero 0)`) at `trapPc`,
  * parks cleanly forever (`stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }`) without returning to `ra`.
-/
theorem validateRv32iV2_sound_trapped
    {m : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8}
    {fi : Nat} {f : FunctionV2} {fplan : Rv32iFuncPlan} {b0 : BlockV2}
    {args : List UInt64} {initMem : List UInt8} {fuel : Nat}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hVal : validateRv32iV2 m plan codeBytes = true)
    (hf : m.functions[fi]? = some f)
    (hfp : plan.funcs[fi]? = some fplan)
    (hb0 : f.blocks[0]? = some b0)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 m fi args initMem fuel = .error .trapped)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + codeBytes.length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + m.memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
      memBase.toNat (memBase.toNat + m.memSize))
    (hCode : CodeLoaded st0.mem basePc codeBytes)
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeight plan) m fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + m.memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : m.memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args f b0.params args
             let startReg := if m.memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc codeBytes ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x0000006F ∧
      decodeInstr 0x0000006F = some (.jal regZero 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  unfold validateRv32iV2 at hVal
  cases hvm : validateModuleV2 m with
  | false => simp [hvm] at hVal
  | true =>
      simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
      cases hfl : (plan.funcs.length != m.functions.length) with
      | true => simp [hfl] at hVal
      | false =>
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hVal
          by_cases hcl : codeBytes.length > 65536
          · simp [hcl] at hVal
          · simp only [hcl, ↓reduceIte] at hVal
            unfold decodeCodeBytes at hVal
            cases hempty : codeBytes.isEmpty with
            | true => simp [hempty] at hVal
            | false =>
                simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hVal
                cases hdec : decodeProgram codeBytes with
                | none => simp [hdec] at hVal
                | some prog =>
                    simp only [hdec] at hVal
                    let ctx : ProgCtx :=
                      { m := m, plan := plan, codeBytes := codeBytes, prog := prog,
                        basePc := basePc, memBase := memBase,
                        hValMod := hvm, hFuncLen := bne_eq_false_iff_eq.mp hfl,
                        hCodeLen := by omega, hDec := hdec, hPlanFuncs := hVal,
                        hBaseAlign := hBaseAlign, hBaseBound := hBaseBound,
                        hMemAlign := hMemAlign, hMemBound := hMemBound, hCodeMem := hCodeMem }
                    unfold evalModuleV2 at hEval
                    simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf] at hEval
                    cases hAr : (args.length != f.paramCount) with
                    | true => simp [hAr] at hEval
                    | false =>
                        simp only [hAr, Bool.false_eq_true, ↓reduceIte] at hEval
                        cases hMs : (initMem.length != m.memSize) with
                        | true => simp [hMs] at hEval
                        | false =>
                            simp only [hMs, Bool.false_eq_true, ↓reduceIte] at hEval
                            cases hevf : evalFuncV2 m fi args initMem fuel with
                            | ok _ => simp [hevf] at hEval
                            | error e =>
                                simp only [hevf, Except.error.injEq] at hEval
                                subst hEval
                                have hB0Len : b0.params.length = f.paramCount := by
                                  unfold validateModuleV2 at hvm; simp only [Bool.and_eq_true] at hvm
                                  have hvf := List.all_eq_true.mp hvm.2 f (List.mem_of_getElem? hf)
                                  unfold validateFunctionV2 at hvf
                                  cases h1 : (!isValidAsciiName f.name || f.blocks.isEmpty) with
                                  | true => simp [h1] at hvf
                                  | false =>
                                      simp only [h1, Bool.false_eq_true, ↓reduceIte, hb0] at hvf
                                      cases hpc : (b0.params.length != f.paramCount) with
                                      | true => simp [hpc] at hvf
                                      | false => exact bne_eq_false_iff_eq.mp hpc
                                have hArgsLen : args.length = b0.params.length :=
                                  (bne_eq_false_iff_eq.mp hAr).trans hB0Len.symm
                                rcases execFunc_sim_trap ctx fuel fuel (Nat.le_refl fuel) fi f fplan b0 args initMem st0
                                    stackBudget hf hfp hb0 hArgsLen hArgsMask (bne_eq_false_iff_eq.mp hMs) hevf
                                    hCode hLin hPc0 hSpAlign hRaAlign hBudgetLe hBudgetPeak hCodeStack hMemStack hA0 hFlat with
                                  ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hRun, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
                                have hStay : ∀ st, st.pc = trapPc →
                                    (∀ (a : UInt32), basePc.toNat ≤ a.toNat → a.toNat < basePc.toNat + codeBytes.length → st.mem a = stFinal.mem a) →
                                    stepUnified st = .ok { st with steps := st.steps + 1 } := by
                                  intro st hStPc hStMem
                                  have hRw : readWordLE st.mem trapPc = some 0x0000006F := by
                                    have hBytes : ∀ d < 4, st.mem (trapPc + UInt32.ofNat d) = stFinal.mem (trapPc + UInt32.ofNat d) := by
                                      intro d hd
                                      have hTLo' : basePc.toNat ≤ trapPc.toNat := hTLo
                                      have hTHi' : trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length := hTHi
                                      have hAd : (trapPc + UInt32.ofNat d).toNat = trapPc.toNat + d :=
                                        u32_add_ofNat_toNat (base := trapPc) (k := d) (by omega)
                                      exact hStMem _ (by omega) (by omega)
                                    rw [← hTWord]
                                    unfold readWordLE
                                    split
                                    · have hb0' := hBytes 0 (by omega)
                                      rw [show trapPc + UInt32.ofNat 0 = trapPc from UInt32.add_zero trapPc] at hb0'
                                      have hb1' : st.mem (trapPc + 1) = stFinal.mem (trapPc + 1) := hBytes 1 (by omega)
                                      have hb2' : st.mem (trapPc + 2) = stFinal.mem (trapPc + 2) := hBytes 2 (by omega)
                                      have hb3' : st.mem (trapPc + 3) = stFinal.mem (trapPc + 3) := hBytes 3 (by omega)
                                      rw [hb0', hb1', hb2', hb3']
                                    · rfl
                                  unfold stepUnified
                                  rw [hStPc]
                                  simp only [hRw, hTDec]
                                  have hSext0 : sext21 0 = 0 := rfl
                                  simp only [stepInstr, hSext0, UInt32.add_zero, hStPc, hTAl, beq_self_eq_true, ↓reduceIte, writeReg, regZero]
                                rcases runInCode_to_runUntilPcUnified_selfLoop hRun hTPc hStay with
                                  ⟨stStop, hSP, hSM, hSR, hSU⟩
                                exact ⟨steps, trapPc, stStop, hTAl, hTLo, hTHi, hSU, hSP,
                                  by rw [hSM]; exact hTCode,
                                  by rw [hSM]; exact hTOut,
                                  by rw [hSM]; exact hTWord,
                                  hTDec,
                                  by rw [show stStop = { stFinal with steps := stStop.steps } by
                                       cases stStop; cases stFinal; simp_all]
                                     have h := hStay { stFinal with steps := stStop.steps } hTPc (fun _ _ _ => rfl)
                                     exact h⟩

end Magnetite.Proofs.Rv32iV2Validator
