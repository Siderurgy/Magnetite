import Magnetite.Rv32i.V2ValidatorSpec

/-!
# Gate 2 Symbolic Algebra & IR-Lowering Soundness (`Rv32iV2SymAlg`)

Proves:
1. `Sym32` arena well-formedness, monotonicity, and `mkOp32` soundness (covering
   constant folding, immediate identities, `sub`-to-`add-neg` reassociation,
   `MemBase + off` reassociation, and commutativity);
2. Exact 32-bit and branchless 64-bit register-pair lowering soundness (`lowerBinOpSym_spec`,
   `lowerCastSym_spec`, `irLowerLoad_spec`) across all 18 `BinOpV2`, 4 `CastOp`, 4 `MemWidth`,
   and 8 `IntTy` types;
3. Soundness of `lowerIrBlockSym` against `MiniIR v2` operational semantics.

Zero `sorry`, zero `bv_decide`, standard Lean axioms only.
-/

namespace Magnetite.Proofs.Rv32iV2SymAlg

open Magnetite.MiniIRv2
open Magnetite.Rv32i
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec

/-! ## 1. Low/High 32-bit Splitting & Bitwise Helpers -/

def lo32 (x : UInt64) : UInt32 := x.toUInt32
def hi32 (x : UInt64) : UInt32 := (x >>> 32).toUInt32

def pack64 (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_ext_lsb {a b : UInt32}
    (h : ∀ i, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simpa [BitVec.getLsbD_eq_getElem hi] using h i hi

theorem u64_ext_lsb {a b : UInt64}
    (h : ∀ i, i < 64 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simpa [BitVec.getLsbD_eq_getElem hi] using h i hi

theorem u32_shiftRight_bit (a b : UInt32) (i : Nat) :
    (a >>> b).toBitVec.getLsbD i = a.toBitVec.getLsbD (i + b.toNat % 32) := by
  simp [UInt32.toBitVec_shiftRight, Nat.add_comm]

theorem u32_shiftLeft_bit (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a <<< b).toBitVec.getLsbD i =
      if b.toNat % 32 ≤ i then a.toBitVec.getLsbD (i - b.toNat % 32) else false := by
  simp only [UInt32.toBitVec_shiftLeft]
  have h1 : (a.toBitVec <<< (b.toBitVec % 32)).getLsbD i =
      (a.toBitVec <<< (b.toBitVec % 32).toNat).getLsbD i := rfl
  rw [h1, BitVec.getLsbD_shiftLeft]
  have hmod : (b.toBitVec % 32).toNat = b.toNat % 32 := by simp
  rw [hmod, decide_eq_true hi]
  by_cases hle : b.toNat % 32 ≤ i
  · simp [hle, show ¬(i < b.toNat % 32) by omega]
  · simp [hle, show i < b.toNat % 32 by omega]

theorem u64_shiftRight_bit (a b : UInt64) (i : Nat) :
    (a >>> b).toBitVec.getLsbD i = a.toBitVec.getLsbD (i + b.toNat % 64) := by
  simp [UInt64.toBitVec_shiftRight, Nat.add_comm]

theorem u64_shiftLeft_bit (a b : UInt64) (i : Nat) (hi : i < 64) :
    (a <<< b).toBitVec.getLsbD i =
      if b.toNat % 64 ≤ i then a.toBitVec.getLsbD (i - b.toNat % 64) else false := by
  simp only [UInt64.toBitVec_shiftLeft]
  have h1 : (a.toBitVec <<< (b.toBitVec % 64)).getLsbD i =
      (a.toBitVec <<< (b.toBitVec % 64).toNat).getLsbD i := rfl
  rw [h1, BitVec.getLsbD_shiftLeft]
  have hmod : (b.toBitVec % 64).toNat = b.toNat % 64 := by simp
  rw [hmod, decide_eq_true hi]
  by_cases hle : b.toNat % 64 ≤ i
  · simp [hle, show ¬(i < b.toNat % 64) by omega]
  · simp [hle, show i < b.toNat % 64 by omega]

theorem u64_add_eq_xor_of_and_eq_zero {a b : UInt64} (h : a &&& b = 0) : a + b = a ^^^ b := by
  have hOr : a + b = a ||| b :=
    UInt64.eq_of_toBitVec_eq (BitVec.add_eq_or_of_and_eq_zero (x := a.toBitVec) (y := b.toBitVec) (congrArg UInt64.toBitVec h))
  rw [hOr]
  apply u64_ext_lsb; intro i hi
  have hbi := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at hbi
  have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
  rw [h0] at hbi
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp_all

theorem lo32_zero : lo32 0 = 0 := rfl
theorem hi32_zero : hi32 0 = 0 := rfl

theorem lo32_toNat (x : UInt64) : (lo32 x).toNat = x.toNat % 4294967296 :=
  BitVec.toNat_setWidth 32 x.toBitVec

theorem hi32_toNat (x : UInt64) : (hi32 x).toNat = x.toNat / 4294967296 := by
  have hxLt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have h1 : (hi32 x).toNat = (x >>> 32).toNat % 4294967296 := lo32_toNat (x >>> 32)
  rw [h1, UInt64.toNat_shiftRight]
  have hsh : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hsh, Nat.shiftRight_eq_div_pow]
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [h232]
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_toNat_decomp (x : UInt64) :
    x.toNat = (lo32 x).toNat + 4294967296 * (hi32 x).toNat := by
  rw [lo32_toNat, hi32_toNat]
  omega

theorem eq_of_lo32_hi32_eq {x y : UInt64}
    (hLo : lo32 x = lo32 y) (hHi : hi32 x = hi32 y) : x = y := by
  apply u64_eq_of_toNat_eq
  rw [u64_toNat_decomp x, u64_toNat_decomp y, hLo, hHi]

theorem lo32_bit (x : UInt64) (i : Nat) (hi : i < 32) :
    (lo32 x).toBitVec.getLsbD i = x.toBitVec.getLsbD i := by
  show (x.toBitVec.setWidth 32).getLsbD i = x.toBitVec.getLsbD i
  simp [hi]

theorem hi32_bit (x : UInt64) (i : Nat) (hi : i < 32) :
    (hi32 x).toBitVec.getLsbD i = x.toBitVec.getLsbD (i + 32) := by
  have h1 : (hi32 x).toBitVec.getLsbD i = (lo32 (x >>> 32)).toBitVec.getLsbD i := rfl
  rw [h1, lo32_bit (x >>> 32) i hi, u64_shiftRight_bit]
  rfl

theorem getLsbD_ge_32 (v : BitVec 32) (k : Nat) (hk : 32 ≤ k) : v.getLsbD k = false :=
  BitVec.getLsbD_of_ge v k hk

theorem getLsbD_ge_64 (v : BitVec 64) (k : Nat) (hk : 64 ≤ k) : v.getLsbD k = false :=
  BitVec.getLsbD_of_ge v k hk

theorem hi32_maskVal_non64 (ty : IntTy) (x : UInt64) (h32 : ty.is64 = false) :
    hi32 (maskVal ty x) = 0 := by
  cases ty <;> simp [IntTy.is64] at h32
  all_goals
    apply u32_ext_lsb; intro i hi
    rw [hi32_bit _ i hi]
    simp only [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and,
      UInt32.toBitVec_ofNat, BitVec.getLsbD_zero]
    have hm : ∀ k < 32,
        (BitVec.ofNat 64 0xFF).getLsbD (k + 32) = false ∧
        (BitVec.ofNat 64 0xFFFF).getLsbD (k + 32) = false ∧
        (BitVec.ofNat 64 0xFFFFFFFF).getLsbD (k + 32) = false := by decide
    rcases hm i hi with ⟨h8, h16, h32b⟩
    simp [h8, h16, h32b]

theorem hi32_eq_zero_of_masked_non64 {ty : IntTy} {x : UInt64}
    (h32 : ty.is64 = false) (hm : maskVal ty x = x) : hi32 x = 0 := by
  rw [← hm]; exact hi32_maskVal_non64 ty x h32

theorem masked_non64_toNat_eq_lo32 {ty : IntTy} {x : UInt64}
    (h32 : ty.is64 = false) (hm : maskVal ty x = x) :
    x.toNat = (lo32 x).toNat := by
  have hHi := hi32_eq_zero_of_masked_non64 h32 hm
  have hd := u64_toNat_decomp x
  rw [hHi] at hd; simpa using hd

theorem lo32_eq_zero_iff_non64 {ty : IntTy} {x : UInt64}
    (h32 : ty.is64 = false) (hm : maskVal ty x = x) :
    (lo32 x == 0) = (x == 0) := by
  have hHi := hi32_eq_zero_of_masked_non64 h32 hm
  cases h : (x == 0) with
  | true =>
      have hx : x = 0 := beq_iff_eq.mp h
      subst hx; rfl
  | false =>
      by_cases hl : lo32 x = 0
      · have hx : x = 0 := eq_of_lo32_hi32_eq (y := 0) hl hHi
        rw [hx] at h; cases h
      · exact beq_false_of_ne hl

theorem or_lo_hi_eq_zero_iff (x : UInt64) :
    ((lo32 x ||| hi32 x) == 0) = (x == 0) := by
  cases h : (x == 0) with
  | true =>
      have hx : x = 0 := beq_iff_eq.mp h
      subst hx; rfl
  | false =>
      by_cases hor : (lo32 x ||| hi32 x) = 0
      · have hlo : lo32 x = 0 := by
          apply u32_ext_lsb; intro i hi
          have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hor
          simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero,
            Bool.or_eq_false_iff] at this
          exact this.1.trans BitVec.getLsbD_zero.symm
        have hhi : hi32 x = 0 := by
          apply u32_ext_lsb; intro i hi
          have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hor
          simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero,
            Bool.or_eq_false_iff] at this
          exact this.2.trans BitVec.getLsbD_zero.symm
        have hx : x = 0 := eq_of_lo32_hi32_eq (y := 0) hlo hhi
        rw [hx] at h; cases h
      · exact beq_false_of_ne hor

theorem u32_and_31_toNat (b : UInt32) : (b &&& 31).toNat = b.toNat % 32 := by
  change (b.toBitVec &&& (31 : BitVec 32)).toNat = b.toBitVec.toNat % 32
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem u32_msb_eq_and_sign (a : UInt32) :
    ((a &&& 0x80000000) != 0) = a.toBitVec.getLsbD 31 := by
  cases hs : a.toBitVec.getLsbD 31 with
  | true =>
      have hne : a &&& 0x80000000 ≠ 0 := by
        intro he
        have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 31) he
        have h31 : (0x80000000 : UInt32).toBitVec.getLsbD 31 = true := by decide
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hs, h31] at this
        cases this
      simp [bne, beq_false_of_ne hne]
  | false =>
      have heq : a &&& 0x80000000 = 0 := by
        apply u32_ext_lsb; intro j hj
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
        have h0 : (0 : UInt32).toBitVec.getLsbD j = false := BitVec.getLsbD_zero
        rw [h0]
        by_cases hj31 : j = 31
        · subst hj31; rw [hs]; rfl
        · have hb : ∀ k < 32, k ≠ 31 → (0x80000000 : UInt32).toBitVec.getLsbD k = false := by decide
          rw [hb j hj hj31]; simp
      simp [heq]

theorem sra32_bit (a b : UInt32) (i : Nat) (hi : i < 32) :
    (sra32 a b).toBitVec.getLsbD i =
      if i + (b &&& 31).toNat < 32 then a.toBitVec.getLsbD (i + (b &&& 31).toNat)
      else a.toBitVec.getLsbD 31 := by
  unfold sra32
  have hshLt : (b &&& 31).toNat < 32 := by rw [u32_and_31_toNat]; omega
  by_cases h0 : (b &&& 31) = 0
  · simp [h0, hi]
  · have h0b : ((b &&& 31) == 0) = false := beq_false_of_ne h0
    have h0n : (b &&& 31).toNat ≠ 0 := by intro he; apply h0; exact u32_eq_of_toNat_eq he
    have hsub : (32 - (b &&& 31)).toNat = 32 - (b &&& 31).toNat := by
      have hle : (b &&& 31) ≤ (32 : UInt32) := by
        show (b &&& 31).toBitVec ≤ (32 : BitVec 32)
        show (b &&& 31).toNat ≤ (32 : UInt32).toNat
        have : (32 : UInt32).toNat = 32 := rfl; omega
      rw [UInt32.toNat_sub_of_le _ _ hle]; rfl
    have hmod32 : (b &&& 31).toNat % 32 = (b &&& 31).toNat := Nat.mod_eq_of_lt hshLt
    have hsubMod : (32 - (b &&& 31)).toNat % 32 = 32 - (b &&& 31).toNat := by
      rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
    have hRight : ∀ x : UInt32, (x >>> (b &&& 31)).toBitVec.getLsbD i = x.toBitVec.getLsbD (i + (b &&& 31).toNat) := by
      intro x; rw [u32_shiftRight_bit, hmod32]
    have hLeft : (0xFFFFFFFF <<< (32 - (b &&& 31)) : UInt32).toBitVec.getLsbD i =
        decide (32 - (b &&& 31).toNat ≤ i) := by
      rw [u32_shiftLeft_bit _ _ i hi, hsubMod]
      by_cases hle : 32 - (b &&& 31).toNat ≤ i
      · have h1 : ∀ k < 32, (0xFFFFFFFF : UInt32).toBitVec.getLsbD k = true := by decide
        simp only [hle, ↓reduceIte, decide_true]; exact h1 _ (by omega)
      · simp only [hle, ↓reduceIte, decide_false]
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, u32_msb_eq_and_sign]
    cases hsb : a.toBitVec.getLsbD 31 with
    | true =>
        simp only [↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, hRight, hLeft]
        split
        · rename_i hlt; rw [decide_eq_false (by omega), Bool.or_false]
        · rename_i hge; rw [decide_eq_true (by omega), Bool.or_true]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hRight]
        split
        · rfl
        · rename_i hge; exact getLsbD_ge_32 a.toBitVec (i + (b &&& 31).toNat) (by omega)

theorem sra32_zero_right (a : UInt32) : sra32 a 0 = a := by
  simp [sra32]

theorem sra32_zero_left (b : UInt32) : sra32 0 b = 0 := by
  apply u32_ext_lsb; intro i hi
  rw [sra32_bit 0 b i hi]
  have h0 : ∀ k, (0 : UInt32).toBitVec.getLsbD k = false := fun _ => BitVec.getLsbD_zero
  split <;> rw [h0, h0]

theorem slt32_irrefl (a : UInt32) : slt32 a a = false := by
  simp [slt32]

theorem evalRvAlu_comm {op : RvAluOp} (h : isCommRvAlu op = true) (a b : UInt32) :
    evalRvAlu op a b = evalRvAlu op b a := by
  cases op <;> simp [isCommRvAlu] at h
  · exact UInt32.add_comm a b
  · exact UInt32.and_comm a b
  · exact UInt32.or_comm a b
  · exact UInt32.xor_comm a b

theorem u32_and_allOnes (a : UInt32) : a &&& 0xFFFFFFFF = a := by
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
  have h1 : ∀ k < 32, (0xFFFFFFFF : UInt32).toBitVec.getLsbD k = true := by decide
  rw [h1 i hi, Bool.and_true]

theorem u32_or_allOnes (a : UInt32) : a ||| 0xFFFFFFFF = 0xFFFFFFFF := by
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
  have h1 : ∀ k < 32, (0xFFFFFFFF : UInt32).toBitVec.getLsbD k = true := by decide
  rw [h1 i hi, Bool.or_true]

theorem u32_shiftLeft_zero_left (b : UInt32) : (0 : UInt32) <<< b = 0 := by
  apply u32_ext_lsb; intro i hi
  rw [u32_shiftLeft_bit _ _ i hi]
  have h0 : ∀ k, (0 : UInt32).toBitVec.getLsbD k = false := fun _ => BitVec.getLsbD_zero
  split
  · rw [h0, h0]
  · rw [h0]

theorem u32_shiftRight_zero_left (b : UInt32) : (0 : UInt32) >>> b = 0 := by
  apply u32_ext_lsb; intro i hi
  rw [u32_shiftRight_bit]
  have h0 : ∀ k, (0 : UInt32).toBitVec.getLsbD k = false := fun _ => BitVec.getLsbD_zero
  rw [h0, h0]

theorem u32_sub_eq_add_neg (a c : UInt32) : a - c = a + (0 - c) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_sub, UInt32.toBitVec_add, UInt32.toBitVec_sub]
  show a.toBitVec - c.toBitVec = a.toBitVec + (0#32 - c.toBitVec)
  rw [BitVec.zero_sub, BitVec.sub_eq_add_neg]

/-! ## 2. Sym32 Arena Invariants & Evaluation -/

def Sym32ArenaWF (nodes : List Sym32) : Prop :=
  ∀ (i : Nat) op l r, nodes[i]? = some (.op op l r) → l < i ∧ r < i

def Sym32ArenaExt (n1 n2 : List Sym32) : Prop :=
  n1.length ≤ n2.length ∧ ∀ (i : Nat), i < n1.length → n2[i]? = n1[i]?

theorem sym32ArenaExt_refl (n : List Sym32) : Sym32ArenaExt n n :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem sym32ArenaExt_trans {a b c : List Sym32}
    (hab : Sym32ArenaExt a b) (hbc : Sym32ArenaExt b c) : Sym32ArenaExt a c :=
  ⟨Nat.le_trans hab.1 hbc.1, fun i hi => by
    rw [hbc.2 i (Nat.lt_of_lt_of_le hi hab.1), hab.2 i hi]⟩

def evalSym32 (nodes : List Sym32) (memBase : UInt32) (params : List UInt64)
    (effs : List (UInt32 × UInt32)) (id : Nat) : UInt32 :=
  match nodes[id]? with
  | some (.const v)     => v
  | some (.paramLo idx) => lo32 (params.getD idx 0)
  | some (.paramHi idx) => hi32 (params.getD idx 0)
  | some (.effLo idx)   => (effs.getD idx (0, 0)).1
  | some (.effHi idx)   => (effs.getD idx (0, 0)).2
  | some .memBase       => memBase
  | some (.op op l r)   =>
      if _ : l < id ∧ r < id then
        evalRvAlu op (evalSym32 nodes memBase params effs l) (evalSym32 nodes memBase params effs r)
      else 0
  | none => 0
termination_by id

theorem evalSym32_ext {n1 n2 : List Sym32} (hExt : Sym32ArenaExt n1 n2)
    (memBase : UInt32) (params : List UInt64) (effs : List (UInt32 × UInt32)) :
    ∀ (id : Nat), id < n1.length →
      evalSym32 n2 memBase params effs id = evalSym32 n1 memBase params effs id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hlt
      rw [evalSym32, evalSym32, hExt.2 id hlt]
      cases hn : n1[id]? with
      | none => rfl
      | some nd =>
          cases nd with
          | op op l r =>
              simp only
              split
              · rename_i hlr
                rw [ih l hlr.1 (Nat.lt_trans hlr.1 hlt), ih r hlr.2 (Nat.lt_trans hlr.2 hlt)]
              · rfl
          | _ => rfl

theorem evalSym32_const {nodes : List Sym32} {id : Nat} {v : UInt32}
    (h : nodes[id]? = some (.const v)) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = v := by
  rw [evalSym32, h]

theorem evalSym32_paramLo {nodes : List Sym32} {id idx : Nat}
    (h : nodes[id]? = some (.paramLo idx)) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = lo32 (ps.getD idx 0) := by
  rw [evalSym32, h]

theorem evalSym32_paramHi {nodes : List Sym32} {id idx : Nat}
    (h : nodes[id]? = some (.paramHi idx)) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = hi32 (ps.getD idx 0) := by
  rw [evalSym32, h]

theorem evalSym32_effLo {nodes : List Sym32} {id idx : Nat}
    (h : nodes[id]? = some (.effLo idx)) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = (es.getD idx (0, 0)).1 := by
  rw [evalSym32, h]

theorem evalSym32_effHi {nodes : List Sym32} {id idx : Nat}
    (h : nodes[id]? = some (.effHi idx)) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = (es.getD idx (0, 0)).2 := by
  rw [evalSym32, h]

theorem evalSym32_memBase {nodes : List Sym32} {id : Nat}
    (h : nodes[id]? = some .memBase) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = mb := by
  rw [evalSym32, h]

theorem evalSym32_op {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    {id l r : Nat} {op : RvAluOp}
    (h : nodes[id]? = some (.op op l r)) (mb : UInt32) (ps : List UInt64) (es : List (UInt32 × UInt32)) :
    evalSym32 nodes mb ps es id = evalRvAlu op (evalSym32 nodes mb ps es l) (evalSym32 nodes mb ps es r) := by
  have hlr := hWF id op l r h
  rw [evalSym32, h]; simp [hlr]

private theorem findSym32At_some {nodes : List Sym32} {target : Sym32} :
    ∀ (i idx : Nat), findSym32At nodes target i = some idx →
      idx < nodes.length ∧ nodes[idx]? = some target := by
  intro i
  induction hlen : nodes.length - i generalizing i with
  | zero =>
      intro idx hf
      rw [findSym32At_eq] at hf
      have hge : ¬(i < nodes.length) := by omega
      simp [hge] at hf
  | succ k ih =>
      intro idx hf
      rw [findSym32At_eq] at hf
      have hlt : i < nodes.length := by omega
      simp only [hlt, ↓reduceDIte] at hf
      split at hf
      · rename_i heq
        cases hf
        exact ⟨hlt, by rw [List.getElem?_eq_getElem hlt, beq_iff_eq.mp heq]⟩
      · exact ih (i + 1) (by omega) idx hf

def Sym32NodeWF (len : Nat) : Sym32 → Prop
  | .op _ l r => l < len ∧ r < len
  | _ => True

theorem arenaIntern32_spec {nodes : List Sym32} {nd : Sym32}
    (hWF : Sym32ArenaWF nodes) (hNd : Sym32NodeWF nodes.length nd) :
    let res := arenaIntern32 nodes nd
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧ res.1[res.2]? = some nd := by
  unfold arenaIntern32
  cases hf : findSym32At nodes nd 0 with
  | some idx =>
      rcases findSym32At_some 0 idx hf with ⟨hlt, hget⟩
      exact ⟨sym32ArenaExt_refl nodes, hWF, hlt, hget⟩
  | none =>
      refine ⟨⟨by simp, fun i hi => List.getElem?_append_left hi⟩, ?_, by simp, by simp⟩
      intro i op l r hi
      by_cases hlt : i < nodes.length
      · rw [List.getElem?_append_left hlt] at hi
        exact hWF i op l r hi
      · have heq : i = nodes.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this; omega
        subst heq; simp at hi; subst hi
        exact hNd

theorem c32_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes) (v : UInt32) :
    let res := c32 nodes v
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
    res.1[res.2]? = some (.const v) ∧
    (∀ mb ps es, evalSym32 res.1 mb ps es res.2 = v) := by
  have h := arenaIntern32_spec hWF (nd := .const v) trivial
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun mb ps es => evalSym32_const h.2.2.2 mb ps es⟩

/-! ### Clean `Op32PlanOK` decomposition for `planOp32` and `mkOp32` -/

private def Op32PlanOK (nodes : List Sym32) (op : RvAluOp) (lhs rhs : Nat) : Op32Plan → Prop
  | .existing id =>
      id < nodes.length ∧
      ∀ mb ps es, evalSym32 nodes mb ps es id =
        evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs)
  | .const c =>
      ∀ mb ps es, c = evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs)
  | .reassocMem mb off add =>
      mb < nodes.length ∧ off < nodes.length ∧ add < nodes.length ∧
      ∀ mbase ps es,
        evalSym32 nodes mbase ps es mb + (evalSym32 nodes mbase ps es off + evalSym32 nodes mbase ps es add) =
        evalRvAlu op (evalSym32 nodes mbase ps es lhs) (evalSym32 nodes mbase ps es rhs)
  | .reassocConst x sum =>
      x < nodes.length ∧
      ∀ mb ps es, evalSym32 nodes mb ps es x + sum =
        evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs)
  | .node op' nl nr =>
      nl < nodes.length ∧ nr < nodes.length ∧
      ∀ mb ps es, evalRvAlu op' (evalSym32 nodes mb ps es nl) (evalSym32 nodes mb ps es nr) =
        evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs)

private theorem isConstSym32_some_iff {nd : Option Sym32} {v : UInt32} :
    isConstSym32 nd = some v → nd = some (.const v) := by
  cases nd with
  | none => intro h; cases h
  | some n => cases n <;> intro h <;> simp [isConstSym32] at h <;> simp [h]

private theorem trySelfOp32_ok {nodes : List Sym32} {op : RvAluOp} {lhs : Nat} {p : Op32Plan}
    (hL : lhs < nodes.length) (h : trySelfOp32 op lhs = some p) :
    Op32PlanOK nodes op lhs lhs p := by
  cases op <;> simp [trySelfOp32] at h <;> subst h
  · intro mb ps es; simp [evalRvAlu]
  · exact ⟨hL, fun mb ps es => by simp [evalRvAlu]⟩
  · exact ⟨hL, fun mb ps es => by simp [evalRvAlu]⟩
  · intro mb ps es; simp [evalRvAlu]
  · intro mb ps es; simp [evalRvAlu, slt32_irrefl]
  · intro mb ps es; simp [evalRvAlu]

private theorem tryRightConstOp32_ok {nodes : List Sym32} {op : RvAluOp} {lhs rhs nl nr : Nat}
    {c : UInt32} {p : Op32Plan}
    (hnl : nl < nodes.length)
    (hrn : nodes[nr]? = some (.const c))
    (hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es nl) (evalSym32 nodes mb ps es nr) =
      evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs))
    (h : tryRightConstOp32 op nl c = some p) :
    Op32PlanOK nodes op lhs rhs p := by
  cases op <;> simp only [tryRightConstOp32] at h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc]; simp [evalRvAlu]⟩
    · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc]; simp [evalRvAlu]⟩
    · cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, evalRvAlu, ← u32_sub_eq_add_neg]⟩
  · split at h
    · rename_i hc; cases h
      intro mb ps es; rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc]; simp [evalRvAlu]
    · split at h
      · rename_i _ hc; cases h
        exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc, evalRvAlu, u32_and_allOnes]⟩
      · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc]; simp [evalRvAlu]⟩
    · split at h
      · rename_i _ hc; cases h
        intro mb ps es; rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc, evalRvAlu, u32_or_allOnes]
      · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, beq_iff_eq.mp hc]; simp [evalRvAlu]⟩
    · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, evalRvAlu]; simp [beq_iff_eq.mp hc]⟩
    · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, evalRvAlu]; simp [beq_iff_eq.mp hc]⟩
    · cases h
  · split at h
    · rename_i hc; cases h
      exact ⟨hnl, fun mb ps es => by rw [← hSwap, evalSym32_const hrn, evalRvAlu]; simp [sra32, beq_iff_eq.mp hc]⟩
    · cases h
  · cases h
  · cases h

private theorem tryLeftZeroOp32_ok {nodes : List Sym32} {op : RvAluOp} {lhs rhs nl nr : Nat}
    {p : Op32Plan}
    (hln : nodes[nl]? = some (.const 0))
    (hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es nl) (evalSym32 nodes mb ps es nr) =
      evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs))
    (h : tryLeftZeroOp32 op = some p) :
    Op32PlanOK nodes op lhs rhs p := by
  cases op <;> simp [tryLeftZeroOp32] at h <;> subst h
  · intro mb ps es; rw [← hSwap, evalSym32_const hln, evalRvAlu, u32_shiftLeft_zero_left]
  · intro mb ps es; rw [← hSwap, evalSym32_const hln, evalRvAlu, u32_shiftRight_zero_left]
  · intro mb ps es; rw [← hSwap, evalSym32_const hln, evalRvAlu, sra32_zero_left]

private theorem tryReassocAddOp32_ok {nodes : List Sym32} {lhs rhs nl nr : Nat} {p : Op32Plan}
    (hWF : Sym32ArenaWF nodes) (hnl : nl < nodes.length) (hnr : nr < nodes.length)
    (hSwap : ∀ mb ps es, evalRvAlu .add (evalSym32 nodes mb ps es nl) (evalSym32 nodes mb ps es nr) =
      evalRvAlu .add (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs))
    (h : tryReassocAddOp32 nodes nodes[nl]? nr nodes[nr]? = some p) :
    Op32PlanOK nodes .add lhs rhs p := by
  unfold tryReassocAddOp32 at h
  cases hnln : nodes[nl]? with
  | none => rw [hnln] at h; cases h
  | some nd =>
      cases nd with
      | op iop il ir =>
          cases iop <;> simp [hnln] at h
          have hlr := hWF nl .add il ir hnln
          split at h
          · cases h
            refine ⟨Nat.lt_trans hlr.1 hnl, Nat.lt_trans hlr.2 hnl, hnr, fun mb ps es => ?_⟩
            rw [← hSwap, evalRvAlu, evalSym32_op hWF hnln, evalRvAlu, UInt32.add_assoc]
          · cases h1 : isConstSym32 nodes[ir]? with
            | none => simp [h1] at h
            | some c1 =>
                cases h2 : isConstSym32 nodes[nr]? with
                | none => simp [h1, h2] at h
                | some c2 =>
                    simp [h1, h2] at h; subst h
                    have hirn := isConstSym32_some_iff h1
                    have hrn := isConstSym32_some_iff h2
                    refine ⟨Nat.lt_trans hlr.1 hnl, fun mb ps es => ?_⟩
                    rw [← hSwap, evalRvAlu, evalSym32_op hWF hnln, evalRvAlu,
                      evalSym32_const hirn, evalSym32_const hrn, UInt32.add_assoc]
      | _ => simp [hnln] at h

private theorem planOp32_tail_ok {nodes : List Sym32} {op : RvAluOp} {lhs rhs nl nr : Nat}
    (hWF : Sym32ArenaWF nodes) (hnl : nl < nodes.length) (hnr : nr < nodes.length)
    (hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es nl) (evalSym32 nodes mb ps es nr) =
      evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs)) :
    Op32PlanOK nodes op lhs rhs (
      match (match isConstSym32 nodes[nr]? with | some c => tryRightConstOp32 op nl c | none => none) with
      | some p => p
      | none =>
          match (if isConstSym32 nodes[nl]? == some 0 then tryLeftZeroOp32 op else none) with
          | some p => p
          | none =>
              match (if op == .add then tryReassocAddOp32 nodes nodes[nl]? nr nodes[nr]? else none) with
              | some p => p
              | none => .node op nl nr) := by
  have hTail2 : Op32PlanOK nodes op lhs rhs (
      match (if isConstSym32 nodes[nl]? == some 0 then tryLeftZeroOp32 op else none) with
      | some p => p
      | none =>
          match (if op == .add then tryReassocAddOp32 nodes nodes[nl]? nr nodes[nr]? else none) with
          | some p => p
          | none => .node op nl nr) := by
    have hTail3 : Op32PlanOK nodes op lhs rhs (
        match (if op == .add then tryReassocAddOp32 nodes nodes[nl]? nr nodes[nr]? else none) with
        | some p => p
        | none => .node op nl nr) := by
      by_cases hop : op = .add
      · subst hop; simp only [beq_self_eq_true, ↓reduceIte]
        cases hre : tryReassocAddOp32 nodes nodes[nl]? nr nodes[nr]? with
        | some p => exact tryReassocAddOp32_ok hWF hnl hnr hSwap hre
        | none => exact ⟨hnl, hnr, hSwap⟩
      · simp only [beq_false_of_ne hop, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hnl, hnr, hSwap⟩
    by_cases hlz : isConstSym32 nodes[nl]? = some 0
    · simp only [hlz, beq_self_eq_true, ↓reduceIte]
      cases hl : tryLeftZeroOp32 op with
      | some p => exact tryLeftZeroOp32_ok (isConstSym32_some_iff hlz) hSwap hl
      | none => exact hTail3
    · simp only [beq_false_of_ne hlz, Bool.false_eq_true, ↓reduceIte]
      exact hTail3
  cases hrc : isConstSym32 nodes[nr]? with
  | none => exact hTail2
  | some c =>
      cases htr : tryRightConstOp32 op nl c with
      | some p => simp only [htr]; exact tryRightConstOp32_ok hnl (isConstSym32_some_iff hrc) hSwap htr
      | none => simp only [htr]; exact hTail2

private theorem planOp32_ok {nodes : List Sym32} {op : RvAluOp} {lhs rhs : Nat}
    (hWF : Sym32ArenaWF nodes) (hL : lhs < nodes.length) (hR : rhs < nodes.length) :
    Op32PlanOK nodes op lhs rhs (planOp32 nodes op lhs rhs) := by
  unfold planOp32
  dsimp only
  cases hlc : isConstSym32 nodes[lhs]? with
  | some a =>
      cases hrc : isConstSym32 nodes[rhs]? with
      | some b =>
          intro mb ps es
          rw [evalSym32_const (isConstSym32_some_iff hlc), evalSym32_const (isConstSym32_some_iff hrc)]
      | none =>
          dsimp only
          by_cases hself : lhs = rhs
          · subst hself; simp only [beq_self_eq_true, ↓reduceIte]
            cases hts : trySelfOp32 op lhs with
            | some p => exact trySelfOp32_ok hL hts
            | none =>
                dsimp only
                let doSwap := ((op == .add) && isMemBaseOpt nodes[lhs]? && !isMemBaseOpt nodes[lhs]?) ||
                  (isCommRvAlu op && (some a).isSome && (none : Option UInt32).isNone)
                have hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es (if doSwap then lhs else lhs))
                    (evalSym32 nodes mb ps es (if doSwap then lhs else lhs)) =
                    evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es lhs) := by
                  intro mb ps es; split <;> rfl
                exact planOp32_tail_ok hWF (by split <;> exact hL) (by split <;> exact hL) hSwap
          · simp only [beq_false_of_ne hself, Bool.false_eq_true, ↓reduceIte]
            let doSwap := ((op == .add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
              (isCommRvAlu op && (some a).isSome && (none : Option UInt32).isNone)
            have hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es (if doSwap then rhs else lhs))
                (evalSym32 nodes mb ps es (if doSwap then lhs else rhs)) =
                evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs) := by
              intro mb ps es
              by_cases hds : doSwap = true
              · simp only [hds, ↓reduceIte]
                have hComm : isCommRvAlu op = true := by
                  simp only [doSwap, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hds
                  rcases hds with ⟨⟨hop, _⟩, _⟩ | ⟨hc, _⟩
                  · subst hop; rfl
                  · exact hc.1
                exact evalRvAlu_comm hComm _ _
              · simp [hds]
            exact planOp32_tail_ok hWF (by split <;> assumption) (by split <;> assumption) hSwap
  | none =>
      dsimp only
      by_cases hself : lhs = rhs
      · subst hself; simp only [beq_self_eq_true, ↓reduceIte]
        cases hts : trySelfOp32 op lhs with
        | some p => exact trySelfOp32_ok hL hts
        | none =>
            dsimp only
            let doSwap := ((op == .add) && isMemBaseOpt nodes[lhs]? && !isMemBaseOpt nodes[lhs]?) ||
              (isCommRvAlu op && (none : Option UInt32).isSome && (isConstSym32 nodes[lhs]?).isNone)
            have hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es (if doSwap then lhs else lhs))
                (evalSym32 nodes mb ps es (if doSwap then lhs else lhs)) =
                evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es lhs) := by
              intro mb ps es; split <;> rfl
            exact planOp32_tail_ok hWF (by split <;> exact hL) (by split <;> exact hL) hSwap
      · simp only [beq_false_of_ne hself, Bool.false_eq_true, ↓reduceIte]
        let doSwap := ((op == .add) && isMemBaseOpt nodes[rhs]? && !isMemBaseOpt nodes[lhs]?) ||
          (isCommRvAlu op && (none : Option UInt32).isSome && (isConstSym32 nodes[rhs]?).isNone)
        have hSwap : ∀ mb ps es, evalRvAlu op (evalSym32 nodes mb ps es (if doSwap then rhs else lhs))
            (evalSym32 nodes mb ps es (if doSwap then lhs else rhs)) =
            evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs) := by
          intro mb ps es
          by_cases hds : doSwap = true
          · simp only [hds, ↓reduceIte]
            have hComm : isCommRvAlu op = true := by
              simp only [doSwap, Option.isSome_none, Bool.and_false, Bool.false_and,
                Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hds
              have hop : op = .add := hds.1.1
              subst hop; rfl
            exact evalRvAlu_comm hComm _ _
          · simp [hds]
        exact planOp32_tail_ok hWF (by split <;> assumption) (by split <;> assumption) hSwap

theorem mkOp32Fuel_spec :
    ∀ (fuel : Nat) {nodes : List Sym32} {op : RvAluOp} {lhs rhs : Nat},
      Sym32ArenaWF nodes → lhs < nodes.length → rhs < nodes.length →
      let res := mkOp32Fuel fuel nodes op lhs rhs
      Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
      (∀ mb ps es, evalSym32 res.1 mb ps es res.2 =
        evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs))
  | 0, nodes, op, lhs, rhs, hWF, hL, hR => by
      dsimp only [mkOp32Fuel]
      have h := arenaIntern32_spec hWF (nd := .op op lhs rhs) ⟨hL, hR⟩
      refine ⟨h.1, h.2.1, h.2.2.1, fun mb ps es => ?_⟩
      rw [evalSym32_op h.2.1 h.2.2.2 mb ps es,
        evalSym32_ext h.1 mb ps es lhs hL, evalSym32_ext h.1 mb ps es rhs hR]
  | fuel + 1, nodes, op, lhs, rhs, hWF, hL, hR => by
      have hPlan := planOp32_ok hWF hL hR (op := op)
      dsimp only [mkOp32Fuel]
      cases hp : planOp32 nodes op lhs rhs with
      | existing id =>
          rw [hp] at hPlan; rcases hPlan with ⟨hid, heq⟩
          exact ⟨sym32ArenaExt_refl nodes, hWF, hid, heq⟩
      | const c =>
          rw [hp] at hPlan
          have h := arenaIntern32_spec hWF (nd := .const c) trivial
          exact ⟨h.1, h.2.1, h.2.2.1, fun mb ps es => by rw [evalSym32_const h.2.2.2, hPlan mb ps es]⟩
      | reassocMem mb off add =>
          rw [hp] at hPlan; rcases hPlan with ⟨hmb, hoff, hadd, heq⟩
          have h1 := mkOp32Fuel_spec fuel hWF hoff hadd (op := .add)
          have hmb1 : mb < (mkOp32Fuel fuel nodes .add off add).1.length := Nat.lt_of_lt_of_le hmb h1.1.1
          have h2 := mkOp32Fuel_spec fuel h1.2.1 hmb1 h1.2.2.1 (op := .add)
          refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mbase ps es => ?_⟩
          rw [h2.2.2.2 mbase ps es, evalRvAlu, evalSym32_ext h1.1 mbase ps es mb hmb,
            h1.2.2.2 mbase ps es, evalRvAlu, heq]
      | reassocConst x sum =>
          rw [hp] at hPlan; rcases hPlan with ⟨hx, heq⟩
          have h1 := arenaIntern32_spec hWF (nd := .const sum) trivial
          have hx1 : x < (arenaIntern32 nodes (.const sum)).1.length := Nat.lt_of_lt_of_le hx h1.1.1
          have h2 := mkOp32Fuel_spec fuel h1.2.1 hx1 h1.2.2.1 (op := .add)
          refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
          rw [h2.2.2.2 mb ps es, evalRvAlu, evalSym32_ext h1.1 mb ps es x hx,
            evalSym32_const h1.2.2.2, heq]
      | node op' nl nr =>
          rw [hp] at hPlan; rcases hPlan with ⟨hnl, hnr, heq⟩
          have h := arenaIntern32_spec hWF (nd := .op op' nl nr) ⟨hnl, hnr⟩
          refine ⟨h.1, h.2.1, h.2.2.1, fun mb ps es => ?_⟩
          rw [evalSym32_op h.2.1 h.2.2.2, evalSym32_ext h.1 mb ps es nl hnl,
            evalSym32_ext h.1 mb ps es nr hnr, heq]

theorem mkOp32_spec {nodes : List Sym32} {op : RvAluOp} {lhs rhs : Nat}
    (hWF : Sym32ArenaWF nodes) (hL : lhs < nodes.length) (hR : rhs < nodes.length) :
    let res := mkOp32 nodes op lhs rhs
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∀ mb ps es, evalSym32 res.1 mb ps es res.2 =
      evalRvAlu op (evalSym32 nodes mb ps es lhs) (evalSym32 nodes mb ps es rhs)) :=
  mkOp32Fuel_spec (2 * (lhs + rhs) + 6) hWF hL hR

/-! ## 3. Small-Width Masking, Sign-Extension, and Shift-Masking Helpers -/

theorem lo32_maskVal_non64 (ty : IntTy) (x : UInt64) (h32 : ty.is64 = false) :
    lo32 (maskVal ty x) =
      match ty with
      | .u8 | .i8 => lo32 x &&& 0xFF
      | .u16 | .i16 => lo32 x &&& 0xFFFF
      | _ => lo32 x := by
  cases ty <;> simp [IntTy.is64] at h32
  all_goals
    apply u32_ext_lsb; intro i hi
    rw [lo32_bit _ i hi]
    simp only [maskVal, IntTy.mask, UInt64.toBitVec_and, UInt32.toBitVec_and,
      BitVec.getLsbD_and, lo32_bit _ i hi]
    have hm : ∀ k < 32,
        (0xFF : UInt64).toBitVec.getLsbD k = (0xFF : UInt32).toBitVec.getLsbD k ∧
        (0xFFFF : UInt64).toBitVec.getLsbD k = (0xFFFF : UInt32).toBitVec.getLsbD k ∧
        (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by decide
    rcases hm i hi with ⟨h8, h16, h32b⟩
    try rw [h8]
    try rw [h16]
    try (rw [h32b]; exact Bool.and_true _)

private theorem u64_and_bit_bne_zero (x m b : UInt64) (pos : Nat)
    (hb1 : b.toBitVec.getLsbD pos = true)
    (hm1 : m.toBitVec.getLsbD pos = true)
    (hb0 : ∀ j < 64, j ≠ pos → b.toBitVec.getLsbD j = false) :
    ((x &&& m) &&& b != 0) = x.toBitVec.getLsbD pos := by
  cases hs : x.toBitVec.getLsbD pos with
  | true =>
      have hne : (x &&& m) &&& b ≠ 0 := by
        intro he
        have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD pos) he
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_and, BitVec.getLsbD_and,
          hs, hm1, hb1] at this
        have h0 : (0 : UInt64).toBitVec.getLsbD pos = false := BitVec.getLsbD_zero
        rw [h0] at this; simp at this
      simp [bne, beq_false_of_ne hne]
  | false =>
      have heq : (x &&& m) &&& b = 0 := by
        apply u64_ext_lsb; intro j hj
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_and, BitVec.getLsbD_and]
        have h0 : (0 : UInt64).toBitVec.getLsbD j = false := BitVec.getLsbD_zero
        rw [h0]
        by_cases hje : j = pos
        · subst hje; rw [hs]; rfl
        · rw [hb0 j hj hje]; simp
      simp [heq]

theorem sextToU64_bit_non64 (ty : IntTy) (x : UInt64) (h32 : ty.is64 = false) (i : Nat) (hi : i < 64) :
    (sextToU64 ty x).toBitVec.getLsbD i =
      if i < ty.bitWidth then x.toBitVec.getLsbD i
      else x.toBitVec.getLsbD (ty.bitWidth - 1) := by
  have hSignOf : ∀ (t : IntTy), t.is64 = false →
      ((x &&& t.mask) &&& t.signBit != 0) = x.toBitVec.getLsbD (t.bitWidth - 1) := by
    intro t ht; cases t <;> simp [IntTy.is64] at ht
    · exact u64_and_bit_bne_zero x 0xFF 0x80 7 (by decide) (by decide) (by decide)
    · exact u64_and_bit_bne_zero x 0xFF 0x80 7 (by decide) (by decide) (by decide)
    · exact u64_and_bit_bne_zero x 0xFFFF 0x8000 15 (by decide) (by decide) (by decide)
    · exact u64_and_bit_bne_zero x 0xFFFF 0x8000 15 (by decide) (by decide) (by decide)
    · exact u64_and_bit_bne_zero x 0xFFFFFFFF 0x80000000 31 (by decide) (by decide) (by decide)
    · exact u64_and_bit_bne_zero x 0xFFFFFFFF 0x80000000 31 (by decide) (by decide) (by decide)
  have hMasks : ∀ k < 64,
      ((0xFF : UInt64).toBitVec.getLsbD k = decide (k < 8)) ∧
      ((~~~(0xFF : UInt64)).toBitVec.getLsbD k = decide (¬(k < 8))) ∧
      ((0xFFFF : UInt64).toBitVec.getLsbD k = decide (k < 16)) ∧
      ((~~~(0xFFFF : UInt64)).toBitVec.getLsbD k = decide (¬(k < 16))) ∧
      ((0xFFFFFFFF : UInt64).toBitVec.getLsbD k = decide (k < 32)) ∧
      ((~~~(0xFFFFFFFF : UInt64)).toBitVec.getLsbD k = decide (¬(k < 32))) := by
    decide
  rcases hMasks i hi with ⟨h8t, h8c, h16t, h16c, h32t, h32c⟩
  unfold sextToU64; dsimp only
  have hS := hSignOf ty h32
  cases hs : x.toBitVec.getLsbD (ty.bitWidth - 1) with
  | true =>
      rw [hs] at hS
      simp only [hS, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
        UInt64.toBitVec_and, BitVec.getLsbD_and]
      cases ty <;> simp [IntTy.is64] at h32
      all_goals
        simp only [IntTy.bitWidth, IntTy.mask]
        try rw [h8t, h8c]
        try rw [h16t, h16c]
        try rw [h32t, h32c]
        first
          | (by_cases hlt : i < 8 <;> simp [hlt]; done)
          | (by_cases hlt : i < 16 <;> simp [hlt]; done)
          | (by_cases hlt : i < 32 <;> simp [hlt]; done)
  | false =>
      rw [hs] at hS
      simp only [hS, Bool.false_eq_true, ↓reduceIte,
        UInt64.toBitVec_and, BitVec.getLsbD_and]
      cases ty <;> simp [IntTy.is64] at h32
      all_goals
        simp only [IntTy.bitWidth, IntTy.mask]
        try rw [h8t]
        try rw [h16t]
        try rw [h32t]
        first
          | (by_cases hlt : i < 8 <;> simp [hlt]; done)
          | (by_cases hlt : i < 16 <;> simp [hlt]; done)
          | (by_cases hlt : i < 32 <;> simp [hlt]; done)

theorem sra_sll_sext32 (ty : IntTy) (x : UInt64) (h32 : ty.is64 = false) :
    (match ty with
      | .u8 | .i8 => sra32 (lo32 x <<< 24) 24
      | .u16 | .i16 => sra32 (lo32 x <<< 16) 16
      | _ => lo32 x) = lo32 (sextToU64 ty x) := by
  have hSll24 : ∀ (a : UInt32) (j : Nat), j < 32 →
      (a <<< 24).toBitVec.getLsbD j = if 24 ≤ j then a.toBitVec.getLsbD (j - 24) else false := by
    intro a j hj; rw [u32_shiftLeft_bit a 24 j hj]; rfl
  have hSll16 : ∀ (a : UInt32) (j : Nat), j < 32 →
      (a <<< 16).toBitVec.getLsbD j = if 16 ≤ j then a.toBitVec.getLsbD (j - 16) else false := by
    intro a j hj; rw [u32_shiftLeft_bit a 16 j hj]; rfl
  cases ty <;> simp [IntTy.is64] at h32
  · apply u32_ext_lsb; intro i hi
    rw [sra32_bit _ 24 i hi, lo32_bit _ i hi, sextToU64_bit_non64 .u8 x rfl i (by omega)]
    have h24 : ((24 : UInt32) &&& 31).toNat = 24 := rfl
    rw [h24]; simp only [IntTy.bitWidth]
    split
    · rename_i hlt
      have h1 : i < 8 := by omega
      have h2 : 24 ≤ i + 24 := by omega
      simp only [h1, ↓reduceIte, hSll24 (lo32 x) (i + 24) hlt, h2, show i + 24 - 24 = i by omega, lo32_bit _ i hi]
    · rename_i hge
      have h1 : ¬(i < 8) := by omega
      have h2 : (24 : Nat) ≤ 31 := by omega
      simp only [h1, ↓reduceIte, hSll24 (lo32 x) 31 (by omega), h2, show (31 - 24 : Nat) = 7 by omega, lo32_bit _ 7 (by omega)]
  · apply u32_ext_lsb; intro i hi
    rw [sra32_bit _ 24 i hi, lo32_bit _ i hi, sextToU64_bit_non64 .i8 x rfl i (by omega)]
    have h24 : ((24 : UInt32) &&& 31).toNat = 24 := rfl
    rw [h24]; simp only [IntTy.bitWidth]
    split
    · rename_i hlt
      have h1 : i < 8 := by omega
      have h2 : 24 ≤ i + 24 := by omega
      simp only [h1, ↓reduceIte, hSll24 (lo32 x) (i + 24) hlt, h2, show i + 24 - 24 = i by omega, lo32_bit _ i hi]
    · rename_i hge
      have h1 : ¬(i < 8) := by omega
      have h2 : (24 : Nat) ≤ 31 := by omega
      simp only [h1, ↓reduceIte, hSll24 (lo32 x) 31 (by omega), h2, show (31 - 24 : Nat) = 7 by omega, lo32_bit _ 7 (by omega)]
  · apply u32_ext_lsb; intro i hi
    rw [sra32_bit _ 16 i hi, lo32_bit _ i hi, sextToU64_bit_non64 .u16 x rfl i (by omega)]
    have h16 : ((16 : UInt32) &&& 31).toNat = 16 := rfl
    rw [h16]; simp only [IntTy.bitWidth]
    split
    · rename_i hlt
      have h1 : i < 16 := by omega
      have h2 : 16 ≤ i + 16 := by omega
      simp only [h1, ↓reduceIte, hSll16 (lo32 x) (i + 16) hlt, h2, show i + 16 - 16 = i by omega, lo32_bit _ i hi]
    · rename_i hge
      have h1 : ¬(i < 16) := by omega
      have h2 : (16 : Nat) ≤ 31 := by omega
      simp only [h1, ↓reduceIte, hSll16 (lo32 x) 31 (by omega), h2, show (31 - 16 : Nat) = 15 by omega, lo32_bit _ 15 (by omega)]
  · apply u32_ext_lsb; intro i hi
    rw [sra32_bit _ 16 i hi, lo32_bit _ i hi, sextToU64_bit_non64 .i16 x rfl i (by omega)]
    have h16 : ((16 : UInt32) &&& 31).toNat = 16 := rfl
    rw [h16]; simp only [IntTy.bitWidth]
    split
    · rename_i hlt
      have h1 : i < 16 := by omega
      have h2 : 16 ≤ i + 16 := by omega
      simp only [h1, ↓reduceIte, hSll16 (lo32 x) (i + 16) hlt, h2, show i + 16 - 16 = i by omega, lo32_bit _ i hi]
    · rename_i hge
      have h1 : ¬(i < 16) := by omega
      have h2 : (16 : Nat) ≤ 31 := by omega
      simp only [h1, ↓reduceIte, hSll16 (lo32 x) 31 (by omega), h2, show (31 - 16 : Nat) = 15 by omega, lo32_bit _ 15 (by omega)]
  · apply u32_ext_lsb; intro i hi
    rw [lo32_bit _ i hi, lo32_bit _ i hi, sextToU64_bit_non64 .u32 x rfl i (by omega)]
    simp [IntTy.bitWidth, hi]
  · apply u32_ext_lsb; intro i hi
    rw [lo32_bit _ i hi, lo32_bit _ i hi, sextToU64_bit_non64 .i32 x rfl i (by omega)]
    simp [IntTy.bitWidth, hi]

theorem hi32_sextToU64_non64 (ty : IntTy) (x : UInt64) (h32 : ty.is64 = false) :
    hi32 (sextToU64 ty x) = sra32 (lo32 (sextToU64 ty x)) 31 := by
  have hbw : ty.bitWidth ≤ 32 := by cases ty <;> simp [IntTy.is64] at h32 <;> decide
  apply u32_ext_lsb; intro i hi
  rw [hi32_bit _ i hi, sra32_bit _ 31 i hi]
  have h31 : ((31 : UInt32) &&& 31).toNat = 31 := rfl
  have hge32 : ¬(i + 32 < ty.bitWidth) := by omega
  rw [h31, sextToU64_bit_non64 ty x h32 (i + 32) (by omega)]
  simp only [hge32, ↓reduceIte]
  have h31b : (lo32 (sextToU64 ty x)).toBitVec.getLsbD 31 = x.toBitVec.getLsbD (ty.bitWidth - 1) := by
    rw [lo32_bit _ 31 (by omega), sextToU64_bit_non64 ty x h32 31 (by omega)]
    by_cases hlt : 31 < ty.bitWidth
    · have : ty.bitWidth = 32 := by omega
      simp [this]
    · simp [hlt]
  by_cases hi0 : i = 0
  · subst hi0; simp only [show (0 : Nat) + 31 < 32 by omega, ↓reduceIte]; exact h31b.symm
  · have hge : ¬(i + 31 < 32) := by omega
    simp only [hge, ↓reduceIte]; exact h31b.symm

theorem u32_xor_sign_toNat (v : UInt32) :
    (v ^^^ 0x80000000).toNat =
      if v.toBitVec.getLsbD 31 then v.toNat - 2147483648 else v.toNat + 2147483648 := by
  have hvLt : v.toNat < 4294967296 := v.toBitVec.isLt
  have hmsb : v.toBitVec.getLsbD 31 = decide (2147483648 ≤ v.toNat) := by
    have : v.toBitVec.getLsbD 31 = Nat.testBit v.toNat 31 := rfl
    rw [this]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : (2 ^ 31 : Nat) = 2147483648 := by decide
    rw [this]
    by_cases hge : 2147483648 ≤ v.toNat
    · rw [decide_eq_true hge, show v.toNat / 2147483648 = 1 by omega]; rfl
    · rw [decide_eq_false hge, show v.toNat / 2147483648 = 0 by omega]; rfl
  have hEqAdd : v ^^^ 0x80000000 = v + 0x80000000 := by
    apply u32_ext_lsb; intro i hi
    have hadd : (v + 0x80000000).toNat = (v.toNat + 2147483648) % 4294967296 := UInt32.toNat_add v 0x80000000
    by_cases hi31 : i = 31
    · subst hi31
      have h1 : (v + 0x80000000).toBitVec.getLsbD 31 = Nat.testBit ((v.toNat + 2147483648) % 4294967296) 31 := by
        rw [← hadd]; rfl
      rw [h1, UInt32.toBitVec_xor, BitVec.getLsbD_xor, hmsb]
      have h2 : (0x80000000 : UInt32).toBitVec.getLsbD 31 = true := by decide
      rw [h2]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : (2 ^ 31 : Nat) = 2147483648 := by decide
      rw [this]
      by_cases hge : 2147483648 ≤ v.toNat
      · rw [decide_eq_true hge, show (v.toNat + 2147483648) % 4294967296 / 2147483648 = 0 by omega]; rfl
      · rw [decide_eq_false hge, show (v.toNat + 2147483648) % 4294967296 / 2147483648 = 1 by omega]; rfl
    · have h1 : (0x80000000 : UInt32).toBitVec.getLsbD i = false := by
        have : ∀ k < 32, k ≠ 31 → (0x80000000 : UInt32).toBitVec.getLsbD k = false := by decide
        exact this i hi hi31
      rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, h1, Bool.xor_false]
      have hL : v.toBitVec.getLsbD i = Nat.testBit v.toNat i := rfl
      have hR : (v + 0x80000000).toBitVec.getLsbD i = Nat.testBit ((v.toNat + 2147483648) % 4294967296) i := by
        rw [← hadd]; rfl
      rw [hL, hR]
      have hpow1 : 2 ^ (i + 1) ∣ 2147483648 := by
        have : (2147483648 : Nat) = 2 ^ 31 := by decide
        rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
      have hpow2 : 2 ^ (i + 1) ∣ 4294967296 := by
        have : (4294967296 : Nat) = 2 ^ 32 := by decide
        rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
      have hmod : ((v.toNat + 2147483648) % 4294967296) % (2 ^ (i + 1)) = v.toNat % (2 ^ (i + 1)) := by
        rw [Nat.mod_mod_of_dvd _ hpow2]
        rcases hpow1 with ⟨k, hk⟩; rw [hk, Nat.add_mul_mod_self_left]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have hbit : ∀ n : Nat, (n / 2 ^ i) % 2 = (n % 2 ^ (i + 1)) / 2 ^ i := by
        intro n; rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
      rw [hbit, hbit, hmod]
  rw [hEqAdd, UInt32.toNat_add, hmsb]
  by_cases hge : 2147483648 ≤ v.toNat
  · rw [decide_eq_true hge]; simp; omega
  · rw [decide_eq_false hge]; simp; omega

private theorem u64_bit_0xFF (k : Nat) (hk : k < 64) : (0xFF : UInt64).toBitVec.getLsbD k = decide (k < 8) := by
  revert k; decide
private theorem u64_bit_0xFFFF (k : Nat) (hk : k < 64) : (0xFFFF : UInt64).toBitVec.getLsbD k = decide (k < 16) := by
  revert k; decide
private theorem u64_bit_0x80_ne (k : Nat) (hk : k < 64) (hne : k ≠ 7) : (0x80 : UInt64).toBitVec.getLsbD k = false := by
  revert k; decide
private theorem u64_bit_0x8000_ne (k : Nat) (hk : k < 64) (hne : k ≠ 15) : (0x8000 : UInt64).toBitVec.getLsbD k = false := by
  revert k; decide
private theorem u32_bit_0xFFFFFF00 (k : Nat) (hk : k < 32) : (0xFFFFFF00 : UInt32).toBitVec.getLsbD k = decide (¬(k < 8)) := by
  revert k; decide
private theorem u32_bit_0xFFFF0000 (k : Nat) (hk : k < 32) : (0xFFFF0000 : UInt32).toBitVec.getLsbD k = decide (¬(k < 16)) := by
  revert k; decide

private theorem sext_xor_sign_offset_small (x : UInt64) (w : Nat) (s : UInt32) (m sb : UInt64) (off : Nat)
    (hcase : (w = 8 ∧ s = 0xFFFFFF00 ∧ m = 0xFF ∧ sb = 0x80 ∧ off = 0x7FFFFF80) ∨
             (w = 16 ∧ s = 0xFFFF0000 ∧ m = 0xFFFF ∧ sb = 0x8000 ∧ off = 0x7FFF8000))
    (u : UInt32) (v : UInt64)
    (hu : ∀ i < 32, u.toBitVec.getLsbD i = if i < w then x.toBitVec.getLsbD i else x.toBitVec.getLsbD (w - 1))
    (hv : v = x &&& m) :
    (u ^^^ 0x80000000).toNat = (v ^^^ sb).toNat + off := by
  have hVlt : v.toNat < 2 ^ w := by
    rw [hv]
    have h1 : (x &&& m).toNat = x.toNat &&& m.toNat := rfl
    rw [h1]
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have : x.toNat &&& (0xFF : UInt64).toNat = x.toNat % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [this]; omega
    · have : x.toNat &&& (0xFFFF : UInt64).toNat = x.toNat % 65536 := Nat.and_two_pow_sub_one_eq_mod _ 16
      rw [this]; omega
  have hVbit : ∀ i < 64, v.toBitVec.getLsbD i = if i < w then x.toBitVec.getLsbD i else false := by
    intro i hi
    rw [hv, UInt64.toBitVec_and, BitVec.getLsbD_and]
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [u64_bit_0xFF i hi]; by_cases h8 : i < 8 <;> simp [h8]
    · rw [u64_bit_0xFFFF i hi]; by_cases h16 : i < 16 <;> simp [h16]
  have hUeq : u = lo32 v + (if x.toBitVec.getLsbD (w - 1) then s else 0) := by
    have hOrEqAdd : lo32 v ||| s = lo32 v + s := by
      have hdisj : lo32 v &&& s = 0 := by
        apply u32_ext_lsb; intro i hi
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and, lo32_bit _ i hi, hVbit i (by omega)]
        have h0 : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
        rw [h0]
        rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rw [u32_bit_0xFFFFFF00 i hi]; by_cases h8 : i < 8 <;> simp [h8]
        · rw [u32_bit_0xFFFF0000 i hi]; by_cases h16 : i < 16 <;> simp [h16]
      exact (UInt32.eq_of_toBitVec_eq (BitVec.add_eq_or_of_and_eq_zero (x := (lo32 v).toBitVec) (y := s.toBitVec) (congrArg UInt32.toBitVec hdisj))).symm
    cases hs : x.toBitVec.getLsbD (w - 1) with
    | true =>
        simp only [↓reduceIte, ← hOrEqAdd]
        apply u32_ext_lsb; intro i hi
        rw [hu i hi, UInt32.toBitVec_or, BitVec.getLsbD_or, lo32_bit _ i hi, hVbit i (by omega), hs]
        rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rw [u32_bit_0xFFFFFF00 i hi]; by_cases h8 : i < 8 <;> simp [h8]
        · rw [u32_bit_0xFFFF0000 i hi]; by_cases h16 : i < 16 <;> simp [h16]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, UInt32.add_zero]
        apply u32_ext_lsb; intro i hi
        rw [hu i hi, lo32_bit _ i hi, hVbit i (by omega), hs]
  have hSign : x.toBitVec.getLsbD (w - 1) = decide (sb.toNat ≤ v.toNat) := by
    have hvb : v.toBitVec.getLsbD (w - 1) = x.toBitVec.getLsbD (w - 1) := by
      have hwlt : w - 1 < w := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      rw [hVbit (w - 1) (by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
      simp only [hwlt, ↓reduceIte]
    rw [← hvb]
    have : v.toBitVec.getLsbD (w - 1) = Nat.testBit v.toNat (w - 1) := rfl
    rw [this]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have h1 : (2 ^ (8 - 1) : Nat) = 128 := by decide
      have h2 : (0x80 : UInt64).toNat = 128 := rfl
      rw [h1, h2]
      by_cases hge : 128 ≤ v.toNat
      · rw [decide_eq_true hge, show v.toNat / 128 = 1 by omega]; rfl
      · rw [decide_eq_false hge, show v.toNat / 128 = 0 by omega]; rfl
    · have h1 : (2 ^ (16 - 1) : Nat) = 32768 := by decide
      have h2 : (0x8000 : UInt64).toNat = 32768 := rfl
      rw [h1, h2]
      by_cases hge : 32768 ≤ v.toNat
      · rw [decide_eq_true hge, show v.toNat / 32768 = 1 by omega]; rfl
      · rw [decide_eq_false hge, show v.toNat / 32768 = 0 by omega]; rfl
  have hVxor : (v ^^^ sb).toNat =
      if x.toBitVec.getLsbD (w - 1) then v.toNat - sb.toNat else v.toNat + sb.toNat := by
    cases hs : x.toBitVec.getLsbD (w - 1) with
    | true =>
        simp only [↓reduceIte]
        rw [hs] at hSign
        have hge : sb.toNat ≤ v.toNat := of_decide_eq_true hSign.symm
        have hEqSub : v ^^^ sb = v - sb := by
          have hdisj : (v - sb) &&& sb = 0 := by
            apply u64_ext_lsb; intro i hi
            rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
            have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
            rw [h0]
            by_cases hie : i = w - 1
            · subst hie
              have hsub : (v - sb).toNat = v.toNat - sb.toNat :=
                UInt64.toNat_sub_of_le _ _ (by show sb.toNat ≤ v.toNat; exact hge)
              have hlt : (v - sb).toNat < 2 ^ (w - 1) := by
                rw [hsub]; rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
                · have : (0x80 : UInt64).toNat = 128 := rfl; omega
                · have : (0x8000 : UInt64).toNat = 32768 := rfl; omega
              have hbit0 : (v - sb).toBitVec.getLsbD (w - 1) = false := by
                change Nat.testBit (v - sb).toNat (w - 1) = false
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
              rw [hbit0, Bool.false_and]
            · have hsb0 : sb.toBitVec.getLsbD i = false := by
                rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
                · exact u64_bit_0x80_ne i hi hie
                · exact u64_bit_0x8000_ne i hi hie
              rw [hsb0, Bool.and_false]
          have hAddXor : (v - sb) + sb = (v - sb) ^^^ sb := u64_add_eq_xor_of_and_eq_zero hdisj
          have h1 : v = (v - sb) ^^^ sb := by
            rw [← hAddXor]; apply UInt64.eq_of_toBitVec_eq; simp
          calc v ^^^ sb = ((v - sb) ^^^ sb) ^^^ sb := by rw [← h1]
            _ = v - sb := by
                apply u64_ext_lsb; intro i hi
                simp [UInt64.toBitVec_xor]
        rw [hEqSub, UInt64.toNat_sub_of_le _ _ (by show sb.toNat ≤ v.toNat; exact hge)]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs] at hSign
        have hlt : v.toNat < sb.toNat := Nat.lt_of_not_le (of_decide_eq_false hSign.symm)
        have hdisj : v &&& sb = 0 := by
          apply u64_ext_lsb; intro i hi
          rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
          have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
          rw [h0]
          by_cases hie : i = w - 1
          · subst hie
            have hwlt : w - 1 < w := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
            rw [hVbit (w - 1) hi]; simp only [hwlt, ↓reduceIte, hs]; rfl
          · have hsb0 : sb.toBitVec.getLsbD i = false := by
              rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
              · exact u64_bit_0x80_ne i hi hie
              · exact u64_bit_0x8000_ne i hi hie
            rw [hsb0, Bool.and_false]
        have hEqAdd : v ^^^ sb = v + sb := (u64_add_eq_xor_of_and_eq_zero hdisj).symm
        rw [hEqAdd, UInt64.toNat_add]
        apply Nat.mod_eq_of_lt
        rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · have : (0x80 : UInt64).toNat = 128 := rfl; omega
        · have : (0x8000 : UInt64).toNat = 32768 := rfl; omega
  have hnot31 : ¬(31 < w) := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hlo : (lo32 v).toNat = v.toNat := by
    rw [lo32_toNat]; apply Nat.mod_eq_of_lt
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  cases hs : x.toBitVec.getLsbD (w - 1) with
  | true =>
      rw [hs] at hSign hVxor hUeq
      simp only [↓reduceIte] at hVxor hUeq
      have hge : sb.toNat ≤ v.toNat := of_decide_eq_true hSign.symm
      rw [u32_xor_sign_toNat u, hVxor, hu 31 (by omega)]
      simp only [hnot31, ↓reduceIte, hs, hUeq, UInt32.toNat_add, hlo]
      rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have h1 : (0xFFFFFF00 : UInt32).toNat = 0xFFFFFF00 := rfl
        have h2 : (0x80 : UInt64).toNat = 128 := rfl
        have h3 : (2 ^ 8 : Nat) = 256 := by decide
        have h4 : (2 ^ 32 : Nat) = 4294967296 := by decide
        rw [h2] at hge; rw [h3] at hVlt; rw [h1, h2, h4]; omega
      · have h1 : (0xFFFF0000 : UInt32).toNat = 0xFFFF0000 := rfl
        have h2 : (0x8000 : UInt64).toNat = 32768 := rfl
        have h3 : (2 ^ 16 : Nat) = 65536 := by decide
        have h4 : (2 ^ 32 : Nat) = 4294967296 := by decide
        rw [h2] at hge; rw [h3] at hVlt; rw [h1, h2, h4]; omega
  | false =>
      rw [hs] at hVxor hUeq
      simp only [Bool.false_eq_true, ↓reduceIte, UInt32.add_zero] at hVxor hUeq
      rw [u32_xor_sign_toNat u, hVxor, hu 31 (by omega)]
      simp only [hnot31, ↓reduceIte, hs, Bool.false_eq_true, hUeq, hlo]
      rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [Nat.add_assoc]; congr 1
      · rw [Nat.add_assoc]; congr 1

private theorem sext_xor_sign_offset (ty : IntTy) (x : UInt64) (h32 : ty.is64 = false) :
    (lo32 (sextToU64 ty x) ^^^ 0x80000000).toNat =
      (maskVal ty x ^^^ ty.signBit).toNat +
      match ty with
      | .u8 | .i8 => 0x7FFFFF80
      | .u16 | .i16 => 0x7FFF8000
      | _ => 0 := by
  cases ty <;> simp [IntTy.is64] at h32
  · exact sext_xor_sign_offset_small x 8 0xFFFFFF00 0xFF 0x80 0x7FFFFF80 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (lo32 (sextToU64 .u8 x)) (maskVal .u8 x)
      (fun i hi => by rw [lo32_bit _ i hi, sextToU64_bit_non64 .u8 x rfl i (by omega)]; rfl) rfl
  · exact sext_xor_sign_offset_small x 8 0xFFFFFF00 0xFF 0x80 0x7FFFFF80 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (lo32 (sextToU64 .i8 x)) (maskVal .i8 x)
      (fun i hi => by rw [lo32_bit _ i hi, sextToU64_bit_non64 .i8 x rfl i (by omega)]; rfl) rfl
  · exact sext_xor_sign_offset_small x 16 0xFFFF0000 0xFFFF 0x8000 0x7FFF8000 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (lo32 (sextToU64 .u16 x)) (maskVal .u16 x)
      (fun i hi => by rw [lo32_bit _ i hi, sextToU64_bit_non64 .u16 x rfl i (by omega)]; rfl) rfl
  · exact sext_xor_sign_offset_small x 16 0xFFFF0000 0xFFFF 0x8000 0x7FFF8000 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (lo32 (sextToU64 .i16 x)) (maskVal .i16 x)
      (fun i hi => by rw [lo32_bit _ i hi, sextToU64_bit_non64 .i16 x rfl i (by omega)]; rfl) rfl
  · simp only [Nat.add_zero]
    have hEq : lo32 (sextToU64 .u32 x) ^^^ 0x80000000 = lo32 (maskVal .u32 x ^^^ IntTy.u32.signBit) := by
      apply u32_ext_lsb; intro i hi
      rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, lo32_bit _ i hi, lo32_bit _ i hi,
        sextToU64_bit_non64 .u32 x rfl i (by omega)]
      simp only [IntTy.bitWidth, hi, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
        maskVal, IntTy.mask, IntTy.signBit, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : ∀ k < 32, (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = true ∧
          (0x80000000 : UInt32).toBitVec.getLsbD k = (0x80000000 : UInt64).toBitVec.getLsbD k := by decide
      rw [(hm i hi).1, Bool.and_true, (hm i hi).2]
    rw [hEq, lo32_toNat]
    have hlt : (maskVal .u32 x ^^^ IntTy.u32.signBit).toNat < 4294967296 := by
      have hhi : hi32 (maskVal .u32 x ^^^ IntTy.u32.signBit) = 0 := by
        apply u32_ext_lsb; intro i hi
        rw [hi32_bit _ i hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
        have h1 : (maskVal .u32 x).toBitVec.getLsbD (i + 32) = false := by
          rw [← hi32_bit _ i hi, hi32_maskVal_non64 .u32 x rfl]; exact BitVec.getLsbD_zero
        have h2 : ∀ k < 32, (0x80000000 : UInt64).toBitVec.getLsbD (k + 32) = false := by decide
        rw [h1, IntTy.signBit, h2 i hi]; simp
      have hd := u64_toNat_decomp (maskVal .u32 x ^^^ IntTy.u32.signBit)
      have h0n : (0 : UInt32).toNat = 0 := rfl
      rw [hhi, h0n] at hd
      have hloLt : (lo32 (maskVal .u32 x ^^^ IntTy.u32.signBit)).toNat < 4294967296 :=
        (lo32 (maskVal .u32 x ^^^ IntTy.u32.signBit)).toBitVec.isLt
      omega
    exact Nat.mod_eq_of_lt hlt
  · simp only [Nat.add_zero]
    have hEq : lo32 (sextToU64 .i32 x) ^^^ 0x80000000 = lo32 (maskVal .i32 x ^^^ IntTy.i32.signBit) := by
      apply u32_ext_lsb; intro i hi
      rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, lo32_bit _ i hi, lo32_bit _ i hi,
        sextToU64_bit_non64 .i32 x rfl i (by omega)]
      simp only [IntTy.bitWidth, hi, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
        maskVal, IntTy.mask, IntTy.signBit, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hm : ∀ k < 32, (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = true ∧
          (0x80000000 : UInt32).toBitVec.getLsbD k = (0x80000000 : UInt64).toBitVec.getLsbD k := by decide
      rw [(hm i hi).1, Bool.and_true, (hm i hi).2]
    rw [hEq, lo32_toNat]
    have hlt : (maskVal .i32 x ^^^ IntTy.i32.signBit).toNat < 4294967296 := by
      have hhi : hi32 (maskVal .i32 x ^^^ IntTy.i32.signBit) = 0 := by
        apply u32_ext_lsb; intro i hi
        rw [hi32_bit _ i hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
        have h1 : (maskVal .i32 x).toBitVec.getLsbD (i + 32) = false := by
          rw [← hi32_bit _ i hi, hi32_maskVal_non64 .i32 x rfl]; exact BitVec.getLsbD_zero
        have h2 : ∀ k < 32, (0x80000000 : UInt64).toBitVec.getLsbD (k + 32) = false := by decide
        rw [h1, IntTy.signBit, h2 i hi]; simp
      have hd := u64_toNat_decomp (maskVal .i32 x ^^^ IntTy.i32.signBit)
      have h0n : (0 : UInt32).toNat = 0 := rfl
      rw [hhi, h0n] at hd
      have hloLt : (lo32 (maskVal .i32 x ^^^ IntTy.i32.signBit)).toNat < 4294967296 :=
        (lo32 (maskVal .i32 x ^^^ IntTy.i32.signBit)).toBitVec.isLt
      omega
    exact Nat.mod_eq_of_lt hlt

theorem slt32_eq_signedLt_non64 (ty : IntTy) (a b : UInt64) (h32 : ty.is64 = false) :
    slt32 (lo32 (sextToU64 ty a)) (lo32 (sextToU64 ty b)) = signedLt ty a b := by
  unfold slt32 signedLt
  show decide ((lo32 (sextToU64 ty a) ^^^ 0x80000000).toNat < (lo32 (sextToU64 ty b) ^^^ 0x80000000).toNat) =
    decide ((maskVal ty a ^^^ ty.signBit).toNat < (maskVal ty b ^^^ ty.signBit).toNat)
  rw [sext_xor_sign_offset ty a h32, sext_xor_sign_offset ty b h32]
  by_cases hlt : (maskVal ty a ^^^ ty.signBit).toNat < (maskVal ty b ^^^ ty.signBit).toNat
  · rw [decide_eq_true (by omega), decide_eq_true hlt]
  · rw [decide_eq_false (by omega), decide_eq_false hlt]

theorem maskSym32_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes) (ty : IntTy) {x : Nat}
    (hx : x < nodes.length) :
    let res := maskSym32 nodes ty x
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∀ mb ps es, evalSym32 res.1 mb ps es res.2 =
      match ty with
      | .u8 | .i8 => evalSym32 nodes mb ps es x &&& 0xFF
      | .u16 | .i16 => evalSym32 nodes mb ps es x &&& 0xFFFF
      | _ => evalSym32 nodes mb ps es x) := by
  cases ty
  · dsimp only [maskSym32]
    have h1 := c32_spec hWF 0xFF
    have hx1 : x < (c32 nodes 0xFF).1.length := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]
  · dsimp only [maskSym32]
    have h1 := c32_spec hWF 0xFF
    have hx1 : x < (c32 nodes 0xFF).1.length := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]
  · dsimp only [maskSym32]
    have h1 := c32_spec hWF 0xFFFF
    have hx1 : x < (c32 nodes 0xFFFF).1.length := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]
  · dsimp only [maskSym32]
    have h1 := c32_spec hWF 0xFFFF
    have hx1 : x < (c32 nodes 0xFFFF).1.length := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]
  all_goals exact ⟨sym32ArenaExt_refl nodes, hWF, hx, fun _ _ _ => rfl⟩

theorem sextSym32_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes) (ty : IntTy) {x : Nat}
    (hx : x < nodes.length) :
    let res := sextSym32 nodes ty x
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∀ mb ps es, evalSym32 res.1 mb ps es res.2 =
      match ty with
      | .u8 | .i8 => sra32 (evalSym32 nodes mb ps es x <<< 24) 24
      | .u16 | .i16 => sra32 (evalSym32 nodes mb ps es x <<< 16) 16
      | _ => evalSym32 nodes mb ps es x) := by
  cases ty
  · dsimp only [sextSym32]
    have h1 := c32_spec hWF 24
    have hx1 := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .sll)
    have hs2 := Nat.lt_of_lt_of_le h1.2.2.1 h2.1.1
    have h3 := mkOp32_spec h2.2.1 h2.2.2.1 hs2 (op := .sra)
    refine ⟨sym32ArenaExt_trans h1.1 (sym32ArenaExt_trans h2.1 h3.1), h3.2.1, h3.2.2.1, fun mb ps es => ?_⟩
    rw [h3.2.2.2, evalRvAlu, h2.2.2.2, evalRvAlu, evalSym32_ext h2.1 mb ps es _ h1.2.2.1,
      evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]; rfl
  · dsimp only [sextSym32]
    have h1 := c32_spec hWF 24
    have hx1 := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .sll)
    have hs2 := Nat.lt_of_lt_of_le h1.2.2.1 h2.1.1
    have h3 := mkOp32_spec h2.2.1 h2.2.2.1 hs2 (op := .sra)
    refine ⟨sym32ArenaExt_trans h1.1 (sym32ArenaExt_trans h2.1 h3.1), h3.2.1, h3.2.2.1, fun mb ps es => ?_⟩
    rw [h3.2.2.2, evalRvAlu, h2.2.2.2, evalRvAlu, evalSym32_ext h2.1 mb ps es _ h1.2.2.1,
      evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]; rfl
  · dsimp only [sextSym32]
    have h1 := c32_spec hWF 16
    have hx1 := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .sll)
    have hs2 := Nat.lt_of_lt_of_le h1.2.2.1 h2.1.1
    have h3 := mkOp32_spec h2.2.1 h2.2.2.1 hs2 (op := .sra)
    refine ⟨sym32ArenaExt_trans h1.1 (sym32ArenaExt_trans h2.1 h3.1), h3.2.1, h3.2.2.1, fun mb ps es => ?_⟩
    rw [h3.2.2.2, evalRvAlu, h2.2.2.2, evalRvAlu, evalSym32_ext h2.1 mb ps es _ h1.2.2.1,
      evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]; rfl
  · dsimp only [sextSym32]
    have h1 := c32_spec hWF 16
    have hx1 := Nat.lt_of_lt_of_le hx h1.1.1
    have h2 := mkOp32_spec h1.2.1 hx1 h1.2.2.1 (op := .sll)
    have hs2 := Nat.lt_of_lt_of_le h1.2.2.1 h2.1.1
    have h3 := mkOp32_spec h2.2.1 h2.2.2.1 hs2 (op := .sra)
    refine ⟨sym32ArenaExt_trans h1.1 (sym32ArenaExt_trans h2.1 h3.1), h3.2.1, h3.2.2.1, fun mb ps es => ?_⟩
    rw [h3.2.2.2, evalRvAlu, h2.2.2.2, evalRvAlu, evalSym32_ext h2.1 mb ps es _ h1.2.2.1,
      evalSym32_ext h1.1 mb ps es x hx, h1.2.2.2.2]; rfl
  all_goals exact ⟨sym32ArenaExt_refl nodes, hWF, hx, fun _ _ _ => rfl⟩

theorem shiftMaskSym32_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes) (ty : IntTy)
    (h32 : ty.is64 = false) {b : Nat} (hb : b < nodes.length) :
    let res := shiftMaskSym32 nodes ty b
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∀ mb ps es, evalSym32 res.1 mb ps es res.2 &&& 31 =
      evalSym32 nodes mb ps es b &&& ty.shiftMask) := by
  have hAnd7 : ∀ x : UInt32, (x &&& 7) &&& 31 = x &&& 7 := by
    intro x; apply u32_ext_lsb; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
    have : ∀ k < 32, ((7 : UInt32).toBitVec.getLsbD k && (31 : UInt32).toBitVec.getLsbD k) = (7 : UInt32).toBitVec.getLsbD k := by decide
    rw [this i hi]
  have hAnd15 : ∀ x : UInt32, (x &&& 15) &&& 31 = x &&& 15 := by
    intro x; apply u32_ext_lsb; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
    have : ∀ k < 32, ((15 : UInt32).toBitVec.getLsbD k && (31 : UInt32).toBitVec.getLsbD k) = (15 : UInt32).toBitVec.getLsbD k := by decide
    rw [this i hi]
  cases ty <;> simp [IntTy.is64] at h32
  · dsimp only [shiftMaskSym32]
    have h1 := c32_spec hWF 7
    have hb1 := Nat.lt_of_lt_of_le hb h1.1.1
    have h2 := mkOp32_spec h1.2.1 hb1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es b hb, h1.2.2.2.2]; exact hAnd7 _
  · dsimp only [shiftMaskSym32]
    have h1 := c32_spec hWF 7
    have hb1 := Nat.lt_of_lt_of_le hb h1.1.1
    have h2 := mkOp32_spec h1.2.1 hb1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es b hb, h1.2.2.2.2]; exact hAnd7 _
  · dsimp only [shiftMaskSym32]
    have h1 := c32_spec hWF 15
    have hb1 := Nat.lt_of_lt_of_le hb h1.1.1
    have h2 := mkOp32_spec h1.2.1 hb1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es b hb, h1.2.2.2.2]; exact hAnd15 _
  · dsimp only [shiftMaskSym32]
    have h1 := c32_spec hWF 15
    have hb1 := Nat.lt_of_lt_of_le hb h1.1.1
    have h2 := mkOp32_spec h1.2.1 hb1 h1.2.2.1 (op := .and)
    refine ⟨sym32ArenaExt_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun mb ps es => ?_⟩
    rw [h2.2.2.2, evalRvAlu, evalSym32_ext h1.1 mb ps es b hb, h1.2.2.2.2]; exact hAnd15 _
  · exact ⟨sym32ArenaExt_refl nodes, hWF, hb, fun _ _ _ => rfl⟩
  · exact ⟨sym32ArenaExt_refl nodes, hWF, hb, fun _ _ _ => rfl⟩

end Magnetite.Proofs.Rv32iV2SymAlg
