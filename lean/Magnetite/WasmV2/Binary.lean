import Magnetite.WasmV2.Syntax

/-!
# WebAssembly Core 1.0 v2 Profile Binary Decoder (`Magnetite.WasmV2.Binary`)

Direct byte-level Lean 4 decoder mirroring `crates/magnetite-v2-validator/src/wasm_bin.rs`
byte-for-byte.

Accepts only sections `Type (1)`, `Function (3)`, optional `Memory (5)`, `Export (7)`,
and `Code (10)` in strictly increasing canonical order, with no duplicates, no trailing
bytes, canonical bounded LEB128 immediates, and balanced block/loop/if/else/end framing.
-/

namespace Magnetite.WasmV2.Binary

open Magnetite.WasmV2

def wasmMagic0 : UInt8 := 0x00
def wasmMagic1 : UInt8 := 0x61
def wasmMagic2 : UInt8 := 0x73
def wasmMagic3 : UInt8 := 0x6D
def wasmVersion0 : UInt8 := 0x01
def wasmVersion1 : UInt8 := 0x00
def wasmVersion2 : UInt8 := 0x00
def wasmVersion3 : UInt8 := 0x00

def wasmSectionType : UInt8 := 0x01
def wasmSectionFunction : UInt8 := 0x03
def wasmSectionMemory : UInt8 := 0x05
def wasmSectionExport : UInt8 := 0x07
def wasmSectionCode : UInt8 := 0x0A

def wasmFunctype : UInt8 := 0x60
def wasmBlocktypeEmpty : UInt8 := 0x40
def wasmValtypeI32 : UInt8 := 0x7F
def wasmValtypeI64 : UInt8 := 0x7E
def wasmLimitsMin : UInt8 := 0x00
def wasmLimitsMinMax : UInt8 := 0x01
def wasmExportFunc : UInt8 := 0x00
def wasmExportMem : UInt8 := 0x02

def opUnreachable : UInt8 := 0x00
def opBlock : UInt8 := 0x02
def opLoop : UInt8 := 0x03
def opIf : UInt8 := 0x04
def opElse : UInt8 := 0x05
def opEnd : UInt8 := 0x0B
def opBr : UInt8 := 0x0C
def opBrTable : UInt8 := 0x0E
def opReturn : UInt8 := 0x0F
def opCall : UInt8 := 0x10
def opLocalGet : UInt8 := 0x20
def opLocalSet : UInt8 := 0x21

def opI32Load : UInt8 := 0x28
def opI64Load : UInt8 := 0x29
def opI32Load8S : UInt8 := 0x2C
def opI32Load8U : UInt8 := 0x2D
def opI32Load16S : UInt8 := 0x2E
def opI32Load16U : UInt8 := 0x2F
def opI64Load8S : UInt8 := 0x30
def opI64Load8U : UInt8 := 0x31
def opI64Load16S : UInt8 := 0x32
def opI64Load16U : UInt8 := 0x33
def opI64Load32S : UInt8 := 0x34
def opI64Load32U : UInt8 := 0x35

def opI32Store : UInt8 := 0x36
def opI64Store : UInt8 := 0x37
def opI32Store8 : UInt8 := 0x3A
def opI32Store16 : UInt8 := 0x3B
def opI64Store8 : UInt8 := 0x3C
def opI64Store16 : UInt8 := 0x3D
def opI64Store32 : UInt8 := 0x3E

def opI32Const : UInt8 := 0x41
def opI64Const : UInt8 := 0x42

def opI32Eq : UInt8 := 0x46
def opI32Ne : UInt8 := 0x47
def opI32LtS : UInt8 := 0x48
def opI32LtU : UInt8 := 0x49
def opI32GtS : UInt8 := 0x4A
def opI32GtU : UInt8 := 0x4B
def opI32LeS : UInt8 := 0x4C
def opI32LeU : UInt8 := 0x4D
def opI32GeS : UInt8 := 0x4E
def opI32GeU : UInt8 := 0x4F

def opI64Eq : UInt8 := 0x51
def opI64Ne : UInt8 := 0x52
def opI64LtS : UInt8 := 0x53
def opI64LtU : UInt8 := 0x54
def opI64GtS : UInt8 := 0x55
def opI64GtU : UInt8 := 0x56
def opI64LeS : UInt8 := 0x57
def opI64LeU : UInt8 := 0x58
def opI64GeS : UInt8 := 0x59
def opI64GeU : UInt8 := 0x5A

def opI32Add : UInt8 := 0x6A
def opI32Sub : UInt8 := 0x6B
def opI32And : UInt8 := 0x71
def opI32Or : UInt8 := 0x72
def opI32Xor : UInt8 := 0x73
def opI32Shl : UInt8 := 0x74
def opI32ShrS : UInt8 := 0x75
def opI32ShrU : UInt8 := 0x76

def opI64Add : UInt8 := 0x7C
def opI64Sub : UInt8 := 0x7D
def opI64And : UInt8 := 0x83
def opI64Or : UInt8 := 0x84
def opI64Xor : UInt8 := 0x85
def opI64Shl : UInt8 := 0x86
def opI64ShrS : UInt8 := 0x87
def opI64ShrU : UInt8 := 0x88

def opI32WrapI64 : UInt8 := 0xA7
def opI64ExtendI32S : UInt8 := 0xAC
def opI64ExtendI32U : UInt8 := 0xAD

def readU8 (bytes : List UInt8) (pos end_ : Nat) : Option (UInt8 × Nat) :=
  if pos ≥ end_ then none
  else
    match bytes[pos]? with
    | none => none
    | some b => some (b, pos + 1)

theorem readU8_pos {bytes : List UInt8} {pos end_ nextPos : Nat} {b : UInt8}
    (h : readU8 bytes pos end_ = some (b, nextPos)) :
    pos < end_ ∧ nextPos = pos + 1 ∧ pos < bytes.length := by
  unfold readU8 at h
  split at h
  · cases h
  · rename_i hlt
    split at h
    · cases h
    · rename_i hget
      cases h
      have hblt : pos < bytes.length := (List.getElem?_eq_some_iff.mp hget).1
      exact ⟨by omega, rfl, hblt⟩

def decodeLebU32AtGo (bytes : List UInt8) (end_ : Nat) :
    Nat → Nat → UInt32 → UInt32 → UInt32 → Option (UInt32 × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, pos, acc, shift, step =>
      if step.toNat ≥ 5 then none
      else
        match readU8 bytes pos end_ with
        | none => none
        | some (b, nextPos) =>
            let low : UInt32 := (b &&& 0x7F).toUInt32
            if step == 4 then
              if (b &&& 0xF0) != 0 then none
              else some (acc ||| (low <<< 28), nextPos)
            else if shift.toNat ≥ 28 then none
            else
              let nextAcc := acc ||| (low <<< shift)
              if (b &&& 0x80) == 0 then
                some (nextAcc, nextPos)
              else
                decodeLebU32AtGo bytes end_ fuel nextPos nextAcc (shift + 7) (step + 1)

def decodeLebU32At (bytes : List UInt8) (pos end_ : Nat)
    (acc shift step : UInt32) : Option (UInt32 × Nat) :=
  decodeLebU32AtGo bytes end_ (5 - step.toNat) pos acc shift step

theorem decodeLebU32At_unfold (bytes : List UInt8) (pos end_ : Nat)
    (acc shift step : UInt32) :
    decodeLebU32At bytes pos end_ acc shift step =
      if step.toNat ≥ 5 then none
      else
        match readU8 bytes pos end_ with
        | none => none
        | some (b, nextPos) =>
            let low : UInt32 := (b &&& 0x7F).toUInt32
            if step == 4 then
              if (b &&& 0xF0) != 0 then none
              else some (acc ||| (low <<< 28), nextPos)
            else if shift.toNat ≥ 28 then none
            else
              let nextAcc := acc ||| (low <<< shift)
              if (b &&& 0x80) == 0 then
                some (nextAcc, nextPos)
              else
                decodeLebU32At bytes nextPos end_ nextAcc (shift + 7) (step + 1) := by
  unfold decodeLebU32At
  by_cases hge : step.toNat ≥ 5
  · have hz : 5 - step.toNat = 0 := by omega
    rw [hz]; simp only [decodeLebU32AtGo, hge, ↓reduceIte]
  · have hf : 5 - step.toNat = (5 - (step.toNat + 1)) + 1 := by omega
    rw [hf]
    simp only [decodeLebU32AtGo, hge, ↓reduceIte]
    cases readU8 bytes pos end_ with
    | none => rfl
    | some pair =>
        rcases pair with ⟨b, np⟩
        by_cases hstep : (step == 4) = true
        · simp only [hstep, ↓reduceIte]
        · simp only [hstep, Bool.false_eq_true, ↓reduceIte]
          have hne : step.toNat ≠ 4 := by
            intro heq
            have : step = 4 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
            simp [this] at hstep
          have h1 : (step + 1).toNat = step.toNat + 1 := by
            rw [UInt32.toNat_add]
            change (step.toNat + 1) % 4294967296 = step.toNat + 1
            exact Nat.mod_eq_of_lt (by omega)
          by_cases hsh : shift.toNat ≥ 28
          · simp only [hsh, ↓reduceIte]
          · simp only [hsh, ↓reduceIte]
            by_cases hb : (b &&& 0x80 == 0) = true
            · simp only [hb, ↓reduceIte]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, h1]

def decodeLebU32 (bytes : List UInt8) (start end_ : Nat) : Option (UInt32 × Nat) :=
  decodeLebU32At bytes start end_ 0 0 0

theorem decodeLebU32At_pos {bytes : List UInt8} {pos end_ nextPos : Nat}
    {acc shift step v : UInt32}
    (h : decodeLebU32At bytes pos end_ acc shift step = some (v, nextPos)) :
    pos < nextPos ∧ nextPos ≤ end_ := by
  rw [decodeLebU32At_unfold] at h
  by_cases hge : step.toNat ≥ 5
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    cases hread : readU8 bytes pos end_ with
    | none => simp [hread] at h
    | some pair =>
        rcases pair with ⟨b, np⟩
        have ⟨hpos, hnp, _⟩ := readU8_pos hread
        simp only [hread] at h
        by_cases hstep : (step == 4) = true
        · simp only [hstep, ↓reduceIte] at h
          split at h
          · cases h
          · cases h; omega
        · simp only [hstep, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hsh : shift.toNat ≥ 28
          · simp [hsh] at h
          · simp only [hsh, ↓reduceIte] at h
            by_cases hb : (b &&& 0x80 == 0) = true
            · simp only [hb, ↓reduceIte] at h
              cases h; omega
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
              have ih := decodeLebU32At_pos h
              omega
termination_by 5 - step.toNat
decreasing_by
  have _hne : step.toNat ≠ 4 := by
    intro heq
    have : step = 4 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
    simp [this] at hstep
  have h1 : (step + 1).toNat = step.toNat + 1 := by
    rw [UInt32.toNat_add]
    change (step.toNat + 1) % 4294967296 = step.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem decodeLebU32_pos {bytes : List UInt8} {start end_ nextPos : Nat} {v : UInt32}
    (h : decodeLebU32 bytes start end_ = some (v, nextPos)) :
    start < nextPos ∧ nextPos ≤ end_ :=
  decodeLebU32At_pos h

def decodeLebS32AtGo (bytes : List UInt8) (end_ : Nat) :
    Nat → Nat → UInt32 → UInt32 → UInt32 → Option (UInt32 × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, pos, acc, shift, step =>
      if step.toNat ≥ 5 then none
      else
        match readU8 bytes pos end_ with
        | none => none
        | some (b, nextPos) =>
            let low : UInt32 := (b &&& 0x7F).toUInt32
            if step == 4 then
              if (b &&& 0x80) != 0 then none
              else
                let top := b &&& 0x78
                if top != 0x00 && top != 0x78 then none
                else some (acc ||| ((b &&& 0x0F).toUInt32 <<< 28), nextPos)
            else if shift.toNat ≥ 28 then none
            else
              let nextAcc := acc ||| (low <<< shift)
              let nextShift := shift + 7
              if (b &&& 0x80) == 0 then
                let signedAcc :=
                  if (b &&& 0x40) != 0 && nextShift.toNat < 32 then
                    nextAcc ||| ((0xFFFFFFFF : UInt32) <<< nextShift)
                  else
                    nextAcc
                some (signedAcc, nextPos)
              else
                decodeLebS32AtGo bytes end_ fuel nextPos nextAcc nextShift (step + 1)

def decodeLebS32At (bytes : List UInt8) (pos end_ : Nat)
    (acc shift step : UInt32) : Option (UInt32 × Nat) :=
  decodeLebS32AtGo bytes end_ (5 - step.toNat) pos acc shift step

theorem decodeLebS32At_unfold (bytes : List UInt8) (pos end_ : Nat)
    (acc shift step : UInt32) :
    decodeLebS32At bytes pos end_ acc shift step =
      if step.toNat ≥ 5 then none
      else
        match readU8 bytes pos end_ with
        | none => none
        | some (b, nextPos) =>
            let low : UInt32 := (b &&& 0x7F).toUInt32
            if step == 4 then
              if (b &&& 0x80) != 0 then none
              else
                let top := b &&& 0x78
                if top != 0x00 && top != 0x78 then none
                else some (acc ||| ((b &&& 0x0F).toUInt32 <<< 28), nextPos)
            else if shift.toNat ≥ 28 then none
            else
              let nextAcc := acc ||| (low <<< shift)
              let nextShift := shift + 7
              if (b &&& 0x80) == 0 then
                let signedAcc :=
                  if (b &&& 0x40) != 0 && nextShift.toNat < 32 then
                    nextAcc ||| ((0xFFFFFFFF : UInt32) <<< nextShift)
                  else
                    nextAcc
                some (signedAcc, nextPos)
              else
                decodeLebS32At bytes nextPos end_ nextAcc nextShift (step + 1) := by
  unfold decodeLebS32At
  by_cases hge : step.toNat ≥ 5
  · have hz : 5 - step.toNat = 0 := by omega
    rw [hz]; simp only [decodeLebS32AtGo, hge, ↓reduceIte]
  · have hf : 5 - step.toNat = (5 - (step.toNat + 1)) + 1 := by omega
    rw [hf]
    simp only [decodeLebS32AtGo, hge, ↓reduceIte]
    cases readU8 bytes pos end_ with
    | none => rfl
    | some pair =>
        rcases pair with ⟨b, np⟩
        by_cases hstep : (step == 4) = true
        · simp only [hstep, ↓reduceIte]
        · simp only [hstep, Bool.false_eq_true, ↓reduceIte]
          have hne : step.toNat ≠ 4 := by
            intro heq
            have : step = 4 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
            simp [this] at hstep
          have h1 : (step + 1).toNat = step.toNat + 1 := by
            rw [UInt32.toNat_add]
            change (step.toNat + 1) % 4294967296 = step.toNat + 1
            exact Nat.mod_eq_of_lt (by omega)
          by_cases hsh : shift.toNat ≥ 28
          · simp only [hsh, ↓reduceIte]
          · simp only [hsh, ↓reduceIte]
            by_cases hb : (b &&& 0x80 == 0) = true
            · simp only [hb, ↓reduceIte]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, h1]

def decodeLebS32 (bytes : List UInt8) (start end_ : Nat) : Option (UInt32 × Nat) :=
  decodeLebS32At bytes start end_ 0 0 0

theorem decodeLebS32At_pos {bytes : List UInt8} {pos end_ nextPos : Nat}
    {acc shift step v : UInt32}
    (h : decodeLebS32At bytes pos end_ acc shift step = some (v, nextPos)) :
    pos < nextPos ∧ nextPos ≤ end_ := by
  rw [decodeLebS32At_unfold] at h
  by_cases hge : step.toNat ≥ 5
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    cases hread : readU8 bytes pos end_ with
    | none => simp [hread] at h
    | some pair =>
        rcases pair with ⟨b, np⟩
        have ⟨hpos, hnp, _⟩ := readU8_pos hread
        simp only [hread] at h
        by_cases hstep : (step == 4) = true
        · simp only [hstep, ↓reduceIte] at h
          by_cases hcont : (b &&& 0x80 != 0) = true
          · simp [hcont] at h
          · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · cases h; omega
        · simp only [hstep, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hsh : shift.toNat ≥ 28
          · simp [hsh] at h
          · simp only [hsh, ↓reduceIte] at h
            by_cases hb : (b &&& 0x80 == 0) = true
            · simp only [hb, ↓reduceIte] at h
              cases h; omega
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
              have ih := decodeLebS32At_pos h
              omega
termination_by 5 - step.toNat
decreasing_by
  have _hne : step.toNat ≠ 4 := by
    intro heq
    have : step = 4 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
    simp [this] at hstep
  have h1 : (step + 1).toNat = step.toNat + 1 := by
    rw [UInt32.toNat_add]
    change (step.toNat + 1) % 4294967296 = step.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem decodeLebS32_pos {bytes : List UInt8} {start end_ nextPos : Nat} {v : UInt32}
    (h : decodeLebS32 bytes start end_ = some (v, nextPos)) :
    start < nextPos ∧ nextPos ≤ end_ :=
  decodeLebS32At_pos h

def decodeLebS64AtGo (bytes : List UInt8) (end_ : Nat) :
    Nat → Nat → UInt64 → UInt32 → UInt32 → Option (UInt64 × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, pos, acc, shift, step =>
      if step.toNat ≥ 10 then none
      else
        match readU8 bytes pos end_ with
        | none => none
        | some (b, nextPos) =>
            let low : UInt64 := (b &&& 0x7F).toUInt64
            if step == 9 then
              if b != 0x00 && b != 0x7F then none
              else some (acc ||| ((b &&& 0x01).toUInt64 <<< 63), nextPos)
            else if shift.toNat ≥ 63 then none
            else
              let nextAcc := acc ||| (low <<< shift.toUInt64)
              let nextShift := shift + 7
              if (b &&& 0x80) == 0 then
                let signedAcc :=
                  if (b &&& 0x40) != 0 && nextShift.toNat < 64 then
                    nextAcc ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< nextShift.toUInt64)
                  else
                    nextAcc
                some (signedAcc, nextPos)
              else
                decodeLebS64AtGo bytes end_ fuel nextPos nextAcc nextShift (step + 1)

def decodeLebS64At (bytes : List UInt8) (pos end_ : Nat)
    (acc : UInt64) (shift step : UInt32) : Option (UInt64 × Nat) :=
  decodeLebS64AtGo bytes end_ (10 - step.toNat) pos acc shift step

theorem decodeLebS64At_unfold (bytes : List UInt8) (pos end_ : Nat)
    (acc : UInt64) (shift step : UInt32) :
    decodeLebS64At bytes pos end_ acc shift step =
      if step.toNat ≥ 10 then none
      else
        match readU8 bytes pos end_ with
        | none => none
        | some (b, nextPos) =>
            let low : UInt64 := (b &&& 0x7F).toUInt64
            if step == 9 then
              if b != 0x00 && b != 0x7F then none
              else some (acc ||| ((b &&& 0x01).toUInt64 <<< 63), nextPos)
            else if shift.toNat ≥ 63 then none
            else
              let nextAcc := acc ||| (low <<< shift.toUInt64)
              let nextShift := shift + 7
              if (b &&& 0x80) == 0 then
                let signedAcc :=
                  if (b &&& 0x40) != 0 && nextShift.toNat < 64 then
                    nextAcc ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< nextShift.toUInt64)
                  else
                    nextAcc
                some (signedAcc, nextPos)
              else
                decodeLebS64At bytes nextPos end_ nextAcc nextShift (step + 1) := by
  unfold decodeLebS64At
  by_cases hge : step.toNat ≥ 10
  · have hz : 10 - step.toNat = 0 := by omega
    rw [hz]; simp only [decodeLebS64AtGo, hge, ↓reduceIte]
  · have hf : 10 - step.toNat = (10 - (step.toNat + 1)) + 1 := by omega
    rw [hf]
    simp only [decodeLebS64AtGo, hge, ↓reduceIte]
    cases readU8 bytes pos end_ with
    | none => rfl
    | some pair =>
        rcases pair with ⟨b, np⟩
        by_cases hstep : (step == 9) = true
        · simp only [hstep, ↓reduceIte]
        · simp only [hstep, Bool.false_eq_true, ↓reduceIte]
          have hne : step.toNat ≠ 9 := by
            intro heq
            have : step = 9 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
            simp [this] at hstep
          have h1 : (step + 1).toNat = step.toNat + 1 := by
            rw [UInt32.toNat_add]
            change (step.toNat + 1) % 4294967296 = step.toNat + 1
            exact Nat.mod_eq_of_lt (by omega)
          by_cases hsh : shift.toNat ≥ 63
          · simp only [hsh, ↓reduceIte]
          · simp only [hsh, ↓reduceIte]
            by_cases hb : (b &&& 0x80 == 0) = true
            · simp only [hb, ↓reduceIte]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, h1]

def decodeLebS64 (bytes : List UInt8) (start end_ : Nat) : Option (UInt64 × Nat) :=
  decodeLebS64At bytes start end_ 0 0 0

theorem decodeLebS64At_pos {bytes : List UInt8} {pos end_ nextPos : Nat}
    {acc v : UInt64} {shift step : UInt32}
    (h : decodeLebS64At bytes pos end_ acc shift step = some (v, nextPos)) :
    pos < nextPos ∧ nextPos ≤ end_ := by
  rw [decodeLebS64At_unfold] at h
  by_cases hge : step.toNat ≥ 10
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    cases hread : readU8 bytes pos end_ with
    | none => simp [hread] at h
    | some pair =>
        rcases pair with ⟨b, np⟩
        have ⟨hpos, hnp, _⟩ := readU8_pos hread
        simp only [hread] at h
        by_cases hstep : (step == 9) = true
        · simp only [hstep, ↓reduceIte] at h
          split at h
          · cases h
          · cases h; omega
        · simp only [hstep, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hsh : shift.toNat ≥ 63
          · simp [hsh] at h
          · simp only [hsh, ↓reduceIte] at h
            by_cases hb : (b &&& 0x80 == 0) = true
            · simp only [hb, ↓reduceIte] at h
              cases h; omega
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
              have ih := decodeLebS64At_pos h
              omega
termination_by 10 - step.toNat
decreasing_by
  have _hne : step.toNat ≠ 9 := by
    intro heq
    have : step = 9 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
    simp [this] at hstep
  have h1 : (step + 1).toNat = step.toNat + 1 := by
    rw [UInt32.toNat_add]
    change (step.toNat + 1) % 4294967296 = step.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem decodeLebS64_pos {bytes : List UInt8} {start end_ nextPos : Nat} {v : UInt64}
    (h : decodeLebS64 bytes start end_ = some (v, nextPos)) :
    start < nextPos ∧ nextPos ≤ end_ :=
  decodeLebS64At_pos h

def decodeValType (b : UInt8) : Option ValType :=
  if b == wasmValtypeI32 then some .i32
  else if b == wasmValtypeI64 then some .i64
  else none

def decodeBlockType (b : UInt8) : Option BlockType :=
  if b == wasmBlocktypeEmpty then some .empty
  else
    match decodeValType b with
    | some vt => some (.val vt)
    | none => none

def decodeMemArg (bytes : List UInt8) (pos end_ : Nat) : Option (MemArg × Nat) :=
  match decodeLebU32 bytes pos end_ with
  | none => none
  | some (align, pos1) =>
      match decodeLebU32 bytes pos1 end_ with
      | none => none
      | some (offset, pos2) => some ({ align := align, offset := offset }, pos2)

theorem decodeMemArg_pos {bytes : List UInt8} {pos end_ nextPos : Nat} {m : MemArg}
    (h : decodeMemArg bytes pos end_ = some (m, nextPos)) :
    pos < nextPos ∧ nextPos ≤ end_ := by
  unfold decodeMemArg at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      cases h
      have ⟨a1, b1⟩ := decodeLebU32_pos h1
      have ⟨a2, b2⟩ := decodeLebU32_pos h2
      omega

def decodeValTypeVecAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List ValType) :
    Option (List ValType × Nat) :=
  match rem with
  | 0 => some (out, pos)
  | rem' + 1 =>
      match readU8 bytes pos end_ with
      | none => none
      | some (b, nextPos) =>
          match decodeValType b with
          | none => none
          | some vt => decodeValTypeVecAt bytes nextPos end_ rem' (out ++ [vt])

def decodeValTypeVec (bytes : List UInt8) (start end_ : Nat) : Option (List ValType × Nat) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (count, pos) => decodeValTypeVecAt bytes pos end_ count.toNat []

def decodeTypeSectionAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List FuncType) :
    Option (List FuncType) :=
  match rem with
  | 0 => if pos == end_ then some out else none
  | rem' + 1 =>
      match readU8 bytes pos end_ with
      | none => none
      | some (tag, pos1) =>
          if tag != wasmFunctype then none
          else
            match decodeValTypeVec bytes pos1 end_ with
            | none => none
            | some (params, pos2) =>
                match decodeValTypeVec bytes pos2 end_ with
                | none => none
                | some (results, pos3) =>
                    decodeTypeSectionAt bytes pos3 end_ rem' (out ++ [{ params := params, results := results }])

def decodeTypeSection (bytes : List UInt8) (start end_ : Nat) : Option (List FuncType) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (count, pos) => decodeTypeSectionAt bytes pos end_ count.toNat []

def decodeU32VecAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List UInt32) :
    Option (List UInt32 × Nat) :=
  match rem with
  | 0 => some (out, pos)
  | rem' + 1 =>
      match decodeLebU32 bytes pos end_ with
      | none => none
      | some (v, nextPos) => decodeU32VecAt bytes nextPos end_ rem' (out ++ [v])

theorem decodeU32VecAt_pos {bytes : List UInt8} {pos end_ rem nextPos : Nat}
    {out res : List UInt32}
    (h : decodeU32VecAt bytes pos end_ rem out = some (res, nextPos)) :
    pos ≤ nextPos ∧ (pos ≤ end_ → nextPos ≤ end_) := by
  induction rem generalizing pos out with
  | zero =>
      cases h
      exact ⟨Nat.le_refl _, id⟩
  | succ rem' ih =>
      unfold decodeU32VecAt at h
      split at h
      · cases h
      · rename_i hleb
        have ⟨h1, h2⟩ := decodeLebU32_pos hleb
        have ⟨h3, h4⟩ := ih h
        exact ⟨by omega, fun _ => h4 h2⟩

def decodeFuncSection (bytes : List UInt8) (start end_ : Nat) : Option (List UInt32) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (count, pos) =>
      match decodeU32VecAt bytes pos end_ count.toNat [] with
      | none => none
      | some (funcs, endPos) => if endPos == end_ then some funcs else none

def decodeMemorySectionAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List MemLimits) :
    Option (List MemLimits) :=
  match rem with
  | 0 => if pos == end_ then some out else none
  | rem' + 1 =>
      match readU8 bytes pos end_ with
      | none => none
      | some (tag, pos1) =>
          if tag == wasmLimitsMin then
            match decodeLebU32 bytes pos1 end_ with
            | none => none
            | some (min, pos2) =>
                decodeMemorySectionAt bytes pos2 end_ rem' (out ++ [{ min := min, max := none }])
          else if tag == wasmLimitsMinMax then
            match decodeLebU32 bytes pos1 end_ with
            | none => none
            | some (min, pos2) =>
                match decodeLebU32 bytes pos2 end_ with
                | none => none
                | some (max, pos3) =>
                    if max < min then none
                    else
                      decodeMemorySectionAt bytes pos3 end_ rem' (out ++ [{ min := min, max := some max }])
          else none

def decodeMemorySection (bytes : List UInt8) (start end_ : Nat) : Option (List MemLimits) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (count, pos) => decodeMemorySectionAt bytes pos end_ count.toNat []

def decodeBytesAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List UInt8) :
    Option (List UInt8 × Nat) :=
  match rem with
  | 0 => some (out, pos)
  | rem' + 1 =>
      match readU8 bytes pos end_ with
      | none => none
      | some (b, nextPos) => decodeBytesAt bytes nextPos end_ rem' (out ++ [b])

def decodeName (bytes : List UInt8) (start end_ : Nat) : Option (List UInt8 × Nat) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (len, pos) =>
      let lenN := len.toNat
      if pos > end_ || lenN > end_ - pos then none
      else decodeBytesAt bytes pos end_ lenN []

def decodeExportSectionAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List Export) :
    Option (List Export) :=
  match rem with
  | 0 => if pos == end_ then some out else none
  | rem' + 1 =>
      match decodeName bytes pos end_ with
      | none => none
      | some (name, pos1) =>
          match readU8 bytes pos1 end_ with
          | none => none
          | some (kind, pos2) =>
              match decodeLebU32 bytes pos2 end_ with
              | none => none
              | some (idx, pos3) =>
                  let descOpt :=
                    if kind == wasmExportFunc then some (ExportDesc.func idx)
                    else if kind == wasmExportMem then some (ExportDesc.mem idx)
                    else none
                  match descOpt with
                  | none => none
                  | some desc =>
                      decodeExportSectionAt bytes pos3 end_ rem' (out ++ [{ name := name, desc := desc }])

def decodeExportSection (bytes : List UInt8) (start end_ : Nat) : Option (List Export) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (count, pos) => decodeExportSectionAt bytes pos end_ count.toNat []

def decodeMemInstr (op : UInt8) (bytes : List UInt8) (pos1 end_ : Nat) : Option (Instr × Nat) :=
  match decodeMemArg bytes pos1 end_ with
  | none => none
  | some (m, p) =>
      let instrOpt :=
        if op == opI32Load then some (Instr.i32Load m)
        else if op == opI64Load then some (Instr.i64Load m)
        else if op == opI32Load8S then some (Instr.i32Load8S m)
        else if op == opI32Load8U then some (Instr.i32Load8U m)
        else if op == opI32Load16S then some (Instr.i32Load16S m)
        else if op == opI32Load16U then some (Instr.i32Load16U m)
        else if op == opI64Load8S then some (Instr.i64Load8S m)
        else if op == opI64Load8U then some (Instr.i64Load8U m)
        else if op == opI64Load16S then some (Instr.i64Load16S m)
        else if op == opI64Load16U then some (Instr.i64Load16U m)
        else if op == opI64Load32S then some (Instr.i64Load32S m)
        else if op == opI64Load32U then some (Instr.i64Load32U m)
        else if op == opI32Store then some (Instr.i32Store m)
        else if op == opI64Store then some (Instr.i64Store m)
        else if op == opI32Store8 then some (Instr.i32Store8 m)
        else if op == opI32Store16 then some (Instr.i32Store16 m)
        else if op == opI64Store8 then some (Instr.i64Store8 m)
        else if op == opI64Store16 then some (Instr.i64Store16 m)
        else if op == opI64Store32 then some (Instr.i64Store32 m)
        else none
      match instrOpt with
      | none => none
      | some instr => some (instr, p)

theorem decodeMemInstr_pos {op : UInt8} {bytes : List UInt8} {pos1 end_ nextPos : Nat} {instr : Instr}
    (h : decodeMemInstr op bytes pos1 end_ = some (instr, nextPos)) :
    pos1 < nextPos ∧ nextPos ≤ end_ := by
  unfold decodeMemInstr at h
  cases hm : decodeMemArg bytes pos1 end_ with
  | none => simp [hm] at h
  | some pair =>
      rcases pair with ⟨m, p⟩
      have hp := decodeMemArg_pos hm
      simp only [hm] at h
      split at h
      · cases h
      · cases h; exact hp

def decodeSimpleOp (op : UInt8) : Option Instr :=
  if op ≤ opI32GeU then
    if op == opI32Eq then some .i32Eq
    else if op == opI32Ne then some .i32Ne
    else if op == opI32LtS then some .i32LtS
    else if op == opI32LtU then some .i32LtU
    else if op == opI32GtS then some .i32GtS
    else if op == opI32GtU then some .i32GtU
    else if op == opI32LeS then some .i32LeS
    else if op == opI32LeU then some .i32LeU
    else if op == opI32GeS then some .i32GeS
    else if op == opI32GeU then some .i32GeU
    else none
  else if op ≤ opI64GeU then
    if op == opI64Eq then some .i64Eq
    else if op == opI64Ne then some .i64Ne
    else if op == opI64LtS then some .i64LtS
    else if op == opI64LtU then some .i64LtU
    else if op == opI64GtS then some .i64GtS
    else if op == opI64GtU then some .i64GtU
    else if op == opI64LeS then some .i64LeS
    else if op == opI64LeU then some .i64LeU
    else if op == opI64GeS then some .i64GeS
    else if op == opI64GeU then some .i64GeU
    else none
  else if op ≤ opI32ShrU then
    if op == opI32Add then some .i32Add
    else if op == opI32Sub then some .i32Sub
    else if op == opI32And then some .i32And
    else if op == opI32Or then some .i32Or
    else if op == opI32Xor then some .i32Xor
    else if op == opI32Shl then some .i32Shl
    else if op == opI32ShrS then some .i32ShrS
    else if op == opI32ShrU then some .i32ShrU
    else none
  else
    if op == opI64Add then some .i64Add
    else if op == opI64Sub then some .i64Sub
    else if op == opI64And then some .i64And
    else if op == opI64Or then some .i64Or
    else if op == opI64Xor then some .i64Xor
    else if op == opI64Shl then some .i64Shl
    else if op == opI64ShrS then some .i64ShrS
    else if op == opI64ShrU then some .i64ShrU
    else if op == opI32WrapI64 then some .i32WrapI64
    else if op == opI64ExtendI32S then some .i64ExtendI32S
    else if op == opI64ExtendI32U then some .i64ExtendI32U
    else none

def decodeCtrlOrVar (op : UInt8) (bytes : List UInt8) (pos1 end_ : Nat) : Option (Instr × Nat) :=
  if op == opUnreachable then some (.unreachable, pos1)
  else if op == opBlock then
    match readU8 bytes pos1 end_ with
    | none => none
    | some (btByte, pos2) =>
        match decodeBlockType btByte with
        | none => none
        | some bt => some (.block bt, pos2)
  else if op == opLoop then
    match readU8 bytes pos1 end_ with
    | none => none
    | some (btByte, pos2) =>
        match decodeBlockType btByte with
        | none => none
        | some bt => some (.loop bt, pos2)
  else if op == opIf then
    match readU8 bytes pos1 end_ with
    | none => none
    | some (btByte, pos2) =>
        match decodeBlockType btByte with
        | none => none
        | some bt => some (.if_ bt, pos2)
  else if op == opElse then some (.else_, pos1)
  else if op == opEnd then some (.end, pos1)
  else if op == opBr then
    match decodeLebU32 bytes pos1 end_ with
    | none => none
    | some (lbl, pos2) => some (.br lbl, pos2)
  else if op == opBrTable then
    match decodeLebU32 bytes pos1 end_ with
    | none => none
    | some (count, pos2) =>
        match decodeU32VecAt bytes pos2 end_ count.toNat [] with
        | none => none
        | some (labels, pos3) =>
            match decodeLebU32 bytes pos3 end_ with
            | none => none
            | some (defaultLabel, posEnd) =>
                some (.brTable labels defaultLabel, posEnd)
  else if op == opReturn then some (.ret, pos1)
  else if op == opCall then
    match decodeLebU32 bytes pos1 end_ with
    | none => none
    | some (fidx, pos2) => some (.call fidx, pos2)
  else if op == opLocalGet then
    match decodeLebU32 bytes pos1 end_ with
    | none => none
    | some (lidx, pos2) => some (.localGet lidx, pos2)
  else if op == opLocalSet then
    match decodeLebU32 bytes pos1 end_ with
    | none => none
    | some (lidx, pos2) => some (.localSet lidx, pos2)
  else none

theorem decodeCtrlOrVar_pos {op : UInt8} {bytes : List UInt8} {pos1 end_ nextPos : Nat}
    {instr : Instr} (hpos1 : pos1 ≤ end_)
    (h : decodeCtrlOrVar op bytes pos1 end_ = some (instr, nextPos)) :
    pos1 ≤ nextPos ∧ nextPos ≤ end_ := by
  unfold decodeCtrlOrVar at h
  by_cases h0 : (op == opUnreachable) = true
  · simp [h0] at h; omega
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (op == opBlock) = true
  · simp only [h1, ↓reduceIte] at h
    cases hr : readU8 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨btByte, pos2⟩
        have := readU8_pos hr
        simp only [hr] at h
        cases hbt : decodeBlockType btByte with
        | none => simp [hbt] at h
        | some bt => simp only [hbt] at h; cases h; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (op == opLoop) = true
  · simp only [h2, ↓reduceIte] at h
    cases hr : readU8 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨btByte, pos2⟩
        have := readU8_pos hr
        simp only [hr] at h
        cases hbt : decodeBlockType btByte with
        | none => simp [hbt] at h
        | some bt => simp only [hbt] at h; cases h; omega
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (op == opIf) = true
  · simp only [h3, ↓reduceIte] at h
    cases hr : readU8 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨btByte, pos2⟩
        have := readU8_pos hr
        simp only [hr] at h
        cases hbt : decodeBlockType btByte with
        | none => simp [hbt] at h
        | some bt => simp only [hbt] at h; cases h; omega
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (op == opElse) = true
  · simp [h4] at h; omega
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (op == opEnd) = true
  · simp [h5] at h; omega
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (op == opBr) = true
  · simp only [h6, ↓reduceIte] at h
    cases hr : decodeLebU32 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨lbl, pos2⟩
        have := decodeLebU32_pos hr
        simp only [hr] at h; cases h; omega
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : (op == opBrTable) = true
  · simp only [h7, ↓reduceIte] at h
    cases hr1 : decodeLebU32 bytes pos1 end_ with
    | none => simp [hr1] at h
    | some p1 =>
        rcases p1 with ⟨count, pos2⟩
        have ⟨a1, b1⟩ := decodeLebU32_pos hr1
        simp only [hr1] at h
        cases hr2 : decodeU32VecAt bytes pos2 end_ count.toNat [] with
        | none => simp [hr2] at h
        | some p2 =>
            rcases p2 with ⟨labels, pos3⟩
            have ⟨a2, b2⟩ := decodeU32VecAt_pos hr2
            have hb2 := b2 (by omega)
            simp only [hr2] at h
            cases hr3 : decodeLebU32 bytes pos3 end_ with
            | none => simp [hr3] at h
            | some p3 =>
                rcases p3 with ⟨defaultLabel, posEnd⟩
                have ⟨a3, b3⟩ := decodeLebU32_pos hr3
                simp only [hr3] at h; cases h; omega
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : (op == opReturn) = true
  · simp [h8] at h; omega
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h9 : (op == opCall) = true
  · simp only [h9, ↓reduceIte] at h
    cases hr : decodeLebU32 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨fidx, pos2⟩
        have := decodeLebU32_pos hr
        simp only [hr] at h; cases h; omega
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h10 : (op == opLocalGet) = true
  · simp only [h10, ↓reduceIte] at h
    cases hr : decodeLebU32 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨lidx, pos2⟩
        have := decodeLebU32_pos hr
        simp only [hr] at h; cases h; omega
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h11 : (op == opLocalSet) = true
  · simp only [h11, ↓reduceIte] at h
    cases hr : decodeLebU32 bytes pos1 end_ with
    | none => simp [hr] at h
    | some pair =>
        rcases pair with ⟨lidx, pos2⟩
        have := decodeLebU32_pos hr
        simp only [hr] at h; cases h; omega
  simp [h11] at h

def decodeOneInstr (bytes : List UInt8) (pos end_ : Nat) : Option (Instr × Nat) :=
  match readU8 bytes pos end_ with
  | none => none
  | some (op, pos1) =>
      if op ≤ opLocalSet then
        decodeCtrlOrVar op bytes pos1 end_
      else if op ≥ opI32Load && op ≤ opI64Store32 then
        decodeMemInstr op bytes pos1 end_
      else if op == opI32Const then
        match decodeLebS32 bytes pos1 end_ with
        | none => none
        | some (v, p) => some (.i32Const v, p)
      else if op == opI64Const then
        match decodeLebS64 bytes pos1 end_ with
        | none => none
        | some (v, p) => some (.i64Const v, p)
      else
        match decodeSimpleOp op with
        | none => none
        | some instr => some (instr, pos1)

theorem decodeOneInstr_pos {bytes : List UInt8} {pos end_ nextPos : Nat} {instr : Instr}
    (h : decodeOneInstr bytes pos end_ = some (instr, nextPos)) :
    pos < nextPos ∧ nextPos ≤ end_ := by
  unfold decodeOneInstr at h
  split at h
  · cases h
  · rename_i hread
    have ⟨hpos, hnp, _⟩ := readU8_pos hread
    split at h
    · have ⟨a, b⟩ := decodeCtrlOrVar_pos (by omega) h; omega
    · split at h
      · have ⟨a, b⟩ := decodeMemInstr_pos h; omega
      · split at h
        · split at h
          · cases h
          · rename_i hl
            have ⟨a, b⟩ := decodeLebS32_pos hl
            cases h; omega
        · split at h
          · split at h
            · cases h
            · rename_i hl
              have ⟨a, b⟩ := decodeLebS64_pos hl
              cases h; omega
          · split at h
            · cases h
            · cases h; omega

def decodeLocalGroupsAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List LocalGroup) :
    Option (List LocalGroup × Nat) :=
  match rem with
  | 0 => some (out, pos)
  | rem' + 1 =>
      match decodeLebU32 bytes pos end_ with
      | none => none
      | some (cnt, p1) =>
          match readU8 bytes p1 end_ with
          | none => none
          | some (tyByte, p2) =>
              match decodeValType tyByte with
              | none => none
              | some ty =>
                  decodeLocalGroupsAt bytes p2 end_ rem' (out ++ [{ count := cnt, ty := ty }])

def decodeBodyInstrsAtGo (bytes : List UInt8) (end_ : Nat) :
    Nat → Nat → UInt32 → List Instr → Option (List Instr × Nat)
  | 0, pos, depth, out =>
      if depth == 0 then some (out, pos) else none
  | fuel + 1, pos, depth, out =>
      if depth == 0 then some (out, pos)
      else
        match decodeOneInstr bytes pos end_ with
        | none => none
        | some (instr, nextPos) =>
            let nextDepthOpt :=
              match instr with
              | .block _ | .loop _ | .if_ _ =>
                  if depth == 0xFFFFFFFF then none else some (depth + 1)
              | .else_ =>
                  if depth.toNat < 2 then none else some depth
              | .end => some (depth - 1)
              | _ => some depth
            match nextDepthOpt with
            | none => none
            | some nextDepth =>
                decodeBodyInstrsAtGo bytes end_ fuel nextPos nextDepth (out ++ [instr])

private theorem decodeBodyInstrsAtGo_fuel_irrel (bytes : List UInt8) (end_ : Nat) :
    ∀ f1 f2 pos depth out,
      end_ - pos ≤ f1 →
      end_ - pos ≤ f2 →
      decodeBodyInstrsAtGo bytes end_ f1 pos depth out =
        decodeBodyInstrsAtGo bytes end_ f2 pos depth out
  | f1, f2, pos, depth, out, h1, h2 => by
      by_cases hd : (depth == 0) = true
      · cases f1 <;> cases f2 <;> simp [decodeBodyInstrsAtGo, hd]
      · cases hdec : decodeOneInstr bytes pos end_ with
        | none =>
            cases f1 <;> cases f2 <;> simp [decodeBodyInstrsAtGo, hd, hdec]
        | some pair =>
            rcases pair with ⟨instr, nextPos⟩
            have ⟨hpos, _⟩ := decodeOneInstr_pos hdec
            obtain ⟨f1', rfl⟩ : ∃ f1', f1 = f1' + 1 := ⟨f1 - 1, by omega⟩
            obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
            simp only [decodeBodyInstrsAtGo, hd, Bool.false_eq_true, ↓reduceIte, hdec]
            split
            · rfl
            · exact decodeBodyInstrsAtGo_fuel_irrel bytes end_ f1' f2' nextPos _ _
                (by omega) (by omega)

def decodeBodyInstrsAt (bytes : List UInt8) (pos end_ : Nat) (depth : UInt32) (out : List Instr) :
    Option (List Instr × Nat) :=
  decodeBodyInstrsAtGo bytes end_ (end_ - pos) pos depth out

theorem decodeBodyInstrsAt_unfold (bytes : List UInt8) (pos end_ : Nat)
    (depth : UInt32) (out : List Instr) :
    decodeBodyInstrsAt bytes pos end_ depth out =
      if depth == 0 then some (out, pos)
      else
        match decodeOneInstr bytes pos end_ with
        | none => none
        | some (instr, nextPos) =>
            let nextDepthOpt :=
              match instr with
              | .block _ | .loop _ | .if_ _ =>
                  if depth == 0xFFFFFFFF then none else some (depth + 1)
              | .else_ =>
                  if depth.toNat < 2 then none else some depth
              | .end => some (depth - 1)
              | _ => some depth
            match nextDepthOpt with
            | none => none
            | some nextDepth =>
                decodeBodyInstrsAt bytes nextPos end_ nextDepth (out ++ [instr]) := by
  unfold decodeBodyInstrsAt
  by_cases hd : (depth == 0) = true
  · cases h : end_ - pos <;> simp [decodeBodyInstrsAtGo, hd]
  · cases hdec : decodeOneInstr bytes pos end_ with
    | none =>
        cases h : end_ - pos <;> simp [decodeBodyInstrsAtGo, hd, hdec]
    | some pair =>
        rcases pair with ⟨instr, nextPos⟩
        have ⟨hpos, _⟩ := decodeOneInstr_pos hdec
        obtain ⟨f, hf⟩ : ∃ f, end_ - pos = f + 1 := ⟨end_ - pos - 1, by omega⟩
        rw [hf]
        simp only [decodeBodyInstrsAtGo, hd, Bool.false_eq_true, ↓reduceIte, hdec]
        split
        · rfl
        · exact decodeBodyInstrsAtGo_fuel_irrel bytes end_ f (end_ - nextPos) nextPos _ _
            (by omega) (Nat.le_refl _)

def decodeCodeBody (bytes : List UInt8) (start end_ : Nat) : Option CodeBody :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (groupCount, pos1) =>
      match decodeLocalGroupsAt bytes pos1 end_ groupCount.toNat [] with
      | none => none
      | some (localGroups, pos2) =>
          match decodeBodyInstrsAt bytes pos2 end_ 1 [] with
          | none => none
          | some (body, pos3) =>
              if pos3 == end_ then some { localGroups := localGroups, body := body } else none

def decodeCodeSectionAt (bytes : List UInt8) (pos end_ rem : Nat) (out : List CodeBody) :
    Option (List CodeBody) :=
  match rem with
  | 0 => if pos == end_ then some out else none
  | rem' + 1 =>
      match decodeLebU32 bytes pos end_ with
      | none => none
      | some (bodySize, bodyStart) =>
          let bs := bodySize.toNat
          if bodyStart > end_ || bs > end_ - bodyStart then none
          else
            let bodyEnd := bodyStart + bs
            match decodeCodeBody bytes bodyStart bodyEnd with
            | none => none
            | some cb => decodeCodeSectionAt bytes bodyEnd end_ rem' (out ++ [cb])

def decodeCodeSection (bytes : List UInt8) (start end_ : Nat) : Option (List CodeBody) :=
  match decodeLebU32 bytes start end_ with
  | none => none
  | some (count, pos) => decodeCodeSectionAt bytes pos end_ count.toNat []

structure SectionAcc where
  prevSec : UInt8
  seenType : Bool
  seenFunc : Bool
  seenMem : Bool
  seenExport : Bool
  seenCode : Bool
  types : List FuncType
  funcs : List UInt32
  memories : List MemLimits
  exports : List Export
  codes : List CodeBody

def applyOneSection (bytes : List UInt8) (secId : UInt8) (secStart secEnd : Nat) (acc : SectionAcc) :
    Option SectionAcc :=
  if secId ≤ acc.prevSec then none
  else
    let acc := { acc with prevSec := secId }
    if secId == wasmSectionType then
      if acc.seenType then none
      else
        match decodeTypeSection bytes secStart secEnd with
        | none => none
        | some v => some { acc with seenType := true, types := v }
    else if secId == wasmSectionFunction then
      if acc.seenFunc then none
      else
        match decodeFuncSection bytes secStart secEnd with
        | none => none
        | some v => some { acc with seenFunc := true, funcs := v }
    else if secId == wasmSectionMemory then
      if acc.seenMem then none
      else
        match decodeMemorySection bytes secStart secEnd with
        | none => none
        | some v => some { acc with seenMem := true, memories := v }
    else if secId == wasmSectionExport then
      if acc.seenExport then none
      else
        match decodeExportSection bytes secStart secEnd with
        | none => none
        | some v => some { acc with seenExport := true, exports := v }
    else if secId == wasmSectionCode then
      if acc.seenCode then none
      else
        match decodeCodeSection bytes secStart secEnd with
        | none => none
        | some v => some { acc with seenCode := true, codes := v }
    else none

def decodeSectionsAtGo (bytes : List UInt8) (total : Nat) :
    Nat → Nat → SectionAcc → Option Module
  | 0, _, acc =>
      if !acc.seenType || !acc.seenFunc || !acc.seenExport || !acc.seenCode then none
      else
        some {
          types := acc.types
          funcs := acc.funcs
          memories := acc.memories
          exports := acc.exports
          codes := acc.codes
        }
  | fuel + 1, pos, acc =>
      if pos ≥ total then
        if !acc.seenType || !acc.seenFunc || !acc.seenExport || !acc.seenCode then none
        else
          some {
            types := acc.types
            funcs := acc.funcs
            memories := acc.memories
            exports := acc.exports
            codes := acc.codes
          }
      else
        match readU8 bytes pos total with
        | none => none
        | some (secId, pos1) =>
            match decodeLebU32 bytes pos1 total with
            | none => none
            | some (secSize, secStart) =>
                let sz := secSize.toNat
                if secStart > total || sz > total - secStart then none
                else
                  let secEnd := secStart + sz
                  match applyOneSection bytes secId secStart secEnd acc with
                  | none => none
                  | some nextAcc => decodeSectionsAtGo bytes total fuel secEnd nextAcc

private theorem decodeSectionsAtGo_fuel_irrel (bytes : List UInt8) (total : Nat) :
    ∀ f1 f2 pos acc,
      total - pos ≤ f1 →
      total - pos ≤ f2 →
      decodeSectionsAtGo bytes total f1 pos acc = decodeSectionsAtGo bytes total f2 pos acc
  | f1, f2, pos, acc, h1, h2 => by
      by_cases hge : pos ≥ total
      · cases f1 <;> cases f2 <;> simp [decodeSectionsAtGo, hge]
      · obtain ⟨f1', rfl⟩ : ∃ f1', f1 = f1' + 1 := ⟨f1 - 1, by omega⟩
        obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
        simp only [decodeSectionsAtGo, hge, ↓reduceIte]
        cases hr : readU8 bytes pos total with
        | none => rfl
        | some p1 =>
            rcases p1 with ⟨secId, pos1⟩
            have ⟨_, hb1, _⟩ := readU8_pos hr
            dsimp only
            cases hl : decodeLebU32 bytes pos1 total with
            | none => rfl
            | some p2 =>
                rcases p2 with ⟨secSize, secStart⟩
                have ⟨ha2, _⟩ := decodeLebU32_pos hl
                dsimp only
                split
                · rfl
                · cases applyOneSection bytes secId secStart (secStart + secSize.toNat) acc with
                  | none => rfl
                  | some nextAcc =>
                      exact decodeSectionsAtGo_fuel_irrel bytes total f1' f2'
                        (secStart + secSize.toNat) nextAcc (by omega) (by omega)

def decodeSectionsAt (bytes : List UInt8) (pos total : Nat) (acc : SectionAcc) : Option Module :=
  decodeSectionsAtGo bytes total (total - pos) pos acc

theorem decodeSectionsAt_unfold (bytes : List UInt8) (pos total : Nat) (acc : SectionAcc) :
    decodeSectionsAt bytes pos total acc =
      if pos ≥ total then
        if !acc.seenType || !acc.seenFunc || !acc.seenExport || !acc.seenCode then none
        else
          some {
            types := acc.types
            funcs := acc.funcs
            memories := acc.memories
            exports := acc.exports
            codes := acc.codes
          }
      else
        match readU8 bytes pos total with
        | none => none
        | some (secId, pos1) =>
            match decodeLebU32 bytes pos1 total with
            | none => none
            | some (secSize, secStart) =>
                let sz := secSize.toNat
                if secStart > total || sz > total - secStart then none
                else
                  let secEnd := secStart + sz
                  match applyOneSection bytes secId secStart secEnd acc with
                  | none => none
                  | some nextAcc => decodeSectionsAt bytes secEnd total nextAcc := by
  unfold decodeSectionsAt
  by_cases hge : pos ≥ total
  · have hz : total - pos = 0 := by omega
    rw [hz]; simp only [decodeSectionsAtGo, hge, ↓reduceIte]
  · obtain ⟨f, hf⟩ : ∃ f, total - pos = f + 1 := ⟨total - pos - 1, by omega⟩
    rw [hf]
    simp only [decodeSectionsAtGo, hge, ↓reduceIte]
    cases hr : readU8 bytes pos total with
    | none => rfl
    | some p1 =>
        rcases p1 with ⟨secId, pos1⟩
        have ⟨_, hb1, _⟩ := readU8_pos hr
        dsimp only
        cases hl : decodeLebU32 bytes pos1 total with
        | none => rfl
        | some p2 =>
            rcases p2 with ⟨secSize, secStart⟩
            have ⟨ha2, _⟩ := decodeLebU32_pos hl
            dsimp only
            split
            · rfl
            · cases applyOneSection bytes secId secStart (secStart + secSize.toNat) acc with
              | none => rfl
              | some nextAcc =>
                  exact decodeSectionsAtGo_fuel_irrel bytes total f
                    (total - (secStart + secSize.toNat)) (secStart + secSize.toNat) nextAcc
                    (by omega) (Nat.le_refl _)

/-- Strictly decode a WebAssembly Core 1.0 MVP binary module into a flat AST.
    Mirrors `magnetite_v2_validator::wasm_bin::decode_wasm_v2_module` byte-for-byte. -/
def decodeWasmV2Module (bytes : List UInt8) : Option Module :=
  if bytes.length < 8 then none
  else
    match bytes[0]?, bytes[1]?, bytes[2]?, bytes[3]?,
          bytes[4]?, bytes[5]?, bytes[6]?, bytes[7]? with
    | some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
        if b0 != wasmMagic0 || b1 != wasmMagic1 || b2 != wasmMagic2 || b3 != wasmMagic3 ||
           b4 != wasmVersion0 || b5 != wasmVersion1 || b6 != wasmVersion2 || b7 != wasmVersion3 then
          none
        else
          let acc : SectionAcc := {
            prevSec := 0
            seenType := false
            seenFunc := false
            seenMem := false
            seenExport := false
            seenCode := false
            types := []
            funcs := []
            memories := []
            exports := []
            codes := []
          }
          decodeSectionsAt bytes 8 bytes.length acc
    | _, _, _, _, _, _, _, _ => none

end Magnetite.WasmV2.Binary
