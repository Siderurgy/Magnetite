import Magnetite.Wasm.Syntax

/-
  Magnetite Milestone 1 — Pinned WebAssembly Core 1.0 Binary Format (§5).

  Covers:
  - Magic (`\0asm`) and Version (`1`) header (§5.5.15)
  - Unsigned 32-bit LEB128 (`u32`) and Signed 32-bit LEB128 (`s32`) (§5.2.2)
  - Instruction encoding and decoding (§5.4)
  - Section encoding and decoding in ascending order (§5.5.2)
  - Complete `.wasm` module encoder and decoder
-/

namespace Magnetite.Wasm.Binary

def wasmMagicVersion : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

def secIdType : UInt8 := 0x01
def secIdFunction : UInt8 := 0x03
def secIdExport : UInt8 := 0x07
def secIdCode : UInt8 := 0x0A

def tagFuncType : UInt8 := 0x60
def tagValI32 : UInt8 := 0x7F
def tagValI64 : UInt8 := 0x7E
def tagValF32 : UInt8 := 0x7D
def tagValF64 : UInt8 := 0x7C
def tagBlockEmpty : UInt8 := 0x40
def tagExportFunc : UInt8 := 0x00

def opIf : UInt8 := 0x04
def opElse : UInt8 := 0x05
def opEnd : UInt8 := 0x0B
def opLocalGet : UInt8 := 0x20
def opLocalSet : UInt8 := 0x21
def opI32Const : UInt8 := 0x41

def opI32Eq : UInt8 := 0x46
def opI32Ne : UInt8 := 0x47
def opI32LtU : UInt8 := 0x49
def opI32GtU : UInt8 := 0x4B
def opI32LeU : UInt8 := 0x4D
def opI32GeU : UInt8 := 0x4F
def opI32Add : UInt8 := 0x6A
def opI32Sub : UInt8 := 0x6B
def opI32And : UInt8 := 0x71
def opI32Or : UInt8 := 0x72
def opI32Xor : UInt8 := 0x73
def opI32Shl : UInt8 := 0x74
def opI32ShrU : UInt8 := 0x76

/-! ### Unsigned 32-bit LEB128 (`u32`, Wasm Core 1.0 §5.2.2) -/

/-- Canonical unsigned 32-bit LEB128 encoder (1..=5 bytes). -/
def encodeU32 (val : UInt32) : List UInt8 :=
  if val < 0x80 then
    [val.toUInt8]
  else
    let b0 := ((val &&& 0x7F).toUInt8) ||| 0x80
    let v1 := val >>> 7
    if v1 < 0x80 then
      [b0, v1.toUInt8]
    else
      let b1 := ((v1 &&& 0x7F).toUInt8) ||| 0x80
      let v2 := v1 >>> 7
      if v2 < 0x80 then
        [b0, b1, v2.toUInt8]
      else
        let b2 := ((v2 &&& 0x7F).toUInt8) ||| 0x80
        let v3 := v2 >>> 7
        if v3 < 0x80 then
          [b0, b1, b2, v3.toUInt8]
        else
          let b3 := ((v3 &&& 0x7F).toUInt8) ||| 0x80
          let v4 := v3 >>> 7
          [b0, b1, b2, b3, v4.toUInt8]

/-- Strict Wasm Core 1.0 §5.2.2 unsigned 32-bit LEB128 decoder. -/
def decodeU32Aux : Nat → Nat → Nat → List UInt8 → Option (UInt32 × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, shift, acc, b :: rest =>
      if b < 0x80 then
        if fuel = 0 then
          -- 5th byte (shift = 28): unused upper 3 bits must be zero (b < 16)
          if b.toNat < 16 then
            some (UInt32.ofNat (acc + b.toNat * 2 ^ shift), rest)
          else
            none
        else
          some (UInt32.ofNat (acc + b.toNat * 2 ^ shift), rest)
      else
        if fuel = 0 then
          none
        else
          decodeU32Aux fuel (shift + 7) (acc + (b.toNat % 128) * 2 ^ shift) rest

def decodeU32 (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  decodeU32Aux 5 0 0 bs

/-! ### Signed 32-bit LEB128 (`s32`, Wasm Core 1.0 §5.2.2) -/

/-- Arithmetic right shift by 7 bits on a two's-complement 32-bit bit pattern. -/
def asr7 (x : UInt32) : UInt32 :=
  if (x &&& 0x80000000) != 0 then
    (x >>> 7) ||| 0xFE000000
  else
    x >>> 7

def slebDone (b : UInt8) (next : UInt32) : Bool :=
  (next == 0 && (b &&& 0x40) == 0) || (next == 0xFFFFFFFF && (b &&& 0x40) != 0)

/-- Canonical signed 32-bit LEB128 encoder (1..=5 bytes). -/
def encodeS32 (bits : UInt32) : List UInt8 :=
  let b0 := (bits &&& 0x7F).toUInt8
  let v1 := asr7 bits
  if slebDone b0 v1 then
    [b0]
  else
    let c0 := b0 ||| 0x80
    let b1 := (v1 &&& 0x7F).toUInt8
    let v2 := asr7 v1
    if slebDone b1 v2 then
      [c0, b1]
    else
      let c1 := b1 ||| 0x80
      let b2 := (v2 &&& 0x7F).toUInt8
      let v3 := asr7 v2
      if slebDone b2 v3 then
        [c0, c1, b2]
      else
        let c2 := b2 ||| 0x80
        let b3 := (v3 &&& 0x7F).toUInt8
        let v4 := asr7 v3
        if slebDone b3 v4 then
          [c0, c1, c2, b3]
        else
          let c3 := b3 ||| 0x80
          let b4 := (v4 &&& 0x7F).toUInt8
          [c0, c1, c2, c3, b4]

/-- Strict Wasm Core 1.0 §5.2.2 signed 32-bit LEB128 decoder returning the `i32` bit pattern. -/
def decodeS32Aux : Nat → Nat → Nat → List UInt8 → Option (UInt32 × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, shift, acc, b :: rest =>
      if b < 0x80 then
        let lo := b.toNat
        if fuel = 0 then
          -- 5th byte (shift = 28): bits 4..6 must match sign bit 3 (i.e. lo < 8 or lo ≥ 120)
          if lo < 8 || lo ≥ 120 then
            some (UInt32.ofNat (acc + (lo % 16) * 2 ^ 28), rest)
          else
            none
        else
          let raw := acc + lo * 2 ^ shift
          if lo < 64 then
            some (UInt32.ofNat raw, rest)
          else
            some (UInt32.ofNat (raw + (4294967296 - 2 ^ (shift + 7))), rest)
      else
        if fuel = 0 then
          none
        else
          decodeS32Aux fuel (shift + 7) (acc + (b.toNat % 128) * 2 ^ shift) rest

def decodeS32 (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  decodeS32Aux 5 0 0 bs

/-! ### Value Types, Block Types, Opcodes -/

def encodeValType : ValType → UInt8
  | .i32 => tagValI32
  | .i64 => tagValI64
  | .f32 => tagValF32
  | .f64 => tagValF64

def decodeValType : List UInt8 → Option (ValType × List UInt8)
  | b :: rest =>
      if b == tagValI32 then some (.i32, rest)
      else if b == tagValI64 then some (.i64, rest)
      else if b == tagValF32 then some (.f32, rest)
      else if b == tagValF64 then some (.f64, rest)
      else none
  | [] => none

def encodeBlockType : BlockType → UInt8
  | .empty => tagBlockEmpty
  | .val t => encodeValType t

def decodeBlockType : List UInt8 → Option (BlockType × List UInt8)
  | b :: rest =>
      if b == tagBlockEmpty then some (.empty, rest)
      else match decodeValType (b :: rest) with
        | some (t, rest') => some (.val t, rest')
        | none => none
  | [] => none

def encodeBinOp : BinOp → UInt8
  | .i32Add => opI32Add
  | .i32Sub => opI32Sub
  | .i32And => opI32And
  | .i32Or => opI32Or
  | .i32Xor => opI32Xor
  | .i32Shl => opI32Shl
  | .i32ShrU => opI32ShrU
  | .i32Eq => opI32Eq
  | .i32Ne => opI32Ne
  | .i32LtU => opI32LtU
  | .i32LeU => opI32LeU
  | .i32GtU => opI32GtU
  | .i32GeU => opI32GeU

def decodeBinOp (b : UInt8) : Option BinOp :=
  if b == opI32Add then some .i32Add
  else if b == opI32Sub then some .i32Sub
  else if b == opI32And then some .i32And
  else if b == opI32Or then some .i32Or
  else if b == opI32Xor then some .i32Xor
  else if b == opI32Shl then some .i32Shl
  else if b == opI32ShrU then some .i32ShrU
  else if b == opI32Eq then some .i32Eq
  else if b == opI32Ne then some .i32Ne
  else if b == opI32LtU then some .i32LtU
  else if b == opI32LeU then some .i32LeU
  else if b == opI32GtU then some .i32GtU
  else if b == opI32GeU then some .i32GeU
  else none

/-! ### Instruction Encoding and Decoding -/

mutual
  def encodeInstr : Instr → List UInt8
    | .i32Const v => opI32Const :: encodeS32 v
    | .localGet idx => opLocalGet :: encodeU32 (UInt32.ofNat idx)
    | .localSet idx => opLocalSet :: encodeU32 (UInt32.ofNat idx)
    | .binop op => [encodeBinOp op]
    | .ifElse bt t e =>
        opIf :: encodeBlockType bt :: (encodeInstrs t ++ (opElse :: (encodeInstrs e ++ [opEnd])))

  def encodeInstrs : List Instr → List UInt8
    | [] => []
    | i :: is => encodeInstr i ++ encodeInstrs is
end

/--
  Fuel-bounded instruction sequence decoder.
  Stops upon encountering `0x05` (`else`) or `0x0B` (`end`), returning `(instrs, delimiter, rest)`.
-/
def decodeInstrsFuel : Nat → List UInt8 → Option (List Instr × UInt8 × List UInt8)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, b :: rest =>
      if b == opEnd || b == opElse then
        some ([], b, rest)
      else if b == opI32Const then do
        let (v, rest1) ← decodeS32 rest
        let (tail, term, rest2) ← decodeInstrsFuel fuel rest1
        some (.i32Const v :: tail, term, rest2)
      else if b == opLocalGet then do
        let (idx, rest1) ← decodeU32 rest
        let (tail, term, rest2) ← decodeInstrsFuel fuel rest1
        some (.localGet idx.toNat :: tail, term, rest2)
      else if b == opLocalSet then do
        let (idx, rest1) ← decodeU32 rest
        let (tail, term, rest2) ← decodeInstrsFuel fuel rest1
        some (.localSet idx.toNat :: tail, term, rest2)
      else if b == opIf then do
        let (bt, rest1) ← decodeBlockType rest
        let (thenInstrs, term1, rest2) ← decodeInstrsFuel fuel rest1
        if term1 != opElse then none
        else do
          let (elseInstrs, term2, rest3) ← decodeInstrsFuel fuel rest2
          if term2 != opEnd then none
          else do
            let (tail, term3, rest4) ← decodeInstrsFuel fuel rest3
            some (.ifElse bt thenInstrs elseInstrs :: tail, term3, rest4)
      else
        match decodeBinOp b with
        | some op => do
            let (tail, term, rest1) ← decodeInstrsFuel fuel rest
            some (.binop op :: tail, term, rest1)
        | none => none

def decodeExpr (bs : List UInt8) : Option (List Instr × List UInt8) := do
  let (instrs, term, rest) ← decodeInstrsFuel (bs.length + 1) bs
  if term == opEnd then some (instrs, rest) else none

/-! ### Vector & Section Helpers -/

def decodeVecAux {α : Type} (dec : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
      let (x, rest1) ← dec bs
      let (xs, rest2) ← decodeVecAux dec n rest1
      some (x :: xs, rest2)

def decodeVec {α : Type} (dec : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) := do
  let (count, rest) ← decodeU32 bs
  decodeVecAux dec count.toNat rest

def encodeVec {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  encodeU32 (UInt32.ofNat xs.length) ++ xs.flatMap enc

def encodeSection (secId : UInt8) (payload : List UInt8) : List UInt8 :=
  secId :: (encodeU32 (UInt32.ofNat payload.length) ++ payload)

def encodeFuncType (ft : FuncType) : List UInt8 :=
  tagFuncType :: (encodeVec (fun t => [encodeValType t]) ft.params ++
                  encodeVec (fun t => [encodeValType t]) ft.results)

def decodeFuncType : List UInt8 → Option (FuncType × List UInt8)
  | b :: rest =>
      if b != tagFuncType then none
      else do
        let (params, rest1) ← decodeVec decodeValType rest
        let (results, rest2) ← decodeVec decodeValType rest1
        some ({ params, results }, rest2)
  | [] => none

def encodeExport (ex : Export) : List UInt8 :=
  let nameBytes := encodeU32 (UInt32.ofNat ex.name.length) ++ ex.name
  match ex.desc with
  | .func idx => nameBytes ++ (tagExportFunc :: encodeU32 (UInt32.ofNat idx))

def decodeExport (bs : List UInt8) : Option (Export × List UInt8) := do
  let (nameLen, rest1) ← decodeU32 bs
  let n := nameLen.toNat
  if n > rest1.length then none
  else
    let name := rest1.take n
    let rest2 := rest1.drop n
    match rest2 with
    | kind :: rest3 =>
        if kind != tagExportFunc then none
        else do
          let (idx, rest4) ← decodeU32 rest3
          some ({ name, desc := .func idx.toNat }, rest4)
    | [] => none

def encodeLocalGroup (g : Nat × ValType) : List UInt8 :=
  encodeU32 (UInt32.ofNat g.1) ++ [encodeValType g.2]

def decodeLocalGroup (bs : List UInt8) : Option ((Nat × ValType) × List UInt8) := do
  let (cnt, rest1) ← decodeU32 bs
  let (vt, rest2) ← decodeValType rest1
  some ((cnt.toNat, vt), rest2)

def encodeCodeBody (cb : CodeBody) : List UInt8 :=
  let bodyBytes := encodeVec encodeLocalGroup cb.locals ++ encodeInstrs cb.body ++ [opEnd]
  encodeU32 (UInt32.ofNat bodyBytes.length) ++ bodyBytes

def decodeCodeBody (bs : List UInt8) : Option (CodeBody × List UInt8) := do
  let (size, rest1) ← decodeU32 bs
  let n := size.toNat
  if n > rest1.length then none
  else
    let bodySlice := rest1.take n
    let after := rest1.drop n
    let (locals, rest2) ← decodeVec decodeLocalGroup bodySlice
    let (instrs, rest3) ← decodeExpr rest2
    if rest3.isEmpty then
      some ({ locals, body := instrs }, after)
    else
      none

/-! ### Complete Restricted-Profile WebAssembly Core 1.0 Module Codec -/

/-- Encode a restricted WebAssembly Core 1.0 module directly to `.wasm` bytes. -/
def encodeModule (m : Module) : List UInt8 :=
  wasmMagicVersion ++
  encodeSection secIdType (encodeVec encodeFuncType m.types) ++
  encodeSection secIdFunction (encodeVec (fun idx => encodeU32 (UInt32.ofNat idx)) m.funcs) ++
  encodeSection secIdExport (encodeVec encodeExport m.exports) ++
  encodeSection secIdCode (encodeVec encodeCodeBody m.codes)

/-- Decode a single section frame `(secId, payload, rest)` checking exact length bounds. -/
def decodeSectionFrame : List UInt8 → Option (UInt8 × List UInt8 × List UInt8)
  | [] => none
  | sid :: rest1 => do
      let (size, rest2) ← decodeU32 rest1
      let n := size.toNat
      if n > rest2.length then none
      else some (sid, rest2.take n, rest2.drop n)

def decodeExact {α : Type} (dec : List UInt8 → Option (α × List UInt8))
    (payload : List UInt8) : Option α := do
  let (x, leftover) ← dec payload
  if leftover.isEmpty then some x else none

/--
  Decode a complete `.wasm` byte stream under the declared WebAssembly Core 1.0 profile.
  Explicitly checks:
  - exact 8-byte `\0asm\1\0\0\0` header;
  - strictly ascending section order among allowed sections (`Type=1`, `Function=3`, `Export=7`, `Code=10`);
  - rejection of forbidden sections (custom, import, table, memory, global, start, elem, data, unknown);
  - exact payload consumption per section and zero trailing bytes.
-/
def decodeModule (bs : List UInt8) : Option Module := do
  if bs.take 8 != wasmMagicVersion then none
  let rest0 := bs.drop 8
  let (sid1, pay1, rest1) ← decodeSectionFrame rest0
  if sid1 != secIdType then none
  let types ← decodeExact (decodeVec decodeFuncType) pay1

  let (sid2, pay2, rest2) ← decodeSectionFrame rest1
  if sid2 != secIdFunction then none
  let funcsU32 ← decodeExact (decodeVec decodeU32) pay2
  let funcs := funcsU32.map UInt32.toNat

  let (sid3, pay3, rest3) ← decodeSectionFrame rest2
  if sid3 != secIdExport then none
  let exports ← decodeExact (decodeVec decodeExport) pay3

  let (sid4, pay4, rest4) ← decodeSectionFrame rest3
  if sid4 != secIdCode then none
  let codes ← decodeExact (decodeVec decodeCodeBody) pay4

  if !rest4.isEmpty then none
  some {
    types := types
    imports := []
    funcs := funcs
    tables := []
    memories := []
    globals := []
    exports := exports
    start := none
    elements := []
    codes := codes
    datas := []
  }

end Magnetite.Wasm.Binary
