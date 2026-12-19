import Magnetite.MiniIRv2.Spec

/-!
# Canonical MiniIR v2 Binary Interchange Codec Specification

Pure, structurally recursive Lean 4 specification of `crates/magnetite-ir-v2/src/codec.rs`.
All multi-byte integers are unsigned little-endian. Unknown versions or unknown
`featureFlags` bits outside `miniIrV2KnownFeatureFlags` fail closed (`none`).
-/

namespace Magnetite.MiniIRv2.Codec

open Magnetite.MiniIRv2

/-- Feature-flag bit enabling the `trap` terminator (mirrors `MINI_IR_V2_FEATURE_TRAP`). -/
def miniIrV2FeatureTrap : UInt32 := 1

/-- Bitmask of `ModuleV2.featureFlags` bits accepted by MiniIR v2. -/
def miniIrV2KnownFeatureFlags : UInt32 := miniIrV2FeatureTrap

/-- Magic header bytes `"MAGNETITE-MINIIR-V2"` (19 bytes). -/
def miniIrV2Magic : List UInt8 :=
  [0x4D, 0x41, 0x47, 0x4E, 0x45, 0x54, 0x49, 0x54, 0x45, 0x2D,
   0x4D, 0x49, 0x4E, 0x49, 0x49, 0x52, 0x2D, 0x56, 0x32]

def encodeIntTy : IntTy → UInt8
  | .u8  => 0
  | .i8  => 1
  | .u16 => 2
  | .i16 => 3
  | .u32 => 4
  | .i32 => 5
  | .u64 => 6
  | .i64 => 7

def decodeIntTy (tag : UInt8) : Option IntTy :=
  match tag.toNat with
  | 0 => some .u8
  | 1 => some .i8
  | 2 => some .u16
  | 3 => some .i16
  | 4 => some .u32
  | 5 => some .i32
  | 6 => some .u64
  | 7 => some .i64
  | _ => none

def encodeBinOpV2 : BinOpV2 → UInt8
  | .add  => 0
  | .sub  => 1
  | .and  => 2
  | .or   => 3
  | .xor  => 4
  | .shl  => 5
  | .shrU => 6
  | .shrS => 7
  | .eq   => 8
  | .ne   => 9
  | .ltU  => 10
  | .leU  => 11
  | .gtU  => 12
  | .geU  => 13
  | .ltS  => 14
  | .leS  => 15
  | .gtS  => 16
  | .geS  => 17

def decodeBinOpV2 (tag : UInt8) : Option BinOpV2 :=
  match tag.toNat with
  | 0  => some .add
  | 1  => some .sub
  | 2  => some .and
  | 3  => some .or
  | 4  => some .xor
  | 5  => some .shl
  | 6  => some .shrU
  | 7  => some .shrS
  | 8  => some .eq
  | 9  => some .ne
  | 10 => some .ltU
  | 11 => some .leU
  | 12 => some .gtU
  | 13 => some .geU
  | 14 => some .ltS
  | 15 => some .leS
  | 16 => some .gtS
  | 17 => some .geS
  | _  => none

def encodeCastOp : CastOp → UInt8
  | .zext    => 0
  | .sext    => 1
  | .trunc   => 2
  | .bitcast => 3

def decodeCastOp (tag : UInt8) : Option CastOp :=
  match tag.toNat with
  | 0 => some .zext
  | 1 => some .sext
  | 2 => some .trunc
  | 3 => some .bitcast
  | _ => none

def encodeMemWidth : MemWidth → UInt8
  | .byte  => 0
  | .half  => 1
  | .word  => 2
  | .dword => 3

def decodeMemWidth (tag : UInt8) : Option MemWidth :=
  match tag.toNat with
  | 0 => some .byte
  | 1 => some .half
  | 2 => some .word
  | 3 => some .dword
  | _ => none

def encodeU32LE (v : UInt32) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8 ]

def encodeNat32LE (n : Nat) : List UInt8 :=
  encodeU32LE (UInt32.ofNat n)

def encodeU64LE (v : UInt64) : List UInt8 :=
  let lo : UInt32 := (v &&& 0xFFFFFFFF).toUInt32
  let hi : UInt32 := (v >>> 32).toUInt32
  encodeU32LE lo ++ encodeU32LE hi

def encodeNat32List : List Nat → List UInt8
  | [] => []
  | x :: xs => encodeNat32LE x ++ encodeNat32List xs

def encodeIntTyList : List IntTy → List UInt8
  | [] => []
  | t :: ts => encodeIntTy t :: encodeIntTyList ts

def encodeInstrV2 : InstrV2 → List UInt8
  | .const dst ty val =>
      [0x01] ++ encodeNat32LE dst ++ [encodeIntTy ty] ++ encodeU64LE val
  | .copy dst src =>
      [0x02] ++ encodeNat32LE dst ++ encodeNat32LE src
  | .binary dst op opTy lhs rhs =>
      [0x03] ++ encodeNat32LE dst ++ [encodeBinOpV2 op, encodeIntTy opTy] ++
      encodeNat32LE lhs ++ encodeNat32LE rhs
  | .cast dst op srcTy dstTy src =>
      [0x04] ++ encodeNat32LE dst ++ [encodeCastOp op, encodeIntTy srcTy, encodeIntTy dstTy] ++
      encodeNat32LE src
  | .load dst width signed dstTy addr =>
      [0x05] ++ encodeNat32LE dst ++
      [encodeMemWidth width, if signed then 1 else 0, encodeIntTy dstTy] ++
      encodeNat32LE addr
  | .store width addr val =>
      [0x06, encodeMemWidth width] ++ encodeNat32LE addr ++ encodeNat32LE val
  | .call dst callee args =>
      [0x07] ++ encodeNat32LE dst ++ encodeNat32LE callee ++
      encodeNat32LE args.length ++ encodeNat32List args

def encodeInstrList : List InstrV2 → List UInt8
  | [] => []
  | i :: is => encodeInstrV2 i ++ encodeInstrList is

def encodeTermV2 : TermV2 → List UInt8
  | .jump target args =>
      [0x10] ++ encodeNat32LE target ++ encodeNat32LE args.length ++ encodeNat32List args
  | .brIf cond tt ta et ea =>
      [0x11] ++ encodeNat32LE cond ++
      encodeNat32LE tt ++ encodeNat32LE ta.length ++ encodeNat32List ta ++
      encodeNat32LE et ++ encodeNat32LE ea.length ++ encodeNat32List ea
  | .ret val =>
      [0x12] ++ encodeNat32LE val
  | .trap => [0x13]

def encodeBlockV2 (b : BlockV2) : List UInt8 :=
  encodeNat32LE b.params.length ++ encodeNat32List b.params ++
  encodeNat32LE b.instrs.length ++ encodeInstrList b.instrs ++
  encodeTermV2 b.term

def encodeBlockList : List BlockV2 → List UInt8
  | [] => []
  | b :: bs => encodeBlockV2 b ++ encodeBlockList bs

def encodeFunctionV2 (f : FunctionV2) : List UInt8 :=
  encodeNat32LE f.name.length ++ f.name ++
  encodeNat32LE f.valueTypes.length ++ encodeIntTyList f.valueTypes ++
  encodeNat32LE f.paramCount ++ [encodeIntTy f.retTy] ++
  encodeNat32LE f.blocks.length ++ encodeBlockList f.blocks

def encodeFunctionList : List FunctionV2 → List UInt8
  | [] => []
  | f :: fs => encodeFunctionV2 f ++ encodeFunctionList fs

/-- Canonical deterministic binary encoder matching `magnetite_ir_v2::codec::encode_module_v2`. -/
def encodeModuleV2 (m : ModuleV2) : List UInt8 :=
  miniIrV2Magic ++
  encodeNat32LE m.version ++
  encodeNat32LE m.featureFlags ++
  encodeNat32LE m.memSize ++
  encodeNat32LE m.entryFunc ++
  encodeNat32LE m.functions.length ++
  encodeFunctionList m.functions

/-! ### Decoder -/

def checkMagic (bytes : List UInt8) : Bool :=
  bytes.take 19 == miniIrV2Magic

def readU8 (bytes : List UInt8) (pos : Nat) : Option (UInt8 × Nat) :=
  match bytes[pos]? with
  | some b => some (b, pos + 1)
  | none => none

def readBool (bytes : List UInt8) (pos : Nat) : Option (Bool × Nat) :=
  match readU8 bytes pos with
  | some (0, p) => some (false, p)
  | some (1, p) => some (true, p)
  | _ => none

def readIntTy (bytes : List UInt8) (pos : Nat) : Option (IntTy × Nat) :=
  match readU8 bytes pos with
  | some (tag, p) => (decodeIntTy tag).map (·, p)
  | none => none

def readBinOpV2 (bytes : List UInt8) (pos : Nat) : Option (BinOpV2 × Nat) :=
  match readU8 bytes pos with
  | some (tag, p) => (decodeBinOpV2 tag).map (·, p)
  | none => none

def readCastOp (bytes : List UInt8) (pos : Nat) : Option (CastOp × Nat) :=
  match readU8 bytes pos with
  | some (tag, p) => (decodeCastOp tag).map (·, p)
  | none => none

def readMemWidth (bytes : List UInt8) (pos : Nat) : Option (MemWidth × Nat) :=
  match readU8 bytes pos with
  | some (tag, p) => (decodeMemWidth tag).map (·, p)
  | none => none

def readU32LE (bytes : List UInt8) (pos : Nat) : Option (UInt32 × Nat) :=
  match bytes[pos]?, bytes[pos + 1]?, bytes[pos + 2]?, bytes[pos + 3]? with
  | some b0, some b1, some b2, some b3 =>
      let v : UInt32 :=
        b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
      some (v, pos + 4)
  | _, _, _, _ => none

def readNat32LE (bytes : List UInt8) (pos : Nat) : Option (Nat × Nat) :=
  (readU32LE bytes pos).map (fun (v, p) => (v.toNat, p))

def readU64LE (bytes : List UInt8) (pos : Nat) : Option (UInt64 × Nat) :=
  match readU32LE bytes pos with
  | none => none
  | some (lo, p1) =>
      match readU32LE bytes p1 with
      | none => none
      | some (hi, p2) => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32), p2)

def readBytesN (bytes : List UInt8) (pos : Nat) : Nat → Option (List UInt8 × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
      match readU8 bytes pos with
      | none => none
      | some (b, p1) =>
          match readBytesN bytes p1 n with
          | none => none
          | some (rest, p2) => some (b :: rest, p2)

def readNat32ListN (bytes : List UInt8) (pos : Nat) : Nat → Option (List Nat × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
      match readNat32LE bytes pos with
      | none => none
      | some (v, p1) =>
          match readNat32ListN bytes p1 n with
          | none => none
          | some (rest, p2) => some (v :: rest, p2)

def readNat32Vec (bytes : List UInt8) (pos : Nat) : Option (List Nat × Nat) :=
  match readNat32LE bytes pos with
  | none => none
  | some (n, p1) => readNat32ListN bytes p1 n

def readIntTyListN (bytes : List UInt8) (pos : Nat) : Nat → Option (List IntTy × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
      match readIntTy bytes pos with
      | none => none
      | some (ty, p1) =>
          match readIntTyListN bytes p1 n with
          | none => none
          | some (rest, p2) => some (ty :: rest, p2)

def readInstrV2Body (tag : UInt8) (bytes : List UInt8) (p0 : Nat) : Option (InstrV2 × Nat) :=
  match tag with
  | (0x01 : UInt8) =>
      match readNat32LE bytes p0 with
      | some (dst, p1) =>
          match readIntTy bytes p1 with
          | some (ty, p2) =>
              match readU64LE bytes p2 with
              | some (val, p3) => some (.const dst ty val, p3)
              | none => none
          | none => none
      | none => none
  | 0x02 =>
      match readNat32LE bytes p0 with
      | some (dst, p1) =>
          match readNat32LE bytes p1 with
          | some (src, p2) => some (.copy dst src, p2)
          | none => none
      | none => none
  | 0x03 =>
      match readNat32LE bytes p0 with
      | some (dst, p1) =>
          match readBinOpV2 bytes p1 with
          | some (op, p2) =>
              match readIntTy bytes p2 with
              | some (opTy, p3) =>
                  match readNat32LE bytes p3 with
                  | some (lhs, p4) =>
                      match readNat32LE bytes p4 with
                      | some (rhs, p5) => some (.binary dst op opTy lhs rhs, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none
  | 0x04 =>
      match readNat32LE bytes p0 with
      | some (dst, p1) =>
          match readCastOp bytes p1 with
          | some (op, p2) =>
              match readIntTy bytes p2 with
              | some (srcTy, p3) =>
                  match readIntTy bytes p3 with
                  | some (dstTy, p4) =>
                      match readNat32LE bytes p4 with
                      | some (src, p5) => some (.cast dst op srcTy dstTy src, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none
  | 0x05 =>
      match readNat32LE bytes p0 with
      | some (dst, p1) =>
          match readMemWidth bytes p1 with
          | some (width, p2) =>
              match readBool bytes p2 with
              | some (signed, p3) =>
                  match readIntTy bytes p3 with
                  | some (dstTy, p4) =>
                      match readNat32LE bytes p4 with
                      | some (addr, p5) => some (.load dst width signed dstTy addr, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none
  | 0x06 =>
      match readMemWidth bytes p0 with
      | some (width, p1) =>
          match readNat32LE bytes p1 with
          | some (addr, p2) =>
              match readNat32LE bytes p2 with
              | some (val, p3) => some (.store width addr val, p3)
              | none => none
          | none => none
      | none => none
  | 0x07 =>
      match readNat32LE bytes p0 with
      | some (dst, p1) =>
          match readNat32LE bytes p1 with
          | some (callee, p2) =>
              match readNat32Vec bytes p2 with
              | some (args, p3) => some (.call dst callee args, p3)
              | none => none
          | none => none
      | none => none
  | _ => none

def readInstrV2 (bytes : List UInt8) (pos : Nat) : Option (InstrV2 × Nat) :=
  match readU8 bytes pos with
  | none => none
  | some (tag, p0) => readInstrV2Body tag bytes p0

def readInstrListN (bytes : List UInt8) (pos : Nat) : Nat → Option (List InstrV2 × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
      match readInstrV2 bytes pos with
      | none => none
      | some (ins, p1) =>
          match readInstrListN bytes p1 n with
          | none => none
          | some (rest, p2) => some (ins :: rest, p2)

def readTermV2Body (tag : UInt8) (bytes : List UInt8) (p0 : Nat) : Option (TermV2 × Nat) :=
  match tag with
  | (0x10 : UInt8) =>
      match readNat32LE bytes p0 with
      | some (target, p1) =>
          match readNat32Vec bytes p1 with
          | some (args, p2) => some (.jump target args, p2)
          | none => none
      | none => none
  | 0x11 =>
      match readNat32LE bytes p0 with
      | some (cond, p1) =>
          match readNat32LE bytes p1 with
          | some (tt, p2) =>
              match readNat32Vec bytes p2 with
              | some (ta, p3) =>
                  match readNat32LE bytes p3 with
                  | some (et, p4) =>
                      match readNat32Vec bytes p4 with
                      | some (ea, p5) => some (.brIf cond tt ta et ea, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none
  | 0x12 =>
      match readNat32LE bytes p0 with
      | some (val, p1) => some (.ret val, p1)
      | none => none
  -- Structurally valid; `validateModuleV2` enforces the trap feature flag.
  | 0x13 => some (.trap, p0)
  | _ => none

def readTermV2 (bytes : List UInt8) (pos : Nat) : Option (TermV2 × Nat) :=
  match readU8 bytes pos with
  | none => none
  | some (tag, p0) => readTermV2Body tag bytes p0

def readBlockV2 (bytes : List UInt8) (pos : Nat) : Option (BlockV2 × Nat) :=
  match readNat32Vec bytes pos with
  | none => none
  | some (params, p1) =>
      match readNat32LE bytes p1 with
      | none => none
      | some (ic, p2) =>
          match readInstrListN bytes p2 ic with
          | none => none
          | some (instrs, p3) =>
              match readTermV2 bytes p3 with
              | none => none
              | some (term, p4) => some ({ params, instrs, term }, p4)

def readBlockListN (bytes : List UInt8) (pos : Nat) : Nat → Option (List BlockV2 × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
      match readBlockV2 bytes pos with
      | none => none
      | some (b, p1) =>
          match readBlockListN bytes p1 n with
          | none => none
          | some (rest, p2) => some (b :: rest, p2)

def readFunctionV2 (bytes : List UInt8) (pos : Nat) : Option (FunctionV2 × Nat) :=
  match readNat32LE bytes pos with
  | none => none
  | some (nameLen, p1) =>
      match readBytesN bytes p1 nameLen with
      | none => none
      | some (name, p2) =>
          match readNat32LE bytes p2 with
          | none => none
          | some (vtLen, p3) =>
              match readIntTyListN bytes p3 vtLen with
              | none => none
              | some (valueTypes, p4) =>
                  match readNat32LE bytes p4 with
                  | none => none
                  | some (paramCount, p5) =>
                      match readIntTy bytes p5 with
                      | none => none
                      | some (retTy, p6) =>
                          match readNat32LE bytes p6 with
                          | none => none
                          | some (bc, p7) =>
                              match readBlockListN bytes p7 bc with
                              | none => none
                              | some (blocks, p8) =>
                                  some ({ «name» := name, valueTypes, paramCount, retTy, blocks }, p8)

def readFunctionListN (bytes : List UInt8) (pos : Nat) : Nat → Option (List FunctionV2 × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
      match readFunctionV2 bytes pos with
      | none => none
      | some (f, p1) =>
          match readFunctionListN bytes p1 n with
          | none => none
          | some (rest, p2) => some (f :: rest, p2)

/-- Fail-closed binary decoder matching `magnetite_ir_v2::codec::decode_module_v2`. -/
def decodeModuleV2 (bytes : List UInt8) : Option ModuleV2 :=
  if !checkMagic bytes then none
  else
    match readU32LE bytes 19 with
    | none => none
    | some (version, p1) =>
        if version.toNat != miniIrV2Version then none
        else
          match readU32LE bytes p1 with
          | none => none
          | some (flags, p2) =>
              if (flags &&& ~~~miniIrV2KnownFeatureFlags) != 0 then none
              else
                match readNat32LE bytes p2 with
                | none => none
                | some (memSize, p3) =>
                    match readNat32LE bytes p3 with
                    | none => none
                    | some (entryFunc, p4) =>
                        match readNat32LE bytes p4 with
                        | none => none
                        | some (fnCount, p5) =>
                            match readFunctionListN bytes p5 fnCount with
                            | none => none
                            | some (functions, p6) =>
                                if p6 != bytes.length then none
                                else
                                  some
                                    { version := version.toNat
                                      featureFlags := flags.toNat
                                      memSize := memSize
                                      entryFunc := entryFunc
                                      functions := functions }

/-! ### Wire-Size Bounds Predicate (all `u32` fields and list lengths `< 2^32`) -/

def instrWireBounded : InstrV2 → Prop
  | .const dst _ _ => dst < 2^32
  | .copy dst src => dst < 2^32 ∧ src < 2^32
  | .binary dst _ _ lhs rhs => dst < 2^32 ∧ lhs < 2^32 ∧ rhs < 2^32
  | .cast dst _ _ _ src => dst < 2^32 ∧ src < 2^32
  | .load dst _ _ _ addr => dst < 2^32 ∧ addr < 2^32
  | .store _ addr val => addr < 2^32 ∧ val < 2^32
  | .call dst callee args => dst < 2^32 ∧ callee < 2^32 ∧ args.length < 2^32 ∧ ∀ a ∈ args, a < 2^32

def termWireBounded : TermV2 → Prop
  | .jump target args => target < 2^32 ∧ args.length < 2^32 ∧ ∀ a ∈ args, a < 2^32
  | .brIf cond tt ta et ea =>
      cond < 2^32 ∧ tt < 2^32 ∧ ta.length < 2^32 ∧ (∀ a ∈ ta, a < 2^32) ∧
      et < 2^32 ∧ ea.length < 2^32 ∧ (∀ a ∈ ea, a < 2^32)
  | .ret val => val < 2^32
  | .trap => True

def blockWireBounded (b : BlockV2) : Prop :=
  b.params.length < 2^32 ∧ (∀ p ∈ b.params, p < 2^32) ∧
  b.instrs.length < 2^32 ∧ (∀ i ∈ b.instrs, instrWireBounded i) ∧
  termWireBounded b.term

def functionWireBounded (f : FunctionV2) : Prop :=
  f.name.length < 2^32 ∧
  f.valueTypes.length < 2^32 ∧
  f.paramCount < 2^32 ∧
  f.blocks.length < 2^32 ∧
  ∀ b ∈ f.blocks, blockWireBounded b

def moduleWireBounded (m : ModuleV2) : Prop :=
  m.version = miniIrV2Version ∧
  -- Only allocated flag bits may be set (bit 0 is the trap flag).
  m.featureFlags ≤ 1 ∧
  m.memSize < 2^32 ∧
  m.entryFunc < 2^32 ∧
  m.functions.length < 2^32 ∧
  ∀ f ∈ m.functions, functionWireBounded f

end Magnetite.MiniIRv2.Codec
