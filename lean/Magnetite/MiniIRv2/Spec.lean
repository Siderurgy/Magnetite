/-!
# MiniIR v2 Formal Specification (Lean 4)

Backend-independent formal model of `MiniIR v2` (`MINI_IR_V2_VERSION = 2`):
- Closed-scope block-parameter SSA CFG (`BlockV2`, `FunctionV2`, `ModuleV2`)
- Full 8-type integer family (`u8`, `i8`, `u16`, `i16`, `u32`, `i32`, `u64`, `i64`)
- 18 binary operators (wrapping arithmetic, bitwise, logical/arithmetic shifts, signed & unsigned comparisons)
- 4 explicit integer conversions (`ZExt`, `SExt`, `Trunc`, `Bitcast`)
- Little-endian byte-addressed linear memory (`Byte`, `Half`, `Word`, `DWord`; signed/unsigned loads & stores with alignment and bounds checking)
- Multi-function direct calls and loops with explicit fuel-bounded operational semantics.

Matches `crates/magnetite-ir-v2/src/lib.rs` 1-to-1.
-/

namespace Magnetite.MiniIRv2

def miniIrV2Version : Nat := 2

-- The only allocated `featureFlags` bit is the trap flag (bit 0, mirroring
-- `magnetite_ir_v2::MINI_IR_V2_FEATURE_TRAP`); the wire-level `UInt32` mask lives in
-- `Magnetite.MiniIRv2.Codec` as `miniIrV2KnownFeatureFlags`.

inductive IntTy where
  | u8 | i8 | u16 | i16 | u32 | i32 | u64 | i64
  deriving Repr, DecidableEq

def IntTy.bitWidth : IntTy → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 => 64

def IntTy.isSigned : IntTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

def IntTy.is64 : IntTy → Bool
  | .u64 | .i64 => true
  | _ => false

def IntTy.mask : IntTy → UInt64
  | .u8 | .i8 => 0x00000000000000FF
  | .u16 | .i16 => 0x000000000000FFFF
  | .u32 | .i32 => 0x00000000FFFFFFFF
  | .u64 | .i64 => 0xFFFFFFFFFFFFFFFF

def IntTy.signBit : IntTy → UInt64
  | .u8 | .i8 => 0x0000000000000080
  | .u16 | .i16 => 0x0000000000008000
  | .u32 | .i32 => 0x0000000080000000
  | .u64 | .i64 => 0x8000000000000000

def IntTy.shiftMask : IntTy → UInt32
  | .u8 | .i8 => 7
  | .u16 | .i16 => 15
  | .u32 | .i32 => 31
  | .u64 | .i64 => 63

inductive BinOpV2 where
  | add | sub | and | or | xor | shl | shrU | shrS
  | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS
  deriving Repr, DecidableEq

def BinOpV2.isComparison : BinOpV2 → Bool
  | .eq | .ne | .ltU | .leU | .gtU | .geU | .ltS | .leS | .gtS | .geS => true
  | _ => false

def BinOpV2.resultTy (op : BinOpV2) (opTy : IntTy) : IntTy :=
  if op.isComparison then .u32 else opTy

inductive CastOp where
  | zext | sext | trunc | bitcast
  deriving Repr, DecidableEq

inductive MemWidth where
  | byte | half | word | dword
  deriving Repr, DecidableEq

def MemWidth.bytes : MemWidth → Nat
  | .byte => 1
  | .half => 2
  | .word => 4
  | .dword => 8

def MemWidth.bits : MemWidth → Nat
  | .byte => 8
  | .half => 16
  | .word => 32
  | .dword => 64

def MemWidth.asIntTy : MemWidth → IntTy
  | .byte => .u8
  | .half => .u16
  | .word => .u32
  | .dword => .u64

inductive InstrV2 where
  | const  (dst : Nat) (ty : IntTy) (val : UInt64)
  | copy   (dst : Nat) (src : Nat)
  | binary (dst : Nat) (op : BinOpV2) (opTy : IntTy) (lhs rhs : Nat)
  | cast   (dst : Nat) (op : CastOp) (srcTy dstTy : IntTy) (src : Nat)
  | load   (dst : Nat) (width : MemWidth) (signed : Bool) (dstTy : IntTy) (addr : Nat)
  | store  (width : MemWidth) (addr val : Nat)
  | call   (dst : Nat) (callee : Nat) (args : List Nat)
  deriving Repr, DecidableEq

inductive TermV2 where
  | jump   (target : Nat) (args : List Nat)
  | brIf   (cond : Nat) (thenTarget : Nat) (thenArgs : List Nat)
           (elseTarget : Nat) (elseArgs : List Nat)
  | ret    (val : Nat)
  /-- Immediate observable abort: no operands, no successors, no value, no memory effect.
      Requires the `miniIrV2FeatureTrap` flag to be declared by the module. -/
  | trap
  deriving Repr, DecidableEq

structure BlockV2 where
  params : List Nat
  instrs : List InstrV2
  term   : TermV2
  deriving Repr, DecidableEq

structure FunctionV2 where
  name       : List UInt8
  valueTypes : List IntTy
  paramCount : Nat
  retTy      : IntTy
  blocks     : List BlockV2
  deriving Repr, DecidableEq

structure ModuleV2 where
  version      : Nat
  featureFlags : Nat
  memSize      : Nat
  entryFunc    : Nat
  functions    : List FunctionV2
  deriving Repr, DecidableEq

inductive EvalErrorV2 where
  | invalidModule
  | invalidFuncIndex
  | arityMismatch
  | memorySizeMismatch
  | outOfFuel
  | memoryOutOfBounds
  | memoryMisaligned
  | internalInvariant
  /-- Execution reached a `trap` terminator and aborted. -/
  | trapped
  deriving Repr, DecidableEq

/-- Mask `val` to the canonical bit-width of `ty`. -/
def maskVal (ty : IntTy) (val : UInt64) : UInt64 :=
  val &&& ty.mask

/-- Sign-extend a value of width `ty` to 64 bits. -/
def sextToU64 (ty : IntTy) (val : UInt64) : UInt64 :=
  let m := val &&& ty.mask
  if (m &&& ty.signBit) != 0 then m ||| (~~~ty.mask) else m

/-- Total two's-complement signed less-than comparison at width `ty`. -/
def signedLt (ty : IntTy) (a b : UInt64) : Bool :=
  let sb := ty.signBit
  ((a &&& ty.mask) ^^^ sb) < ((b &&& ty.mask) ^^^ sb)

/-- Total arithmetic right shift at width `ty` with shift count masked by `ty.bitWidth - 1`. -/
def shrSVal (ty : IntTy) (a b : UInt64) : UInt64 :=
  let sh : UInt64 := (b.toUInt32 &&& ty.shiftMask).toUInt64
  let s := sextToU64 ty a
  if sh == 0 then
    s &&& ty.mask
  else if (s &&& 0x8000000000000000) != 0 then
    let shifted := s >>> sh
    let fillShift : UInt64 := 64 - sh
    let fill := (0xFFFFFFFFFFFFFFFF : UInt64) <<< fillShift
    (shifted ||| fill) &&& ty.mask
  else
    (s >>> sh) &&& ty.mask

/-- Evaluate a `MiniIR v2` binary operator at `opTy`. -/
def evalBinOpV2 (op : BinOpV2) (opTy : IntTy) (lhs rhs : UInt64) : UInt64 :=
  let a := maskVal opTy lhs
  let b := maskVal opTy rhs
  let sh : UInt64 := (b.toUInt32 &&& opTy.shiftMask).toUInt64
  match op with
  | .add  => maskVal opTy (a + b)
  | .sub  => maskVal opTy (a - b)
  | .and  => a &&& b
  | .or   => a ||| b
  | .xor  => a ^^^ b
  | .shl  => maskVal opTy (a <<< sh)
  | .shrU => maskVal opTy (a >>> sh)
  | .shrS => shrSVal opTy a b
  | .eq   => if a == b then 1 else 0
  | .ne   => if a != b then 1 else 0
  | .ltU  => if a < b then 1 else 0
  | .leU  => if a ≤ b then 1 else 0
  | .gtU  => if b < a then 1 else 0
  | .geU  => if b ≤ a then 1 else 0
  | .ltS  => if signedLt opTy a b then 1 else 0
  | .leS  => if !signedLt opTy b a then 1 else 0
  | .gtS  => if signedLt opTy b a then 1 else 0
  | .geS  => if !signedLt opTy a b then 1 else 0

/-- Evaluate a `MiniIR v2` explicit integer conversion. -/
def evalCastV2 (op : CastOp) (srcTy dstTy : IntTy) (val : UInt64) : UInt64 :=
  match op with
  | .zext    => maskVal dstTy (maskVal srcTy val)
  | .sext    => maskVal dstTy (sextToU64 srcTy val)
  | .trunc   => maskVal dstTy val
  | .bitcast => maskVal dstTy val

def castOpValid (op : CastOp) (srcTy dstTy : IntTy) : Bool :=
  match op with
  | .zext | .sext => decide (srcTy.bitWidth < dstTy.bitWidth)
  | .trunc        => decide (srcTy.bitWidth > dstTy.bitWidth)
  | .bitcast      => decide (srcTy.bitWidth = dstTy.bitWidth)

/-- Read `width` little-endian bytes from linear memory `mem` at aligned 32-bit address `addr`. -/
def memLoadLE (mem : List UInt8) (addr : UInt32) (width : MemWidth) :
    Except EvalErrorV2 UInt64 :=
  let n := width.bytes
  if addr.toNat % n != 0 then
    .error .memoryMisaligned
  else if n > mem.length || addr.toNat > mem.length - n then
    .error .memoryOutOfBounds
  else
    let a := addr.toNat
    let rec go (i : Nat) (acc : UInt64) : UInt64 :=
      if i < n then
        let byte := (mem.getD (a + i) 0).toUInt64
        let shift : UInt64 := UInt64.ofNat (i * 8)
        go (i + 1) (acc ||| (byte <<< shift))
      else
        acc
    .ok (go 0 0)

/-- Write `width` little-endian bytes to linear memory `mem` at aligned 32-bit address `addr`. -/
def memStoreLE (mem : List UInt8) (addr : UInt32) (width : MemWidth) (val : UInt64) :
    Except EvalErrorV2 (List UInt8) :=
  let n := width.bytes
  if addr.toNat % n != 0 then
    .error .memoryMisaligned
  else if n > mem.length || addr.toNat > mem.length - n then
    .error .memoryOutOfBounds
  else
    let a := addr.toNat
    let rec go (i : Nat) (cur : List UInt8) : List UInt8 :=
      if i < n then
        let shift : UInt64 := UInt64.ofNat (i * 8)
        let b : UInt8 := ((val >>> shift) &&& 0xFF).toUInt8
        go (i + 1) (cur.set (a + i) b)
      else
        cur
    .ok (go 0 mem)

def bindParams (numVals : Nat) (valueTypes : List IntTy) (params : List Nat) (vals : List UInt64) :
    Except EvalErrorV2 (List UInt64) :=
  if params.length != vals.length then
    .error .internalInvariant
  else
    let rec go : List Nat → List UInt64 → List UInt64 → Except EvalErrorV2 (List UInt64)
      | [], [], env => .ok env
      | p :: ps, v :: vs, env =>
          if p < env.length then
            match valueTypes[p]? with
            | some ty => go ps vs (env.set p (maskVal ty v))
            | none => .error .internalInvariant
          else
            .error .internalInvariant
      | _, _, _ => .error .internalInvariant
    go params vals (List.replicate numVals 0)

def gatherArgs (env : List UInt64) : List Nat → Except EvalErrorV2 (List UInt64)
  | [] => .ok []
  | id :: rest =>
      match env[id]? with
      | some v =>
          match gatherArgs env rest with
          | .ok vs => .ok (v :: vs)
          | .error e => .error e
      | none => .error .internalInvariant

/-- Static well-formedness of a `MiniIR v2` module (closed-scope SSA, typing, CFG, calls). -/
def isValidAsciiName (name : List UInt8) : Bool :=
  !name.isEmpty && name.all (fun b => 0x20 ≤ b.toNat && b.toNat ≤ 0x7E)

def checkEdgeArgs (f : FunctionV2) (defInBlock : List Bool) (target : Nat) (args : List Nat) : Bool :=
  match f.blocks[target]? with
  | none => false
  | some tb =>
      args.length == tb.params.length &&
      (args.zip tb.params).all (fun (a, p) =>
        match defInBlock[a]?, f.valueTypes[a]?, f.valueTypes[p]? with
        | some true, some ta, some tp => ta == tp
        | _, _, _ => false)

def checkCallArgs (m : ModuleV2) (f : FunctionV2) (defInBlock : List Bool)
    (callee : Nat) (args : List Nat) (dst : Nat) : Bool :=
  match m.functions[callee]?, f.valueTypes[dst]? with
  | some cf, some dt =>
      match cf.blocks[0]? with
      | none => false
      | some eb =>
          args.length == cf.paramCount &&
          args.length == eb.params.length &&
          dt == cf.retTy &&
          (args.zip eb.params).all (fun (a, p) =>
            match defInBlock[a]?, f.valueTypes[a]?, cf.valueTypes[p]? with
            | some true, some ta, some tp => ta == tp
            | _, _, _ => false)
  | _, _ => false

def validateBlockInstrs (m : ModuleV2) (f : FunctionV2) :
    List InstrV2 → List Bool → List Bool → Option (List Bool × List Bool)
  | [], defG, defB => some (defG, defB)
  | instr :: rest, defG, defB =>
      let n := f.valueTypes.length
      if defG.length != n || defB.length != n then none
      else
        match instr with
        | .const dst ty _ =>
            match defG[dst]?, f.valueTypes[dst]? with
            | some false, some dt =>
                if dt == ty then validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true)
                else none
            | _, _ => none
        | .copy dst src =>
            match defG[dst]?, defB[src]?, f.valueTypes[dst]?, f.valueTypes[src]? with
            | some false, some true, some dt, some st =>
                if dt == st then validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true)
                else none
            | _, _, _, _ => none
        | .binary dst op opTy lhs rhs =>
            match defG[dst]?, defB[lhs]?, defB[rhs]?, f.valueTypes[dst]?, f.valueTypes[lhs]?, f.valueTypes[rhs]? with
            | some false, some true, some true, some dt, some lt, some rt =>
                if lt == opTy && rt == opTy && dt == op.resultTy opTy then
                  validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true)
                else none
            | _, _, _, _, _, _ => none
        | .cast dst op srcTy dstTy src =>
            match defG[dst]?, defB[src]?, f.valueTypes[dst]?, f.valueTypes[src]? with
            | some false, some true, some dt, some st =>
                if castOpValid op srcTy dstTy && st == srcTy && dt == dstTy then
                  validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true)
                else none
            | _, _, _, _ => none
        | .load dst width _ dstTy addr =>
            if m.memSize == 0 then none
            else
              match defG[dst]?, defB[addr]?, f.valueTypes[dst]?, f.valueTypes[addr]? with
              | some false, some true, some dt, some aty =>
                  if aty == .u32 && width.bits ≤ dstTy.bitWidth && dt == dstTy then
                    validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true)
                  else none
              | _, _, _, _ => none
        | .store width addr val =>
            if m.memSize == 0 then none
            else
              match defB[addr]?, defB[val]?, f.valueTypes[addr]?, f.valueTypes[val]? with
              | some true, some true, some aty, some vty =>
                  if aty == .u32 && width.bits ≤ vty.bitWidth then
                    validateBlockInstrs m f rest defG defB
                  else none
              | _, _, _, _ => none
        | .call dst callee args =>
            match defG[dst]? with
            | some false =>
                if checkCallArgs m f defB callee args dst then
                  validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true)
                else none
            | _ => none

def validateBlockParams (numVals : Nat) :
    List Nat → List Bool → List Bool → Option (List Bool × List Bool)
  | [], defG, defB => some (defG, defB)
  | p :: ps, defG, defB =>
      if defG.length != numVals || defB.length != numVals then none
      else
        match defG[p]? with
        | some false => validateBlockParams numVals ps (defG.set p true) (defB.set p true)
        | _ => none

def validateSingleBlockV2 (m : ModuleV2) (f : FunctionV2) (b : BlockV2) (defG : List Bool) :
    Option (List Bool) :=
  let n := f.valueTypes.length
  match validateBlockParams n b.params defG (List.replicate n false) with
  | none => none
  | some (defG1, defB1) =>
      match validateBlockInstrs m f b.instrs defG1 defB1 with
      | none => none
      | some (defG2, defB2) =>
          let ok := match b.term with
            | .jump t args => checkEdgeArgs f defB2 t args
            | .brIf c tt ta et ea =>
                defB2[c]? == some true && checkEdgeArgs f defB2 tt ta && checkEdgeArgs f defB2 et ea
            | .ret v =>
                defB2[v]? == some true && f.valueTypes[v]? == some f.retTy
            -- Bit 0 is the trap flag, matching the Rust `flags & FEATURE_TRAP != 0`.
            | .trap =>
                m.featureFlags &&& 1 != 0
          if ok then some defG2 else none

def validateFunctionV2 (m : ModuleV2) (f : FunctionV2) : Bool :=
  if !isValidAsciiName f.name || f.blocks.isEmpty then false
  else match f.blocks[0]? with
    | none => false
    | some b0 =>
        if b0.params.length != f.paramCount then false
        else
          let rec go : List BlockV2 → List Bool → Bool
            | [], _ => true
            | b :: bs, defG =>
                match validateSingleBlockV2 m f b defG with
                | some defG' => go bs defG'
                | none => false
          go f.blocks (List.replicate f.valueTypes.length false)

def validateModuleV2 (m : ModuleV2) : Bool :=
  m.version == miniIrV2Version &&
  -- No flag bit outside the single allocated one (bit 0) may be set, which is the
  -- Rust `(feature_flags & !KNOWN_FEATURE_FLAGS) != 0` rejection (tightened to `Nat`).
  decide (m.featureFlags ≤ 1) &&
  !m.functions.isEmpty &&
  m.entryFunc < m.functions.length &&
  m.functions.all (validateFunctionV2 m)

/-- Unified fuel-bounded operational semantics for `MiniIR v2` (supports loops & recursion).
    Uses lexicographic measure `(fuel, stage, remInstrs.length)` with zero partiality axioms. -/
inductive EvalTarget where
  | block  (funcIdx : Nat) (blockIdx : Nat) (env : List UInt64)
  | instrs (funcIdx : Nat) (blockIdx : Nat) (remInstrs : List InstrV2) (env : List UInt64)

/-- Core fuel-bounded evaluator (`remFuel` returned is always `≤ fuel`). -/
def evalV2Core (m : ModuleV2) (fuel : Nat) (mem : List UInt8) :
    (t : EvalTarget) → Except EvalErrorV2 (UInt64 × List UInt8 × Nat)
  | .block funcIdx blockIdx env =>
      match m.functions[funcIdx]? with
      | none => .error .invalidFuncIndex
      | some f =>
          match f.blocks[blockIdx]? with
          | none => .error .internalInvariant
          | some b =>
              evalV2Core m fuel mem (.instrs funcIdx blockIdx b.instrs env)
  | .instrs funcIdx blockIdx [] env =>
      match m.functions[funcIdx]? with
      | none => .error .invalidFuncIndex
      | some f =>
          match f.blocks[blockIdx]? with
          | none => .error .internalInvariant
          | some b =>
              match b.term with
              | .ret val =>
                  match env[val]? with
                  | some v => .ok (maskVal f.retTy v, mem, fuel)
                  | none => .error .internalInvariant
              | .trap => .error .trapped
              | .jump target args =>
                  match fuel with
                  | 0 => .error .outOfFuel
                  | fuel' + 1 =>
                      match f.blocks[target]? with
                      | none => .error .internalInvariant
                      | some tb =>
                          match gatherArgs env args with
                          | .error e => .error e
                          | .ok nextArgs =>
                              match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                              | .error e => .error e
                              | .ok nextEnv => evalV2Core m fuel' mem (.block funcIdx target nextEnv)
              | .brIf cond tt ta et ea =>
                  match fuel with
                  | 0 => .error .outOfFuel
                  | fuel' + 1 =>
                      match env[cond]? with
                      | none => .error .internalInvariant
                      | some cv =>
                          let (target, edgeArgs) := if cv != 0 then (tt, ta) else (et, ea)
                          match f.blocks[target]? with
                          | none => .error .internalInvariant
                          | some tb =>
                              match gatherArgs env edgeArgs with
                              | .error e => .error e
                              | .ok nextArgs =>
                                  match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                  | .error e => .error e
                                  | .ok nextEnv => evalV2Core m fuel' mem (.block funcIdx target nextEnv)
  | .instrs funcIdx blockIdx (instr :: rest) env =>
      match instr with
      | .const dst ty val =>
          if dst < env.length then
            evalV2Core m fuel mem (.instrs funcIdx blockIdx rest (env.set dst (maskVal ty val)))
          else .error .internalInvariant
      | .copy dst src =>
          match env[src]? with
          | some v =>
              if dst < env.length then
                evalV2Core m fuel mem (.instrs funcIdx blockIdx rest (env.set dst v))
              else .error .internalInvariant
          | none => .error .internalInvariant
      | .binary dst op opTy lhs rhs =>
          match env[lhs]?, env[rhs]? with
          | some lv, some rv =>
              if dst < env.length then
                evalV2Core m fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalBinOpV2 op opTy lv rv)))
              else .error .internalInvariant
          | _, _ => .error .internalInvariant
      | .cast dst op srcTy dstTy src =>
          match env[src]? with
          | some sv =>
              if dst < env.length then
                evalV2Core m fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalCastV2 op srcTy dstTy sv)))
              else .error .internalInvariant
          | none => .error .internalInvariant
      | .load dst width signed dstTy addr =>
          match env[addr]? with
          | some av =>
              if dst < env.length then
                match memLoadLE mem av.toUInt32 width with
                | .error e => .error e
                | .ok raw =>
                    let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                    evalV2Core m fuel mem (.instrs funcIdx blockIdx rest (env.set dst loaded))
              else .error .internalInvariant
          | none => .error .internalInvariant
      | .store width addr val =>
          match env[addr]?, env[val]? with
          | some av, some vv =>
              match memStoreLE mem av.toUInt32 width vv with
              | .error e => .error e
              | .ok mem' => evalV2Core m fuel mem' (.instrs funcIdx blockIdx rest env)
          | _, _ => .error .internalInvariant
      | .call dst callee args =>
          if dst < env.length then
            match gatherArgs env args with
            | .error e => .error e
            | .ok callArgs =>
                match fuel with
                | 0 => .error .outOfFuel
                | fuel' + 1 =>
                    match m.functions[callee]? with
                    | none => .error .invalidFuncIndex
                    | some cf =>
                        match cf.blocks[0]? with
                        | none => .error .invalidModule
                        | some cb0 =>
                            match bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                            | .error e => .error e
                            | .ok cenv =>
                                match evalV2Core m fuel' mem (.block callee 0 cenv) with
                                | .error e => .error e
                                | .ok (retVal, mem2, remFuel) =>
                                    evalV2Core m (min remFuel fuel') mem2 (.instrs funcIdx blockIdx rest (env.set dst retVal))
          else .error .internalInvariant
termination_by t => (fuel, match t with | .block _ _ _ => 1 | .instrs _ _ _ _ => 0, match t with | .block _ _ _ => 0 | .instrs _ _ rem _ => rem.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

def evalFuncV2 (m : ModuleV2) (funcIdx : Nat) (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    Except EvalErrorV2 (UInt64 × List UInt8 × Nat) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
      match m.functions[funcIdx]? with
      | none => .error .invalidFuncIndex
      | some f =>
          match f.blocks[0]? with
          | none => .error .invalidModule
          | some b0 =>
              match bindParams f.valueTypes.length f.valueTypes b0.params args with
              | .error e => .error e
              | .ok env => evalV2Core m fuel' mem (.block funcIdx 0 env)

/-- Top-level `MiniIR v2` module invocation semantics matching `magnetite_ir_v2::eval_v2_module`. -/
def evalModuleV2 (m : ModuleV2) (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    Except EvalErrorV2 (UInt64 × List UInt8) :=
  if !validateModuleV2 m then
    .error .invalidModule
  else
    match m.functions[funcIdx]? with
    | none => .error .invalidFuncIndex
    | some f =>
        if args.length != f.paramCount then
          .error .arityMismatch
        else if initMem.length != m.memSize then
          .error .memorySizeMismatch
        else
          match evalFuncV2 m funcIdx args initMem fuel with
          | .error e => .error e
          | .ok (val, finalMem, _) => .ok (val, finalMem)

/-- Exact peak active call-stack weight along an `evalV2Core` execution, parameterized by
    `frameWeight : Nat → Nat` (weight of one activation frame of function `fi`).
    - Setting `frameWeight := fun _ => 1` computes exact peak active call depth (`1` for any leaf
      function regardless of loop iteration count; `n + 1` for recursion depth `n`).
    - Setting `frameWeight := fun fi => frameBytes(fi)` computes exact peak stack bytes needed.
    Intra-function jumps and loop branches consume zero stack weight; sequential calls reuse stack
    space via `max`. -/
def evalV2CorePeak (frameWeight : Nat → Nat) (m : ModuleV2) (fuel : Nat) (mem : List UInt8) :
    (t : EvalTarget) → Nat
  | .block funcIdx blockIdx env =>
      match m.functions[funcIdx]? with
      | none => 0
      | some f =>
          match f.blocks[blockIdx]? with
          | none => 0
          | some b =>
              evalV2CorePeak frameWeight m fuel mem (.instrs funcIdx blockIdx b.instrs env)
  | .instrs funcIdx blockIdx [] env =>
      match m.functions[funcIdx]? with
      | none => 0
      | some f =>
          match f.blocks[blockIdx]? with
          | none => 0
          | some b =>
              match b.term with
              | .ret _ => 0
              | .trap => 0
              | .jump target args =>
                  match fuel with
                  | 0 => 0
                  | fuel' + 1 =>
                      match f.blocks[target]? with
                      | none => 0
                      | some tb =>
                          match gatherArgs env args with
                          | .error _ => 0
                          | .ok nextArgs =>
                              match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                              | .error _ => 0
                              | .ok nextEnv => evalV2CorePeak frameWeight m fuel' mem (.block funcIdx target nextEnv)
              | .brIf cond tt ta et ea =>
                  match fuel with
                  | 0 => 0
                  | fuel' + 1 =>
                      match env[cond]? with
                      | none => 0
                      | some cv =>
                          let (target, edgeArgs) := if cv != 0 then (tt, ta) else (et, ea)
                          match f.blocks[target]? with
                          | none => 0
                          | some tb =>
                              match gatherArgs env edgeArgs with
                              | .error _ => 0
                              | .ok nextArgs =>
                                  match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                  | .error _ => 0
                                  | .ok nextEnv => evalV2CorePeak frameWeight m fuel' mem (.block funcIdx target nextEnv)
  | .instrs funcIdx blockIdx (instr :: rest) env =>
      match instr with
      | .const dst ty val =>
          if dst < env.length then
            evalV2CorePeak frameWeight m fuel mem (.instrs funcIdx blockIdx rest (env.set dst (maskVal ty val)))
          else 0
      | .copy dst src =>
          match env[src]? with
          | some v =>
              if dst < env.length then
                evalV2CorePeak frameWeight m fuel mem (.instrs funcIdx blockIdx rest (env.set dst v))
              else 0
          | none => 0
      | .binary dst op opTy lhs rhs =>
          match env[lhs]?, env[rhs]? with
          | some lv, some rv =>
              if dst < env.length then
                evalV2CorePeak frameWeight m fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalBinOpV2 op opTy lv rv)))
              else 0
          | _, _ => 0
      | .cast dst op srcTy dstTy src =>
          match env[src]? with
          | some sv =>
              if dst < env.length then
                evalV2CorePeak frameWeight m fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalCastV2 op srcTy dstTy sv)))
              else 0
          | none => 0
      | .load dst width signed dstTy addr =>
          match env[addr]? with
          | some av =>
              if dst < env.length then
                match memLoadLE mem av.toUInt32 width with
                | .error _ => 0
                | .ok raw =>
                    let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                    evalV2CorePeak frameWeight m fuel mem (.instrs funcIdx blockIdx rest (env.set dst loaded))
              else 0
          | none => 0
      | .store width addr val =>
          match env[addr]?, env[val]? with
          | some av, some vv =>
              match memStoreLE mem av.toUInt32 width vv with
              | .error _ => 0
              | .ok mem' => evalV2CorePeak frameWeight m fuel mem' (.instrs funcIdx blockIdx rest env)
          | _, _ => 0
      | .call dst callee args =>
          if dst < env.length then
            match gatherArgs env args with
            | .error _ => 0
            | .ok callArgs =>
                match fuel with
                | 0 => 0
                | fuel' + 1 =>
                    match m.functions[callee]? with
                    | none => 0
                    | some cf =>
                        match cf.blocks[0]? with
                        | none => 0
                        | some cb0 =>
                            match bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                            | .error _ => 0
                            | .ok cenv =>
                                match evalV2Core m fuel' mem (.block callee 0 cenv) with
                                | .error .trapped =>
                                    frameWeight callee + evalV2CorePeak frameWeight m fuel' mem (.block callee 0 cenv)
                                | .error _ => 0
                                | .ok (retVal, mem2, remFuel) =>
                                    max (frameWeight callee + evalV2CorePeak frameWeight m fuel' mem (.block callee 0 cenv))
                                        (evalV2CorePeak frameWeight m (min remFuel fuel') mem2 (.instrs funcIdx blockIdx rest (env.set dst retVal)))
          else 0
termination_by t => (fuel, match t with | .block _ _ _ => 1 | .instrs _ _ _ _ => 0, match t with | .block _ _ _ => 0 | .instrs _ _ rem _ => rem.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-- Exact peak active call-stack weight for invoking `funcIdx` (including `funcIdx`'s own frame). -/
def evalFuncV2Peak (frameWeight : Nat → Nat) (m : ModuleV2) (funcIdx : Nat)
    (args : List UInt64) (mem : List UInt8) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
      match m.functions[funcIdx]? with
      | none => 0
      | some f =>
          match f.blocks[0]? with
          | none => 0
          | some b0 =>
              match bindParams f.valueTypes.length f.valueTypes b0.params args with
              | .error _ => 0
              | .ok env => frameWeight funcIdx + evalV2CorePeak frameWeight m fuel' mem (.block funcIdx 0 env)

/-- Target-independent peak active call depth of a `MiniIR v2` execution (`1` for any leaf
    function regardless of loop iteration count; `n + 1` for recursion depth `n`). -/
def evalModuleV2CallDepth (m : ModuleV2) (funcIdx : Nat)
    (args : List UInt64) (initMem : List UInt8) (fuel : Nat) : Nat :=
  evalFuncV2Peak (fun _ => 1) m funcIdx args initMem fuel

private theorem evalV2CorePeak_mono_aux {w1 w2 : Nat → Nat} (m : ModuleV2)
    (hle : ∀ fi, fi < m.functions.length → w1 fi ≤ w2 fi) :
    ∀ (fuel : Nat),
      (∀ fi bi rem env mem,
        evalV2CorePeak w1 m fuel mem (.instrs fi bi rem env) ≤
        evalV2CorePeak w2 m fuel mem (.instrs fi bi rem env)) ∧
      (∀ fi bi env mem,
        evalV2CorePeak w1 m fuel mem (.block fi bi env) ≤
        evalV2CorePeak w2 m fuel mem (.block fi bi env)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihF =>
      have hInstrs : ∀ fi bi rem env mem,
          evalV2CorePeak w1 m fuel mem (.instrs fi bi rem env) ≤
          evalV2CorePeak w2 m fuel mem (.instrs fi bi rem env) := by
        intro fi bi rem
        induction rem with
        | nil =>
            intro env mem
            rw [evalV2CorePeak, evalV2CorePeak]
            cases m.functions[fi]? with
            | none => exact Nat.le_refl 0
            | some f =>
                dsimp only
                cases f.blocks[bi]? with
                | none => exact Nat.le_refl 0
                | some b =>
                    dsimp only
                    cases b.term with
                    | ret _ => exact Nat.le_refl 0
                    | trap => exact Nat.le_refl 0
                    | jump target args =>
                        cases fuel with
                        | zero => exact Nat.le_refl 0
                        | succ fuel' =>
                            dsimp only
                            cases f.blocks[target]? with
                            | none => exact Nat.le_refl 0
                            | some tb =>
                                dsimp only
                                cases gatherArgs env args with
                                | error _ => exact Nat.le_refl 0
                                | ok nextArgs =>
                                    dsimp only
                                    cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                    | error _ => exact Nat.le_refl 0
                                    | ok nextEnv => exact (ihF fuel' (by omega)).2 fi target nextEnv mem
                    | brIf cond tt ta et ea =>
                        cases fuel with
                        | zero => exact Nat.le_refl 0
                        | succ fuel' =>
                            dsimp only
                            cases env[cond]? with
                            | none => exact Nat.le_refl 0
                            | some cv =>
                                dsimp only
                                cases (cv != 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
                                · cases f.blocks[et]? with
                                  | none => exact Nat.le_refl 0
                                  | some tb =>
                                      dsimp only
                                      cases gatherArgs env ea with
                                      | error _ => exact Nat.le_refl 0
                                      | ok nextArgs =>
                                          dsimp only
                                          cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error _ => exact Nat.le_refl 0
                                          | ok nextEnv => exact (ihF fuel' (by omega)).2 fi et nextEnv mem
                                · cases f.blocks[tt]? with
                                  | none => exact Nat.le_refl 0
                                  | some tb =>
                                      dsimp only
                                      cases gatherArgs env ta with
                                      | error _ => exact Nat.le_refl 0
                                      | ok nextArgs =>
                                          dsimp only
                                          cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error _ => exact Nat.le_refl 0
                                          | ok nextEnv => exact (ihF fuel' (by omega)).2 fi tt nextEnv mem
        | cons instr rest ihR =>
            intro env mem
            rw [evalV2CorePeak.eq_def, evalV2CorePeak.eq_def]
            dsimp only
            cases instr with
            | const dst ty val =>
                dsimp only; split
                · exact ihR _ mem
                · exact Nat.le_refl 0
            | copy dst src =>
                dsimp only
                cases env[src]? with
                | none => exact Nat.le_refl 0
                | some v =>
                    dsimp only; split
                    · exact ihR _ mem
                    · exact Nat.le_refl 0
            | binary dst op opTy lhs rhs =>
                dsimp only
                cases env[lhs]? <;> cases env[rhs]? <;> try exact Nat.le_refl 0
                dsimp only; split
                · exact ihR _ mem
                · exact Nat.le_refl 0
            | cast dst op srcTy dstTy src =>
                dsimp only
                cases env[src]? with
                | none => exact Nat.le_refl 0
                | some sv =>
                    dsimp only; split
                    · exact ihR _ mem
                    · exact Nat.le_refl 0
            | load dst width signed dstTy addr =>
                dsimp only
                cases env[addr]? with
                | none => exact Nat.le_refl 0
                | some av =>
                    dsimp only; split
                    · cases memLoadLE mem av.toUInt32 width with
                      | error _ => exact Nat.le_refl 0
                      | ok raw => exact ihR _ mem
                    · exact Nat.le_refl 0
            | store width addr val =>
                dsimp only
                cases env[addr]? <;> cases env[val]? <;> try exact Nat.le_refl 0
                dsimp only
                cases memStoreLE mem _ width _ with
                | error _ => exact Nat.le_refl 0
                | ok mem' => exact ihR env mem'
            | call dst callee args =>
                dsimp only; split
                · cases gatherArgs env args with
                  | error _ => exact Nat.le_refl 0
                  | ok callArgs =>
                      dsimp only
                      cases fuel with
                      | zero => exact Nat.le_refl 0
                      | succ fuel' =>
                          dsimp only
                          cases hcf : m.functions[callee]? with
                          | none => exact Nat.le_refl 0
                          | some cf =>
                              dsimp only
                              cases cf.blocks[0]? with
                              | none => exact Nat.le_refl 0
                              | some cb0 =>
                                  dsimp only
                                  cases bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                  | error _ => exact Nat.le_refl 0
                                  | ok cenv =>
                                      dsimp only
                                      cases evalV2Core m fuel' mem (.block callee 0 cenv) with
                                      | error e =>
                                          cases e with
                                          | trapped =>
                                              dsimp only
                                              have hlt : callee < m.functions.length := (List.getElem?_eq_some_iff.mp hcf).1
                                              exact Nat.add_le_add (hle callee hlt) ((ihF fuel' (by omega)).2 callee 0 cenv mem)
                                          | _ => exact Nat.le_refl 0
                                      | ok res =>
                                          rcases res with ⟨retVal, mem2, remFuel⟩
                                          dsimp only
                                          have hlt : callee < m.functions.length := (List.getElem?_eq_some_iff.mp hcf).1
                                          have hw := hle callee hlt
                                          have h1 := (ihF fuel' (by omega)).2 callee 0 cenv mem
                                          have h2 := (ihF (min remFuel fuel') (by omega)).1 fi bi rest (env.set dst retVal) mem2
                                          exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add hw h1) (Nat.le_max_left _ _),
                                            Nat.le_trans h2 (Nat.le_max_right _ _)⟩
                · exact Nat.le_refl 0
      refine ⟨hInstrs, fun fi bi env mem => ?_⟩
      rw [evalV2CorePeak, evalV2CorePeak]
      cases m.functions[fi]? with
      | none => exact Nat.le_refl 0
      | some f =>
          dsimp only
          cases f.blocks[bi]? with
          | none => exact Nat.le_refl 0
          | some b => exact hInstrs fi bi b.instrs env mem

theorem evalFuncV2Peak_mono {w1 w2 : Nat → Nat} {m : ModuleV2}
    (hle : ∀ fi, fi < m.functions.length → w1 fi ≤ w2 fi)
    (fi : Nat) (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak w1 m fi args mem fuel ≤ evalFuncV2Peak w2 m fi args mem fuel := by
  unfold evalFuncV2Peak
  cases fuel with
  | zero => exact Nat.le_refl 0
  | succ fuel' =>
      dsimp only
      cases hf : m.functions[fi]? with
      | none => exact Nat.le_refl 0
      | some f =>
          dsimp only
          cases f.blocks[0]? with
          | none => exact Nat.le_refl 0
          | some b0 =>
              dsimp only
              cases bindParams f.valueTypes.length f.valueTypes b0.params args with
              | error _ => exact Nat.le_refl 0
              | ok env =>
                  have hlt : fi < m.functions.length := (List.getElem?_eq_some_iff.mp hf).1
                  exact Nat.add_le_add (hle fi hlt) ((evalV2CorePeak_mono_aux m hle fuel').2 fi 0 env mem)

private theorem evalV2CorePeak_mul_aux (w : Nat → Nat) (c : Nat) (m : ModuleV2) :
    ∀ (fuel : Nat),
      (∀ fi bi rem env mem,
        evalV2CorePeak (fun i => w i * c) m fuel mem (.instrs fi bi rem env) =
        evalV2CorePeak w m fuel mem (.instrs fi bi rem env) * c) ∧
      (∀ fi bi env mem,
        evalV2CorePeak (fun i => w i * c) m fuel mem (.block fi bi env) =
        evalV2CorePeak w m fuel mem (.block fi bi env) * c) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihF =>
      have hInstrs : ∀ fi bi rem env mem,
          evalV2CorePeak (fun i => w i * c) m fuel mem (.instrs fi bi rem env) =
          evalV2CorePeak w m fuel mem (.instrs fi bi rem env) * c := by
        intro fi bi rem
        induction rem with
        | nil =>
            intro env mem
            rw [evalV2CorePeak, evalV2CorePeak]
            cases m.functions[fi]? with
            | none => simp
            | some f =>
                dsimp only
                cases f.blocks[bi]? with
                | none => simp
                | some b =>
                    dsimp only
                    cases b.term with
                    | ret _ => simp
                    | trap => simp
                    | jump target args =>
                        cases fuel with
                        | zero => simp
                        | succ fuel' =>
                            dsimp only
                            cases f.blocks[target]? with
                            | none => simp
                            | some tb =>
                                dsimp only
                                cases gatherArgs env args with
                                | error _ => simp
                                | ok nextArgs =>
                                    dsimp only
                                    cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                    | error _ => simp
                                    | ok nextEnv => exact (ihF fuel' (by omega)).2 fi target nextEnv mem
                    | brIf cond tt ta et ea =>
                        cases fuel with
                        | zero => simp
                        | succ fuel' =>
                            dsimp only
                            cases env[cond]? with
                            | none => simp
                            | some cv =>
                                dsimp only
                                cases (cv != 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
                                · cases f.blocks[et]? with
                                  | none => simp
                                  | some tb =>
                                      dsimp only
                                      cases gatherArgs env ea with
                                      | error _ => simp
                                      | ok nextArgs =>
                                          dsimp only
                                          cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error _ => simp
                                          | ok nextEnv => exact (ihF fuel' (by omega)).2 fi et nextEnv mem
                                · cases f.blocks[tt]? with
                                  | none => simp
                                  | some tb =>
                                      dsimp only
                                      cases gatherArgs env ta with
                                      | error _ => simp
                                      | ok nextArgs =>
                                          dsimp only
                                          cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error _ => simp
                                          | ok nextEnv => exact (ihF fuel' (by omega)).2 fi tt nextEnv mem
        | cons instr rest ihR =>
            intro env mem
            rw [evalV2CorePeak.eq_def, evalV2CorePeak.eq_def]
            dsimp only
            cases instr with
            | const dst ty val =>
                dsimp only; split
                · exact ihR _ mem
                · simp
            | copy dst src =>
                dsimp only
                cases env[src]? with
                | none => simp
                | some v =>
                    dsimp only; split
                    · exact ihR _ mem
                    · simp
            | binary dst op opTy lhs rhs =>
                dsimp only
                cases env[lhs]? <;> cases env[rhs]? <;> try simp
                split
                · exact ihR _ mem
                · simp
            | cast dst op srcTy dstTy src =>
                dsimp only
                cases env[src]? with
                | none => simp
                | some sv =>
                    dsimp only; split
                    · exact ihR _ mem
                    · simp
            | load dst width signed dstTy addr =>
                dsimp only
                cases env[addr]? with
                | none => simp
                | some av =>
                    dsimp only; split
                    · cases memLoadLE mem av.toUInt32 width with
                      | error _ => simp
                      | ok raw => exact ihR _ mem
                    · simp
            | store width addr val =>
                dsimp only
                cases env[addr]? <;> cases env[val]? <;> try simp
                cases memStoreLE mem _ width _ with
                | error _ => simp
                | ok mem' => exact ihR env mem'
            | call dst callee args =>
                dsimp only; split
                · cases gatherArgs env args with
                  | error _ => simp
                  | ok callArgs =>
                      dsimp only
                      cases fuel with
                      | zero => simp
                      | succ fuel' =>
                          dsimp only
                          cases m.functions[callee]? with
                          | none => simp
                          | some cf =>
                              dsimp only
                              cases cf.blocks[0]? with
                              | none => simp
                              | some cb0 =>
                                  dsimp only
                                  cases bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                  | error _ => simp
                                  | ok cenv =>
                                      dsimp only
                                      cases evalV2Core m fuel' mem (.block callee 0 cenv) with
                                      | error e =>
                                          cases e with
                                          | trapped =>
                                              dsimp only
                                              rw [(ihF fuel' (by omega)).2 callee 0 cenv mem, ← Nat.add_mul]
                                          | _ => simp
                                      | ok res =>
                                          rcases res with ⟨retVal, mem2, remFuel⟩
                                          dsimp only
                                          rw [(ihF fuel' (by omega)).2 callee 0 cenv mem,
                                            (ihF (min remFuel fuel') (by omega)).1 fi bi rest (env.set dst retVal) mem2,
                                            ← Nat.add_mul]
                                          by_cases hle : w callee + evalV2CorePeak w m fuel' mem (.block callee 0 cenv) ≤
                                              evalV2CorePeak w m (min remFuel fuel') mem2 (.instrs fi bi rest (env.set dst retVal))
                                          · rw [Nat.max_eq_right hle, Nat.max_eq_right (Nat.mul_le_mul_right c hle)]
                                          · have hge : evalV2CorePeak w m (min remFuel fuel') mem2 (.instrs fi bi rest (env.set dst retVal)) ≤
                                                w callee + evalV2CorePeak w m fuel' mem (.block callee 0 cenv) := by omega
                                            rw [Nat.max_eq_left hge, Nat.max_eq_left (Nat.mul_le_mul_right c hge)]
                · simp
      refine ⟨hInstrs, fun fi bi env mem => ?_⟩
      rw [evalV2CorePeak, evalV2CorePeak]
      cases m.functions[fi]? with
      | none => simp
      | some f =>
          dsimp only
          cases f.blocks[bi]? with
          | none => simp
          | some b => exact hInstrs fi bi b.instrs env mem

theorem evalFuncV2Peak_mul (w : Nat → Nat) (c : Nat) (m : ModuleV2)
    (fi : Nat) (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak (fun i => w i * c) m fi args mem fuel =
    evalFuncV2Peak w m fi args mem fuel * c := by
  unfold evalFuncV2Peak
  cases fuel with
  | zero => simp
  | succ fuel' =>
      dsimp only
      cases m.functions[fi]? with
      | none => simp
      | some f =>
          dsimp only
          cases f.blocks[0]? with
          | none => simp
          | some b0 =>
              dsimp only
              cases bindParams f.valueTypes.length f.valueTypes b0.params args with
              | error _ => simp
              | ok env =>
                  dsimp only
                  rw [(evalV2CorePeak_mul_aux w c m fuel').2 fi 0 env mem, ← Nat.add_mul]

theorem evalFuncV2Peak_le_callDepth_mul {w : Nat → Nat} {bound : Nat} {m : ModuleV2}
    (hBound : ∀ fi, fi < m.functions.length → w fi ≤ bound)
    (fi : Nat) (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak w m fi args mem fuel ≤ evalModuleV2CallDepth m fi args mem fuel * bound := by
  have h1 := evalFuncV2Peak_mono (w1 := w) (w2 := fun _ => 1 * bound)
    (fun i hi => by simpa using hBound i hi) fi args mem fuel
  rw [evalFuncV2Peak_mul (fun _ => 1) bound] at h1
  exact h1

/-! ### Static Peak-Stack and Call-Depth Bounds for Acyclic (Non-Recursive) Call Graphs -/

/-- Direct static callees invoked by instructions in a basic block. -/
def blockDirectCallees (b : BlockV2) : List Nat :=
  b.instrs.filterMap fun
    | .call _ callee _ => some callee
    | _ => none

/-- Direct static callees invoked anywhere in a function. -/
def funcDirectCallees (f : FunctionV2) : List Nat :=
  f.blocks.flatMap blockDirectCallees

/-- Maximum of `f c` across a callee list, returning `none` if any callee returns `none`. -/
def maxOptionNat (f : Nat → Option Nat) : List Nat → Option Nat
  | [] => some 0
  | c :: cs =>
      match f c, maxOptionNat f cs with
      | some d1, some d2 => some (max d1 d2)
      | _, _ => none

/-- Fuel-bounded static worst-case peak call-stack weight starting at function `fi`.
    Returns `none` if any reachable call chain exceeds `limit` functions (in particular, if
    a recursive cycle is reachable) or references an out-of-bounds function index. -/
def staticPeakStackAux (w : Nat → Nat) (m : ModuleV2) : Nat → Nat → Option Nat
  | 0, _ => none
  | limit + 1, fi =>
      match m.functions[fi]? with
      | none => none
      | some f =>
          match maxOptionNat (staticPeakStackAux w m limit) (funcDirectCallees f) with
          | some sub => some (w fi + sub)
          | none => none

/-- Static worst-case peak active call-stack weight for any non-recursive (acyclic) call graph
    rooted at `fi`. Because an acyclic graph on `m.functions.length` functions has longest path
    length at most `m.functions.length`, this succeeds for every acyclic call graph regardless of
    function numbering order and returns `none` iff a recursive cycle (or invalid callee) is
    statically reachable from `fi`. -/
def staticPeakStack (w : Nat → Nat) (m : ModuleV2) (fi : Nat) : Option Nat :=
  staticPeakStackAux w m m.functions.length fi

/-- Target-independent static maximum call depth rooted at `fi` (`some d` iff the reachable
    static call graph is acyclic and well-indexed, with `d ≤ m.functions.length`). -/
def staticCallDepth (m : ModuleV2) (fi : Nat) : Option Nat :=
  staticPeakStack (fun _ => 1) m fi

private theorem maxOptionNat_mem {f : Nat → Option Nat} {cs : List Nat} {bound : Nat}
    (h : maxOptionNat f cs = some bound) {c : Nat} (hc : c ∈ cs) :
    ∃ d, f c = some d ∧ d ≤ bound := by
  induction cs generalizing bound with
  | nil => cases hc
  | cons a rest ih =>
      simp only [maxOptionNat] at h
      cases hfa : f a with
      | none => rw [hfa] at h; cases h
      | some d1 =>
          cases hfr : maxOptionNat f rest with
          | none => rw [hfa, hfr] at h; cases h
          | some d2 =>
              rw [hfa, hfr] at h; cases h
              rcases List.mem_cons.mp hc with rfl | hmem
              · exact ⟨d1, hfa, Nat.le_max_left _ _⟩
              · rcases ih hfr hmem with ⟨d, hfd, hle⟩
                exact ⟨d, hfd, Nat.le_trans hle (Nat.le_max_right _ _)⟩

private theorem mem_funcDirectCallees_of_call {f : FunctionV2} {bi : Nat} {b : BlockV2}
    {dst callee : Nat} {args : List Nat}
    (hb : f.blocks[bi]? = some b)
    (hin : InstrV2.call dst callee args ∈ b.instrs) :
    callee ∈ funcDirectCallees f := by
  unfold funcDirectCallees
  rw [List.mem_flatMap]
  refine ⟨b, List.mem_of_getElem? hb, ?_⟩
  unfold blockDirectCallees
  rw [List.mem_filterMap]
  exact ⟨.call dst callee args, hin, rfl⟩

private theorem evalV2CorePeak_le_of_callees_bounded (w : Nat → Nat) (m : ModuleV2)
    {fi sub : Nat} {f : FunctionV2}
    (hf : m.functions[fi]? = some f)
    (hCallees : ∀ c, c ∈ funcDirectCallees f →
      ∀ (cargs : List UInt64) (cmem : List UInt8) (cfuel : Nat),
        evalFuncV2Peak w m c cargs cmem cfuel ≤ sub) :
    ∀ (fuel : Nat),
      (∀ bi b rem env mem,
        f.blocks[bi]? = some b →
        (∀ ins, ins ∈ rem → ins ∈ b.instrs) →
        evalV2CorePeak w m fuel mem (.instrs fi bi rem env) ≤ sub) ∧
      (∀ bi env mem,
        evalV2CorePeak w m fuel mem (.block fi bi env) ≤ sub) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihF =>
      have hInstrs : ∀ bi b rem env mem,
          f.blocks[bi]? = some b →
          (∀ ins, ins ∈ rem → ins ∈ b.instrs) →
          evalV2CorePeak w m fuel mem (.instrs fi bi rem env) ≤ sub := by
        intro bi b rem
        induction rem with
        | nil =>
            intro env mem hb _
            rw [evalV2CorePeak, hf]
            dsimp only
            rw [hb]
            dsimp only
            cases b.term with
            | ret _ => exact Nat.zero_le sub
            | trap => exact Nat.zero_le sub
            | jump target args =>
                cases fuel with
                | zero => exact Nat.zero_le sub
                | succ fuel' =>
                    dsimp only
                    cases f.blocks[target]? with
                    | none => exact Nat.zero_le sub
                    | some tb =>
                        dsimp only
                        cases gatherArgs env args with
                        | error _ => exact Nat.zero_le sub
                        | ok nextArgs =>
                            dsimp only
                            cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                            | error _ => exact Nat.zero_le sub
                            | ok nextEnv => exact (ihF fuel' (by omega)).2 target nextEnv mem
            | brIf cond tt ta et ea =>
                cases fuel with
                | zero => exact Nat.zero_le sub
                | succ fuel' =>
                    dsimp only
                    cases env[cond]? with
                    | none => exact Nat.zero_le sub
                    | some cv =>
                        dsimp only
                        cases (cv != 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
                        · cases f.blocks[et]? with
                          | none => exact Nat.zero_le sub
                          | some tb =>
                              dsimp only
                              cases gatherArgs env ea with
                              | error _ => exact Nat.zero_le sub
                              | ok nextArgs =>
                                  dsimp only
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                  | error _ => exact Nat.zero_le sub
                                  | ok nextEnv => exact (ihF fuel' (by omega)).2 et nextEnv mem
                        · cases f.blocks[tt]? with
                          | none => exact Nat.zero_le sub
                          | some tb =>
                              dsimp only
                              cases gatherArgs env ta with
                              | error _ => exact Nat.zero_le sub
                              | ok nextArgs =>
                                  dsimp only
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                  | error _ => exact Nat.zero_le sub
                                  | ok nextEnv => exact (ihF fuel' (by omega)).2 tt nextEnv mem
        | cons instr rest ihR =>
            intro env mem hb hsub
            have hsubRest : ∀ ins, ins ∈ rest → ins ∈ b.instrs :=
              fun ins hins => hsub ins (List.mem_cons_of_mem instr hins)
            rw [evalV2CorePeak.eq_def]
            dsimp only
            cases instr with
            | const dst ty val =>
                dsimp only; split
                · exact ihR _ mem hb hsubRest
                · exact Nat.zero_le sub
            | copy dst src =>
                dsimp only
                cases env[src]? with
                | none => exact Nat.zero_le sub
                | some v =>
                    dsimp only; split
                    · exact ihR _ mem hb hsubRest
                    · exact Nat.zero_le sub
            | binary dst op opTy lhs rhs =>
                dsimp only
                cases env[lhs]? <;> cases env[rhs]? <;> try exact Nat.zero_le sub
                dsimp only; split
                · exact ihR _ mem hb hsubRest
                · exact Nat.zero_le sub
            | cast dst op srcTy dstTy src =>
                dsimp only
                cases env[src]? with
                | none => exact Nat.zero_le sub
                | some sv =>
                    dsimp only; split
                    · exact ihR _ mem hb hsubRest
                    · exact Nat.zero_le sub
            | load dst width signed dstTy addr =>
                dsimp only
                cases env[addr]? with
                | none => exact Nat.zero_le sub
                | some av =>
                    dsimp only; split
                    · cases memLoadLE mem av.toUInt32 width with
                      | error _ => exact Nat.zero_le sub
                      | ok raw => exact ihR _ mem hb hsubRest
                    · exact Nat.zero_le sub
            | store width addr val =>
                dsimp only
                cases env[addr]? <;> cases env[val]? <;> try exact Nat.zero_le sub
                dsimp only
                cases memStoreLE mem _ width _ with
                | error _ => exact Nat.zero_le sub
                | ok mem' => exact ihR env mem' hb hsubRest
            | call dst callee args =>
                dsimp only; split
                · cases gatherArgs env args with
                  | error _ => exact Nat.zero_le sub
                  | ok callArgs =>
                      dsimp only
                      cases fuel with
                      | zero => exact Nat.zero_le sub
                      | succ fuel' =>
                          dsimp only
                          cases hcf : m.functions[callee]? with
                          | none => exact Nat.zero_le sub
                          | some cf =>
                              dsimp only
                              cases hcb0 : cf.blocks[0]? with
                              | none => exact Nat.zero_le sub
                              | some cb0 =>
                                  dsimp only
                                  cases hbind : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                  | error _ => exact Nat.zero_le sub
                                  | ok cenv =>
                                      dsimp only
                                      cases evalV2Core m fuel' mem (.block callee 0 cenv) with
                                      | error e =>
                                          cases e with
                                          | trapped =>
                                              dsimp only
                                              have hMemCallee : callee ∈ funcDirectCallees f :=
                                                mem_funcDirectCallees_of_call hb (hsub _ (List.mem_cons_self ..))
                                              have hfp := hCallees callee hMemCallee callArgs mem (fuel' + 1)
                                              unfold evalFuncV2Peak at hfp
                                              rw [hcf] at hfp; dsimp only at hfp
                                              rw [hcb0] at hfp; dsimp only at hfp
                                              rw [hbind] at hfp; dsimp only at hfp
                                              exact hfp
                                          | _ => exact Nat.zero_le sub
                                      | ok res =>
                                          rcases res with ⟨retVal, mem2, remFuel⟩
                                          dsimp only
                                          have hMemCallee : callee ∈ funcDirectCallees f :=
                                            mem_funcDirectCallees_of_call hb (hsub _ (List.mem_cons_self ..))
                                          have hCallBound :
                                              w callee + evalV2CorePeak w m fuel' mem (.block callee 0 cenv) ≤ sub := by
                                            have hfp := hCallees callee hMemCallee callArgs mem (fuel' + 1)
                                            unfold evalFuncV2Peak at hfp
                                            rw [hcf] at hfp; dsimp only at hfp
                                            rw [hcb0] at hfp; dsimp only at hfp
                                            rw [hbind] at hfp; dsimp only at hfp
                                            exact hfp
                                          have hRestBound :
                                              evalV2CorePeak w m (min remFuel fuel') mem2
                                                (.instrs fi bi rest (env.set dst retVal)) ≤ sub :=
                                            (ihF (min remFuel fuel') (by omega)).1 bi b rest (env.set dst retVal) mem2 hb hsubRest
                                          exact Nat.max_le.mpr ⟨hCallBound, hRestBound⟩
                · exact Nat.zero_le sub
      refine ⟨hInstrs, fun bi env mem => ?_⟩
      rw [evalV2CorePeak, hf]
      dsimp only
      cases hb : f.blocks[bi]? with
      | none => exact Nat.zero_le sub
      | some b => exact hInstrs bi b b.instrs env mem hb (fun _ h => h)

private theorem evalFuncV2Peak_le_staticPeakStackAux (w : Nat → Nat) (m : ModuleV2) :
    ∀ (limit fi p : Nat),
      staticPeakStackAux w m limit fi = some p →
      ∀ (args : List UInt64) (mem : List UInt8) (fuel : Nat),
        evalFuncV2Peak w m fi args mem fuel ≤ p := by
  intro limit
  induction limit with
  | zero =>
      intro _ _ h
      cases h
  | succ limit ih =>
      intro fi p hStat args mem fuel
      simp only [staticPeakStackAux] at hStat
      cases hf : m.functions[fi]? with
      | none => rw [hf] at hStat; cases hStat
      | some f =>
          rw [hf] at hStat; dsimp only at hStat
          cases hSub : maxOptionNat (staticPeakStackAux w m limit) (funcDirectCallees f) with
          | none => rw [hSub] at hStat; cases hStat
          | some sub =>
              rw [hSub] at hStat; dsimp only at hStat; cases hStat
              have hCallees : ∀ c, c ∈ funcDirectCallees f →
                  ∀ cargs cmem cfuel, evalFuncV2Peak w m c cargs cmem cfuel ≤ sub := by
                intro c hc cargs cmem cfuel
                rcases maxOptionNat_mem hSub hc with ⟨dc, hcd, hle⟩
                exact Nat.le_trans (ih c dc hcd cargs cmem cfuel) hle
              unfold evalFuncV2Peak
              cases fuel with
              | zero => exact Nat.zero_le _
              | succ fuel' =>
                  dsimp only
                  rw [hf]; dsimp only
                  cases f.blocks[0]? with
                  | none => exact Nat.zero_le _
                  | some b0 =>
                      dsimp only
                      cases bindParams f.valueTypes.length f.valueTypes b0.params args with
                      | error _ => exact Nat.zero_le _
                      | ok env =>
                          dsimp only
                          have hCore := (evalV2CorePeak_le_of_callees_bounded w m hf hCallees fuel').2 0 env mem
                          omega

/-- Static peak active call-stack bound soundness: whenever `staticPeakStack w m fi = some p`,
    every execution starting from `fi` (for any arguments, memory, and arbitrary fuel) uses at
    most `p` active stack weight. -/
theorem evalFuncV2Peak_le_staticPeakStack {w : Nat → Nat} {m : ModuleV2} {fi p : Nat}
    (hStat : staticPeakStack w m fi = some p)
    (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak w m fi args mem fuel ≤ p :=
  evalFuncV2Peak_le_staticPeakStackAux w m m.functions.length fi p hStat args mem fuel

private theorem maxOptionNat_le {f : Nat → Option Nat} {bound : Nat}
    (hf : ∀ c d, f c = some d → d ≤ bound) :
    ∀ {cs : List Nat} {res : Nat}, maxOptionNat f cs = some res → res ≤ bound := by
  intro cs
  induction cs with
  | nil => intro _ h; cases h; exact Nat.zero_le _
  | cons a rest ih =>
      intro res h
      simp only [maxOptionNat] at h
      cases hfa : f a with
      | none => rw [hfa] at h; cases h
      | some d1 =>
          cases hfr : maxOptionNat f rest with
          | none => rw [hfa, hfr] at h; cases h
          | some d2 =>
              rw [hfa, hfr] at h; cases h
              exact Nat.max_le.mpr ⟨hf a d1 hfa, ih hfr⟩

private theorem staticPeakStackAux_const1_le (m : ModuleV2) :
    ∀ (limit fi d : Nat), staticPeakStackAux (fun _ => 1) m limit fi = some d → d ≤ limit := by
  intro limit
  induction limit with
  | zero => intro _ _ h; cases h
  | succ limit ih =>
      intro fi d h
      simp only [staticPeakStackAux] at h
      cases hf : m.functions[fi]? with
      | none => rw [hf] at h; cases h
      | some f =>
          rw [hf] at h; dsimp only at h
          cases hSub : maxOptionNat (staticPeakStackAux (fun _ => 1) m limit) (funcDirectCallees f) with
          | none => rw [hSub] at h; cases h
          | some sub =>
              rw [hSub] at h; dsimp only at h; cases h
              have hSubLe : sub ≤ limit := maxOptionNat_le ih hSub
              omega

/-- For any acyclic module rooted at `fi`, `staticCallDepth m fi` is at most `m.functions.length`. -/
theorem staticCallDepth_le_funcs_len {m : ModuleV2} {fi d : Nat}
    (hStat : staticCallDepth m fi = some d) :
    d ≤ m.functions.length :=
  staticPeakStackAux_const1_le m m.functions.length fi d hStat

/-- Static call-depth soundness: for any acyclic module rooted at `fi`, the runtime active call
    depth is bounded by `staticCallDepth m fi` for all inputs and arbitrary fuel. -/
theorem evalModuleV2CallDepth_le_staticCallDepth {m : ModuleV2} {fi d : Nat}
    (hStat : staticCallDepth m fi = some d)
    (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalModuleV2CallDepth m fi args mem fuel ≤ d :=
  evalFuncV2Peak_le_staticPeakStack hStat args mem fuel

/-- For any non-recursive (acyclic) module rooted at `fi`, active runtime call depth never
    exceeds the number of functions in the module (`m.functions.length`), regardless of loops
    or fuel. -/
theorem evalModuleV2CallDepth_le_funcs_len {m : ModuleV2} {fi : Nat}
    (hAcyclic : (staticCallDepth m fi).isSome = true)
    (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalModuleV2CallDepth m fi args mem fuel ≤ m.functions.length := by
  cases hStat : staticCallDepth m fi with
  | none => simp [hStat] at hAcyclic
  | some d =>
      exact Nat.le_trans
        (evalModuleV2CallDepth_le_staticCallDepth hStat args mem fuel)
        (staticCallDepth_le_funcs_len hStat)

private theorem evalV2CorePeak_const1_le_fuel (m : ModuleV2) :
    ∀ (fuel : Nat),
      (∀ fi bi rem env mem,
        evalV2CorePeak (fun _ => 1) m fuel mem (.instrs fi bi rem env) ≤ fuel) ∧
      (∀ fi bi env mem,
        evalV2CorePeak (fun _ => 1) m fuel mem (.block fi bi env) ≤ fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihF =>
      have hInstrs : ∀ fi bi rem env mem,
          evalV2CorePeak (fun _ => 1) m fuel mem (.instrs fi bi rem env) ≤ fuel := by
        intro fi bi rem
        induction rem with
        | nil =>
            intro env mem
            rw [evalV2CorePeak]
            cases m.functions[fi]? with
            | none => exact Nat.zero_le _
            | some f =>
                dsimp only
                cases f.blocks[bi]? with
                | none => exact Nat.zero_le _
                | some b =>
                    dsimp only
                    cases b.term with
                    | ret _ => exact Nat.zero_le _
                    | trap => exact Nat.zero_le _
                    | jump target args =>
                        cases fuel with
                        | zero => exact Nat.zero_le _
                        | succ fuel' =>
                            dsimp only
                            cases f.blocks[target]? with
                            | none => exact Nat.zero_le _
                            | some tb =>
                                dsimp only
                                cases gatherArgs env args with
                                | error _ => exact Nat.zero_le _
                                | ok nextArgs =>
                                    dsimp only
                                    cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                    | error _ => exact Nat.zero_le _
                                    | ok nextEnv =>
                                        dsimp only
                                        have h := (ihF fuel' (by omega)).2 fi target nextEnv mem
                                        omega
                    | brIf cond tt ta et ea =>
                        cases fuel with
                        | zero => exact Nat.zero_le _
                        | succ fuel' =>
                            dsimp only
                            cases env[cond]? with
                            | none => exact Nat.zero_le _
                            | some cv =>
                                dsimp only
                                cases (cv != 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
                                · cases f.blocks[et]? with
                                  | none => exact Nat.zero_le _
                                  | some tb =>
                                      dsimp only
                                      cases gatherArgs env ea with
                                      | error _ => exact Nat.zero_le _
                                      | ok nextArgs =>
                                          dsimp only
                                          cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error _ => exact Nat.zero_le _
                                          | ok nextEnv =>
                                              dsimp only
                                              have h := (ihF fuel' (by omega)).2 fi et nextEnv mem
                                              omega
                                · cases f.blocks[tt]? with
                                  | none => exact Nat.zero_le _
                                  | some tb =>
                                      dsimp only
                                      cases gatherArgs env ta with
                                      | error _ => exact Nat.zero_le _
                                      | ok nextArgs =>
                                          dsimp only
                                          cases bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error _ => exact Nat.zero_le _
                                          | ok nextEnv =>
                                              dsimp only
                                              have h := (ihF fuel' (by omega)).2 fi tt nextEnv mem
                                              omega
        | cons instr rest ihR =>
            intro env mem
            rw [evalV2CorePeak.eq_def]
            dsimp only
            cases instr with
            | const dst ty val =>
                dsimp only; split
                · exact ihR _ mem
                · exact Nat.zero_le _
            | copy dst src =>
                dsimp only
                cases env[src]? with
                | none => exact Nat.zero_le _
                | some v =>
                    dsimp only; split
                    · exact ihR _ mem
                    · exact Nat.zero_le _
            | binary dst op opTy lhs rhs =>
                dsimp only
                cases env[lhs]? <;> cases env[rhs]? <;> try exact Nat.zero_le _
                dsimp only; split
                · exact ihR _ mem
                · exact Nat.zero_le _
            | cast dst op srcTy dstTy src =>
                dsimp only
                cases env[src]? with
                | none => exact Nat.zero_le _
                | some sv =>
                    dsimp only; split
                    · exact ihR _ mem
                    · exact Nat.zero_le _
            | load dst width signed dstTy addr =>
                dsimp only
                cases env[addr]? with
                | none => exact Nat.zero_le _
                | some av =>
                    dsimp only; split
                    · cases memLoadLE mem av.toUInt32 width with
                      | error _ => exact Nat.zero_le _
                      | ok raw => exact ihR _ mem
                    · exact Nat.zero_le _
            | store width addr val =>
                dsimp only
                cases env[addr]? <;> cases env[val]? <;> try exact Nat.zero_le _
                dsimp only
                cases memStoreLE mem _ width _ with
                | error _ => exact Nat.zero_le _
                | ok mem' => exact ihR env mem'
            | call dst callee args =>
                dsimp only; split
                · cases gatherArgs env args with
                  | error _ => exact Nat.zero_le _
                  | ok callArgs =>
                      dsimp only
                      cases fuel with
                      | zero => exact Nat.zero_le _
                      | succ fuel' =>
                          dsimp only
                          cases m.functions[callee]? with
                          | none => exact Nat.zero_le _
                          | some cf =>
                              dsimp only
                              cases cf.blocks[0]? with
                              | none => exact Nat.zero_le _
                              | some cb0 =>
                                  dsimp only
                                  cases bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                  | error _ => exact Nat.zero_le _
                                  | ok cenv =>
                                      dsimp only
                                      cases evalV2Core m fuel' mem (.block callee 0 cenv) with
                                      | error e =>
                                          cases e with
                                          | trapped =>
                                              dsimp only
                                              have hCall := (ihF fuel' (by omega)).2 callee 0 cenv mem
                                              omega
                                          | _ => exact Nat.zero_le _
                                      | ok res =>
                                          rcases res with ⟨retVal, mem2, remFuel⟩
                                          dsimp only
                                          have hCall := (ihF fuel' (by omega)).2 callee 0 cenv mem
                                          have hRest := (ihF (min remFuel fuel') (by omega)).1 fi bi rest (env.set dst retVal) mem2
                                          exact Nat.max_le.mpr ⟨by omega, by omega⟩
                · exact Nat.zero_le _
      refine ⟨hInstrs, fun fi bi env mem => ?_⟩
      rw [evalV2CorePeak]
      cases m.functions[fi]? with
      | none => exact Nat.zero_le _
      | some f =>
          dsimp only
          cases f.blocks[bi]? with
          | none => exact Nat.zero_le _
          | some b => exact hInstrs fi bi b.instrs env mem

/-- Every function call consumes one unit of fuel, so active runtime call depth never exceeds
    `fuel`. This provides an immediate discharge route for recursive modules whenever a fuel
    bound is known (`fuel * maxFrameBytes ≤ stackBudget`). -/
theorem evalModuleV2CallDepth_le_fuel (m : ModuleV2) (fi : Nat)
    (args : List UInt64) (mem : List UInt8) (fuel : Nat) :
    evalModuleV2CallDepth m fi args mem fuel ≤ fuel := by
  unfold evalModuleV2CallDepth evalFuncV2Peak
  cases fuel with
  | zero => exact Nat.zero_le 0
  | succ fuel' =>
      dsimp only
      cases m.functions[fi]? with
      | none => exact Nat.zero_le _
      | some f =>
          dsimp only
          cases f.blocks[0]? with
          | none => exact Nat.zero_le _
          | some b0 =>
              dsimp only
              cases bindParams f.valueTypes.length f.valueTypes b0.params args with
              | error _ => exact Nat.zero_le _
              | ok env =>
                  dsimp only
                  have h := (evalV2CorePeak_const1_le_fuel m fuel').2 fi 0 env mem
                  omega

end Magnetite.MiniIRv2
