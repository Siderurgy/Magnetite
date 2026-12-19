use alloc::vec::Vec;

pub const WASM_MAGIC_0: u8 = 0x00;
pub const WASM_MAGIC_1: u8 = 0x61;
pub const WASM_MAGIC_2: u8 = 0x73;
pub const WASM_MAGIC_3: u8 = 0x6D;
pub const WASM_VERSION_0: u8 = 0x01;
pub const WASM_VERSION_1: u8 = 0x00;
pub const WASM_VERSION_2: u8 = 0x00;
pub const WASM_VERSION_3: u8 = 0x00;

pub const WASM_SECTION_TYPE: u8 = 0x01;
pub const WASM_SECTION_FUNCTION: u8 = 0x03;
pub const WASM_SECTION_MEMORY: u8 = 0x05;
pub const WASM_SECTION_EXPORT: u8 = 0x07;
pub const WASM_SECTION_CODE: u8 = 0x0A;

pub const WASM_FUNCTYPE: u8 = 0x60;
pub const WASM_BLOCKTYPE_EMPTY: u8 = 0x40;
pub const WASM_VALTYPE_I32: u8 = 0x7F;
pub const WASM_VALTYPE_I64: u8 = 0x7E;
pub const WASM_LIMITS_MIN: u8 = 0x00;
pub const WASM_LIMITS_MIN_MAX: u8 = 0x01;
pub const WASM_EXPORT_FUNC: u8 = 0x00;
pub const WASM_EXPORT_MEM: u8 = 0x02;

pub const OP_UNREACHABLE: u8 = 0x00;
pub const OP_BLOCK: u8 = 0x02;
pub const OP_LOOP: u8 = 0x03;
pub const OP_IF: u8 = 0x04;
pub const OP_ELSE: u8 = 0x05;
pub const OP_END: u8 = 0x0B;
pub const OP_BR: u8 = 0x0C;
pub const OP_BR_TABLE: u8 = 0x0E;
pub const OP_RETURN: u8 = 0x0F;
pub const OP_CALL: u8 = 0x10;
pub const OP_LOCAL_GET: u8 = 0x20;
pub const OP_LOCAL_SET: u8 = 0x21;

pub const OP_I32_LOAD: u8 = 0x28;
pub const OP_I64_LOAD: u8 = 0x29;
pub const OP_I32_LOAD8_S: u8 = 0x2C;
pub const OP_I32_LOAD8_U: u8 = 0x2D;
pub const OP_I32_LOAD16_S: u8 = 0x2E;
pub const OP_I32_LOAD16_U: u8 = 0x2F;
pub const OP_I64_LOAD8_S: u8 = 0x30;
pub const OP_I64_LOAD8_U: u8 = 0x31;
pub const OP_I64_LOAD16_S: u8 = 0x32;
pub const OP_I64_LOAD16_U: u8 = 0x33;
pub const OP_I64_LOAD32_S: u8 = 0x34;
pub const OP_I64_LOAD32_U: u8 = 0x35;

pub const OP_I32_STORE: u8 = 0x36;
pub const OP_I64_STORE: u8 = 0x37;
pub const OP_I32_STORE8: u8 = 0x3A;
pub const OP_I32_STORE16: u8 = 0x3B;
pub const OP_I64_STORE8: u8 = 0x3C;
pub const OP_I64_STORE16: u8 = 0x3D;
pub const OP_I64_STORE32: u8 = 0x3E;

pub const OP_I32_CONST: u8 = 0x41;
pub const OP_I64_CONST: u8 = 0x42;

pub const OP_I32_EQ: u8 = 0x46;
pub const OP_I32_NE: u8 = 0x47;
pub const OP_I32_LT_S: u8 = 0x48;
pub const OP_I32_LT_U: u8 = 0x49;
pub const OP_I32_GT_S: u8 = 0x4A;
pub const OP_I32_GT_U: u8 = 0x4B;
pub const OP_I32_LE_S: u8 = 0x4C;
pub const OP_I32_LE_U: u8 = 0x4D;
pub const OP_I32_GE_S: u8 = 0x4E;
pub const OP_I32_GE_U: u8 = 0x4F;

pub const OP_I64_EQ: u8 = 0x51;
pub const OP_I64_NE: u8 = 0x52;
pub const OP_I64_LT_S: u8 = 0x53;
pub const OP_I64_LT_U: u8 = 0x54;
pub const OP_I64_GT_S: u8 = 0x55;
pub const OP_I64_GT_U: u8 = 0x56;
pub const OP_I64_LE_S: u8 = 0x57;
pub const OP_I64_LE_U: u8 = 0x58;
pub const OP_I64_GE_S: u8 = 0x59;
pub const OP_I64_GE_U: u8 = 0x5A;

pub const OP_I32_ADD: u8 = 0x6A;
pub const OP_I32_SUB: u8 = 0x6B;
pub const OP_I32_AND: u8 = 0x71;
pub const OP_I32_OR: u8 = 0x72;
pub const OP_I32_XOR: u8 = 0x73;
pub const OP_I32_SHL: u8 = 0x74;
pub const OP_I32_SHR_S: u8 = 0x75;
pub const OP_I32_SHR_U: u8 = 0x76;

pub const OP_I64_ADD: u8 = 0x7C;
pub const OP_I64_SUB: u8 = 0x7D;
pub const OP_I64_AND: u8 = 0x83;
pub const OP_I64_OR: u8 = 0x84;
pub const OP_I64_XOR: u8 = 0x85;
pub const OP_I64_SHL: u8 = 0x86;
pub const OP_I64_SHR_S: u8 = 0x87;
pub const OP_I64_SHR_U: u8 = 0x88;

pub const OP_I32_WRAP_I64: u8 = 0xA7;
pub const OP_I64_EXTEND_I32_S: u8 = 0xAC;
pub const OP_I64_EXTEND_I32_U: u8 = 0xAD;

/// Maximum expanded extra locals permitted per decoded function body (prevents DoS allocations).
pub const MAX_WASM_V2_LOCALS: usize = 65536;

/// WebAssembly Core 1.0 integer value types used by the MiniIR v2 backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmV2ValType {
    I32,
    I64,
}

/// WebAssembly Core 1.0 block types used by the MiniIR v2 backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmV2BlockType {
    Empty,
    Val(WasmV2ValType),
}

/// WebAssembly Core 1.0 memory immediate (`align`, `offset`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmV2MemArg {
    pub align: u32,
    pub offset: u32,
}

/// Flat decoded WebAssembly Core 1.0 instruction stream (non-recursive).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WasmV2Instr {
    Unreachable,
    Block(WasmV2BlockType),
    Loop(WasmV2BlockType),
    If(WasmV2BlockType),
    Else,
    End,
    Br(u32),
    BrTable {
        labels: Vec<u32>,
        default_label: u32,
    },
    Return,
    Call(u32),
    LocalGet(u32),
    LocalSet(u32),
    I32Load(WasmV2MemArg),
    I64Load(WasmV2MemArg),
    I32Load8S(WasmV2MemArg),
    I32Load8U(WasmV2MemArg),
    I32Load16S(WasmV2MemArg),
    I32Load16U(WasmV2MemArg),
    I64Load8S(WasmV2MemArg),
    I64Load8U(WasmV2MemArg),
    I64Load16S(WasmV2MemArg),
    I64Load16U(WasmV2MemArg),
    I64Load32S(WasmV2MemArg),
    I64Load32U(WasmV2MemArg),
    I32Store(WasmV2MemArg),
    I64Store(WasmV2MemArg),
    I32Store8(WasmV2MemArg),
    I32Store16(WasmV2MemArg),
    I64Store8(WasmV2MemArg),
    I64Store16(WasmV2MemArg),
    I64Store32(WasmV2MemArg),
    I32Const(u32),
    I64Const(u64),
    I32Eq,
    I32Ne,
    I32LtS,
    I32LtU,
    I32GtS,
    I32GtU,
    I32LeS,
    I32LeU,
    I32GeS,
    I32GeU,
    I64Eq,
    I64Ne,
    I64LtS,
    I64LtU,
    I64GtS,
    I64GtU,
    I64LeS,
    I64LeU,
    I64GeS,
    I64GeU,
    I32Add,
    I32Sub,
    I32And,
    I32Or,
    I32Xor,
    I32Shl,
    I32ShrS,
    I32ShrU,
    I64Add,
    I64Sub,
    I64And,
    I64Or,
    I64Xor,
    I64Shl,
    I64ShrS,
    I64ShrU,
    I32WrapI64,
    I64ExtendI32S,
    I64ExtendI32U,
}

/// WebAssembly Core 1.0 function signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmV2FuncType {
    pub params: Vec<WasmV2ValType>,
    pub results: Vec<WasmV2ValType>,
}

/// WebAssembly Core 1.0 linear memory limits (`max` optional).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmV2MemLimits {
    pub min: u32,
    pub max: Option<u32>,
}

/// WebAssembly Core 1.0 export descriptor (restricted to functions and memories).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmV2ExportDesc {
    Func(u32),
    Mem(u32),
}

/// WebAssembly Core 1.0 module export entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmV2Export {
    pub name: Vec<u8>,
    pub desc: WasmV2ExportDesc,
}

/// Run-length local declaration group inside a Code section function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmV2LocalGroup {
    pub count: u32,
    pub ty: WasmV2ValType,
}

/// Decoded WebAssembly Core 1.0 function body (flat instruction stream ending at function `End`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmV2CodeBody {
    pub local_groups: Vec<WasmV2LocalGroup>,
    pub body: Vec<WasmV2Instr>,
}

/// Decoded WebAssembly Core 1.0 MVP module (no imports, tables, globals, start, elements, or data).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmV2Module {
    pub types: Vec<WasmV2FuncType>,
    pub funcs: Vec<u32>,
    pub memories: Vec<WasmV2MemLimits>,
    pub exports: Vec<WasmV2Export>,
    pub codes: Vec<WasmV2CodeBody>,
}

fn push_repeat_ty(
    ty: WasmV2ValType,
    remaining: usize,
    mut out: Vec<WasmV2ValType>,
) -> Vec<WasmV2ValType> {
    if remaining == 0 {
        out
    } else {
        out.push(ty);
        push_repeat_ty(ty, remaining - 1, out)
    }
}

fn expand_local_groups_at(
    groups: &[WasmV2LocalGroup],
    gi: usize,
    out: Vec<WasmV2ValType>,
) -> Option<Vec<WasmV2ValType>> {
    if gi >= groups.len() {
        Some(out)
    } else {
        let g = groups[gi];
        let count = g.count as usize;
        if out.len() > MAX_WASM_V2_LOCALS || count > MAX_WASM_V2_LOCALS - out.len() {
            None
        } else {
            let next_out = push_repeat_ty(g.ty, count, out);
            expand_local_groups_at(groups, gi + 1, next_out)
        }
    }
}

/// Expand run-length local declaration groups into a flat list of value types.
pub fn expand_local_groups(groups: &[WasmV2LocalGroup]) -> Option<Vec<WasmV2ValType>> {
    expand_local_groups_at(groups, 0, Vec::new())
}

fn read_u8(bytes: &[u8], pos: usize, end: usize) -> Option<(u8, usize)> {
    if pos >= end || pos >= bytes.len() {
        None
    } else {
        Some((bytes[pos], pos + 1))
    }
}

fn decode_leb_u32_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    acc: u32,
    shift: u32,
    step: u32,
) -> Option<(u32, usize)> {
    if step >= 5 {
        return None;
    }
    let (b, next_pos) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let low = (b & 0x7F) as u32;
    if step == 4 {
        if (b & 0xF0) != 0 {
            None
        } else {
            Some((acc | (low << 28), next_pos))
        }
    } else if shift >= 28 {
        None
    } else {
        let next_acc = acc | (low << shift);
        if (b & 0x80) == 0 {
            Some((next_acc, next_pos))
        } else {
            decode_leb_u32_at(bytes, next_pos, end, next_acc, shift + 7, step + 1)
        }
    }
}

/// Decode an unsigned LEB128 `u32` (at most 5 bytes, canonical top-bit bound).
pub fn decode_leb_u32(bytes: &[u8], start: usize, end: usize) -> Option<(u32, usize)> {
    decode_leb_u32_at(bytes, start, end, 0, 0, 0)
}

fn decode_leb_s32_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    acc: u32,
    shift: u32,
    step: u32,
) -> Option<(u32, usize)> {
    if step >= 5 {
        return None;
    }
    let (b, next_pos) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let low = (b & 0x7F) as u32;
    if step == 4 {
        if (b & 0x80) != 0 {
            None
        } else {
            let top = b & 0x78;
            if top != 0x00 && top != 0x78 {
                None
            } else {
                Some((acc | (((b & 0x0F) as u32) << 28), next_pos))
            }
        }
    } else if shift >= 28 {
        None
    } else {
        let next_acc = acc | (low << shift);
        let next_shift = shift + 7;
        if (b & 0x80) == 0 {
            let signed_acc = if (b & 0x40) != 0 && next_shift < 32 {
                next_acc | ((!0u32) << next_shift)
            } else {
                next_acc
            };
            Some((signed_acc, next_pos))
        } else {
            decode_leb_s32_at(bytes, next_pos, end, next_acc, next_shift, step + 1)
        }
    }
}

/// Decode a signed LEB128 `i32` (at most 5 bytes, returning raw two's-complement bits as `u32`).
pub fn decode_leb_s32(bytes: &[u8], start: usize, end: usize) -> Option<(u32, usize)> {
    decode_leb_s32_at(bytes, start, end, 0, 0, 0)
}

fn decode_leb_s64_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    acc: u64,
    shift: u32,
    step: u32,
) -> Option<(u64, usize)> {
    if step >= 10 {
        return None;
    }
    let (b, next_pos) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let low = (b & 0x7F) as u64;
    if step == 9 {
        if b != 0x00 && b != 0x7F {
            None
        } else {
            Some((acc | (((b & 0x01) as u64) << 63), next_pos))
        }
    } else if shift >= 63 {
        None
    } else {
        let next_acc = acc | (low << shift);
        let next_shift = shift + 7;
        if (b & 0x80) == 0 {
            let signed_acc = if (b & 0x40) != 0 && next_shift < 64 {
                next_acc | ((!0u64) << next_shift)
            } else {
                next_acc
            };
            Some((signed_acc, next_pos))
        } else {
            decode_leb_s64_at(bytes, next_pos, end, next_acc, next_shift, step + 1)
        }
    }
}

/// Decode a signed LEB128 `i64` (at most 10 bytes, returning raw two's-complement bits as `u64`).
pub fn decode_leb_s64(bytes: &[u8], start: usize, end: usize) -> Option<(u64, usize)> {
    decode_leb_s64_at(bytes, start, end, 0, 0, 0)
}

fn decode_valtype(b: u8) -> Option<WasmV2ValType> {
    if b == WASM_VALTYPE_I32 {
        Some(WasmV2ValType::I32)
    } else if b == WASM_VALTYPE_I64 {
        Some(WasmV2ValType::I64)
    } else {
        None
    }
}

fn decode_blocktype(b: u8) -> Option<WasmV2BlockType> {
    if b == WASM_BLOCKTYPE_EMPTY {
        Some(WasmV2BlockType::Empty)
    } else {
        match decode_valtype(b) {
            Some(vt) => Some(WasmV2BlockType::Val(vt)),
            None => None,
        }
    }
}

fn decode_memarg(bytes: &[u8], pos: usize, end: usize) -> Option<(WasmV2MemArg, usize)> {
    let (align, pos1) = match decode_leb_u32(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let (offset, pos2) = match decode_leb_u32(bytes, pos1, end) {
        Some(x) => x,
        None => return None,
    };
    Some((WasmV2MemArg { align, offset }, pos2))
}

fn decode_valtype_vec_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<WasmV2ValType>,
) -> Option<(Vec<WasmV2ValType>, usize)> {
    if rem == 0 {
        return Some((out, pos));
    }
    let (b, next_pos) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let vt = match decode_valtype(b) {
        Some(v) => v,
        None => return None,
    };
    out.push(vt);
    decode_valtype_vec_at(bytes, next_pos, end, rem - 1, out)
}

fn decode_valtype_vec(bytes: &[u8], start: usize, end: usize) -> Option<(Vec<WasmV2ValType>, usize)> {
    let (count, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    decode_valtype_vec_at(bytes, pos, end, count, Vec::new())
}

fn decode_type_section_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<WasmV2FuncType>,
) -> Option<Vec<WasmV2FuncType>> {
    if rem == 0 {
        return if pos == end { Some(out) } else { None };
    }
    let (tag, pos1) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    if tag != WASM_FUNCTYPE {
        return None;
    }
    let (params, pos2) = match decode_valtype_vec(bytes, pos1, end) {
        Some(x) => x,
        None => return None,
    };
    let (results, pos3) = match decode_valtype_vec(bytes, pos2, end) {
        Some(x) => x,
        None => return None,
    };
    out.push(WasmV2FuncType { params, results });
    decode_type_section_at(bytes, pos3, end, rem - 1, out)
}

fn decode_type_section(bytes: &[u8], start: usize, end: usize) -> Option<Vec<WasmV2FuncType>> {
    let (count, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    decode_type_section_at(bytes, pos, end, count, Vec::new())
}

fn decode_u32_vec_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<u32>,
) -> Option<(Vec<u32>, usize)> {
    if rem == 0 {
        return Some((out, pos));
    }
    let (v, next_pos) = match decode_leb_u32(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    out.push(v);
    decode_u32_vec_at(bytes, next_pos, end, rem - 1, out)
}

fn decode_func_section(bytes: &[u8], start: usize, end: usize) -> Option<Vec<u32>> {
    let (count, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    let (funcs, end_pos) = match decode_u32_vec_at(bytes, pos, end, count, Vec::new()) {
        Some(x) => x,
        None => return None,
    };
    if end_pos == end {
        Some(funcs)
    } else {
        None
    }
}

fn decode_memory_section_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<WasmV2MemLimits>,
) -> Option<Vec<WasmV2MemLimits>> {
    if rem == 0 {
        return if pos == end { Some(out) } else { None };
    }
    let (tag, pos1) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    if tag == WASM_LIMITS_MIN {
        let (min, pos2) = match decode_leb_u32(bytes, pos1, end) {
            Some(x) => x,
            None => return None,
        };
        out.push(WasmV2MemLimits { min, max: None });
        decode_memory_section_at(bytes, pos2, end, rem - 1, out)
    } else if tag == WASM_LIMITS_MIN_MAX {
        let (min, pos2) = match decode_leb_u32(bytes, pos1, end) {
            Some(x) => x,
            None => return None,
        };
        let (max, pos3) = match decode_leb_u32(bytes, pos2, end) {
            Some(x) => x,
            None => return None,
        };
        if max < min {
            None
        } else {
            out.push(WasmV2MemLimits {
                min,
                max: Some(max),
            });
            decode_memory_section_at(bytes, pos3, end, rem - 1, out)
        }
    } else {
        None
    }
}

fn decode_memory_section(bytes: &[u8], start: usize, end: usize) -> Option<Vec<WasmV2MemLimits>> {
    let (count, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    decode_memory_section_at(bytes, pos, end, count, Vec::new())
}

fn decode_bytes_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: usize,
    mut out: Vec<u8>,
) -> Option<(Vec<u8>, usize)> {
    if rem == 0 {
        return Some((out, pos));
    }
    let (b, next_pos) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    out.push(b);
    decode_bytes_at(bytes, next_pos, end, rem - 1, out)
}

fn decode_name(bytes: &[u8], start: usize, end: usize) -> Option<(Vec<u8>, usize)> {
    let (len, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    let len_us = len as usize;
    if pos > end || len_us > end - pos {
        None
    } else {
        decode_bytes_at(bytes, pos, end, len_us, Vec::new())
    }
}

fn decode_export_section_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<WasmV2Export>,
) -> Option<Vec<WasmV2Export>> {
    if rem == 0 {
        return if pos == end { Some(out) } else { None };
    }
    let (name, pos1) = match decode_name(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let (kind, pos2) = match read_u8(bytes, pos1, end) {
        Some(x) => x,
        None => return None,
    };
    let (idx, pos3) = match decode_leb_u32(bytes, pos2, end) {
        Some(x) => x,
        None => return None,
    };
    let desc = if kind == WASM_EXPORT_FUNC {
        WasmV2ExportDesc::Func(idx)
    } else if kind == WASM_EXPORT_MEM {
        WasmV2ExportDesc::Mem(idx)
    } else {
        return None;
    };
    out.push(WasmV2Export { name, desc });
    decode_export_section_at(bytes, pos3, end, rem - 1, out)
}

fn decode_export_section(bytes: &[u8], start: usize, end: usize) -> Option<Vec<WasmV2Export>> {
    let (count, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    decode_export_section_at(bytes, pos, end, count, Vec::new())
}

fn decode_mem_instr(op: u8, bytes: &[u8], pos1: usize, end: usize) -> Option<(WasmV2Instr, usize)> {
    let (m, p) = match decode_memarg(bytes, pos1, end) {
        Some(x) => x,
        None => return None,
    };
    let instr = match op {
        OP_I32_LOAD => WasmV2Instr::I32Load(m),
        OP_I64_LOAD => WasmV2Instr::I64Load(m),
        OP_I32_LOAD8_S => WasmV2Instr::I32Load8S(m),
        OP_I32_LOAD8_U => WasmV2Instr::I32Load8U(m),
        OP_I32_LOAD16_S => WasmV2Instr::I32Load16S(m),
        OP_I32_LOAD16_U => WasmV2Instr::I32Load16U(m),
        OP_I64_LOAD8_S => WasmV2Instr::I64Load8S(m),
        OP_I64_LOAD8_U => WasmV2Instr::I64Load8U(m),
        OP_I64_LOAD16_S => WasmV2Instr::I64Load16S(m),
        OP_I64_LOAD16_U => WasmV2Instr::I64Load16U(m),
        OP_I64_LOAD32_S => WasmV2Instr::I64Load32S(m),
        OP_I64_LOAD32_U => WasmV2Instr::I64Load32U(m),
        OP_I32_STORE => WasmV2Instr::I32Store(m),
        OP_I64_STORE => WasmV2Instr::I64Store(m),
        OP_I32_STORE8 => WasmV2Instr::I32Store8(m),
        OP_I32_STORE16 => WasmV2Instr::I32Store16(m),
        OP_I64_STORE8 => WasmV2Instr::I64Store8(m),
        OP_I64_STORE16 => WasmV2Instr::I64Store16(m),
        OP_I64_STORE32 => WasmV2Instr::I64Store32(m),
        _ => return None,
    };
    Some((instr, p))
}

fn decode_simple_op(op: u8) -> Option<WasmV2Instr> {
    if op <= OP_I32_GE_U {
        match op {
            OP_I32_EQ => Some(WasmV2Instr::I32Eq),
            OP_I32_NE => Some(WasmV2Instr::I32Ne),
            OP_I32_LT_S => Some(WasmV2Instr::I32LtS),
            OP_I32_LT_U => Some(WasmV2Instr::I32LtU),
            OP_I32_GT_S => Some(WasmV2Instr::I32GtS),
            OP_I32_GT_U => Some(WasmV2Instr::I32GtU),
            OP_I32_LE_S => Some(WasmV2Instr::I32LeS),
            OP_I32_LE_U => Some(WasmV2Instr::I32LeU),
            OP_I32_GE_S => Some(WasmV2Instr::I32GeS),
            OP_I32_GE_U => Some(WasmV2Instr::I32GeU),
            _ => None,
        }
    } else if op <= OP_I64_GE_U {
        match op {
            OP_I64_EQ => Some(WasmV2Instr::I64Eq),
            OP_I64_NE => Some(WasmV2Instr::I64Ne),
            OP_I64_LT_S => Some(WasmV2Instr::I64LtS),
            OP_I64_LT_U => Some(WasmV2Instr::I64LtU),
            OP_I64_GT_S => Some(WasmV2Instr::I64GtS),
            OP_I64_GT_U => Some(WasmV2Instr::I64GtU),
            OP_I64_LE_S => Some(WasmV2Instr::I64LeS),
            OP_I64_LE_U => Some(WasmV2Instr::I64LeU),
            OP_I64_GE_S => Some(WasmV2Instr::I64GeS),
            OP_I64_GE_U => Some(WasmV2Instr::I64GeU),
            _ => None,
        }
    } else if op <= OP_I32_SHR_U {
        match op {
            OP_I32_ADD => Some(WasmV2Instr::I32Add),
            OP_I32_SUB => Some(WasmV2Instr::I32Sub),
            OP_I32_AND => Some(WasmV2Instr::I32And),
            OP_I32_OR => Some(WasmV2Instr::I32Or),
            OP_I32_XOR => Some(WasmV2Instr::I32Xor),
            OP_I32_SHL => Some(WasmV2Instr::I32Shl),
            OP_I32_SHR_S => Some(WasmV2Instr::I32ShrS),
            OP_I32_SHR_U => Some(WasmV2Instr::I32ShrU),
            _ => None,
        }
    } else {
        match op {
            OP_I64_ADD => Some(WasmV2Instr::I64Add),
            OP_I64_SUB => Some(WasmV2Instr::I64Sub),
            OP_I64_AND => Some(WasmV2Instr::I64And),
            OP_I64_OR => Some(WasmV2Instr::I64Or),
            OP_I64_XOR => Some(WasmV2Instr::I64Xor),
            OP_I64_SHL => Some(WasmV2Instr::I64Shl),
            OP_I64_SHR_S => Some(WasmV2Instr::I64ShrS),
            OP_I64_SHR_U => Some(WasmV2Instr::I64ShrU),
            OP_I32_WRAP_I64 => Some(WasmV2Instr::I32WrapI64),
            OP_I64_EXTEND_I32_S => Some(WasmV2Instr::I64ExtendI32S),
            OP_I64_EXTEND_I32_U => Some(WasmV2Instr::I64ExtendI32U),
            _ => None,
        }
    }
}

fn decode_ctrl_or_var(
    op: u8,
    bytes: &[u8],
    pos1: usize,
    end: usize,
) -> Option<(WasmV2Instr, usize)> {
    match op {
        OP_UNREACHABLE => Some((WasmV2Instr::Unreachable, pos1)),
        OP_BLOCK => {
            let (bt_byte, pos2) = match read_u8(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            let bt = match decode_blocktype(bt_byte) {
                Some(v) => v,
                None => return None,
            };
            Some((WasmV2Instr::Block(bt), pos2))
        }
        OP_LOOP => {
            let (bt_byte, pos2) = match read_u8(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            let bt = match decode_blocktype(bt_byte) {
                Some(v) => v,
                None => return None,
            };
            Some((WasmV2Instr::Loop(bt), pos2))
        }
        OP_IF => {
            let (bt_byte, pos2) = match read_u8(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            let bt = match decode_blocktype(bt_byte) {
                Some(v) => v,
                None => return None,
            };
            Some((WasmV2Instr::If(bt), pos2))
        }
        OP_ELSE => Some((WasmV2Instr::Else, pos1)),
        OP_END => Some((WasmV2Instr::End, pos1)),
        OP_BR => {
            let (lbl, pos2) = match decode_leb_u32(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            Some((WasmV2Instr::Br(lbl), pos2))
        }
        OP_BR_TABLE => {
            let (count, pos2) = match decode_leb_u32(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            let (labels, pos3) = match decode_u32_vec_at(bytes, pos2, end, count, Vec::new()) {
                Some(x) => x,
                None => return None,
            };
            let (default_label, pos_end) = match decode_leb_u32(bytes, pos3, end) {
                Some(x) => x,
                None => return None,
            };
            Some((
                WasmV2Instr::BrTable {
                    labels,
                    default_label,
                },
                pos_end,
            ))
        }
        OP_RETURN => Some((WasmV2Instr::Return, pos1)),
        OP_CALL => {
            let (fidx, pos2) = match decode_leb_u32(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            Some((WasmV2Instr::Call(fidx), pos2))
        }
        OP_LOCAL_GET => {
            let (lidx, pos2) = match decode_leb_u32(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            Some((WasmV2Instr::LocalGet(lidx), pos2))
        }
        OP_LOCAL_SET => {
            let (lidx, pos2) = match decode_leb_u32(bytes, pos1, end) {
                Some(x) => x,
                None => return None,
            };
            Some((WasmV2Instr::LocalSet(lidx), pos2))
        }
        _ => None,
    }
}

fn decode_one_instr(bytes: &[u8], pos: usize, end: usize) -> Option<(WasmV2Instr, usize)> {
    let (op, pos1) = match read_u8(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    if op <= OP_LOCAL_SET {
        decode_ctrl_or_var(op, bytes, pos1, end)
    } else if op >= OP_I32_LOAD && op <= OP_I64_STORE32 {
        decode_mem_instr(op, bytes, pos1, end)
    } else if op == OP_I32_CONST {
        let (v, p) = match decode_leb_s32(bytes, pos1, end) {
            Some(x) => x,
            None => return None,
        };
        Some((WasmV2Instr::I32Const(v), p))
    } else if op == OP_I64_CONST {
        let (v, p) = match decode_leb_s64(bytes, pos1, end) {
            Some(x) => x,
            None => return None,
        };
        Some((WasmV2Instr::I64Const(v), p))
    } else {
        match decode_simple_op(op) {
            Some(instr) => Some((instr, pos1)),
            None => None,
        }
    }
}

fn decode_local_groups_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<WasmV2LocalGroup>,
) -> Option<(Vec<WasmV2LocalGroup>, usize)> {
    if rem == 0 {
        return Some((out, pos));
    }
    let (cnt, p1) = match decode_leb_u32(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let (ty_byte, p2) = match read_u8(bytes, p1, end) {
        Some(x) => x,
        None => return None,
    };
    let ty = match decode_valtype(ty_byte) {
        Some(v) => v,
        None => return None,
    };
    out.push(WasmV2LocalGroup { count: cnt, ty });
    decode_local_groups_at(bytes, p2, end, rem - 1, out)
}

fn decode_body_instrs_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    depth: u32,
    mut out: Vec<WasmV2Instr>,
) -> Option<(Vec<WasmV2Instr>, usize)> {
    if depth == 0 {
        return Some((out, pos));
    }
    let (instr, next_pos) = match decode_one_instr(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let next_depth = match &instr {
        WasmV2Instr::Block(_) | WasmV2Instr::Loop(_) | WasmV2Instr::If(_) => {
            if depth == u32::MAX {
                return None;
            }
            depth + 1
        }
        WasmV2Instr::Else => {
            if depth < 2 {
                return None;
            }
            depth
        }
        WasmV2Instr::End => depth - 1,
        _ => depth,
    };
    out.push(instr);
    decode_body_instrs_at(bytes, next_pos, end, next_depth, out)
}

fn decode_code_body(bytes: &[u8], start: usize, end: usize) -> Option<WasmV2CodeBody> {
    let (group_count, pos1) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    let (local_groups, pos2) = match decode_local_groups_at(bytes, pos1, end, group_count, Vec::new())
    {
        Some(x) => x,
        None => return None,
    };
    let (body, pos3) = match decode_body_instrs_at(bytes, pos2, end, 1, Vec::new()) {
        Some(x) => x,
        None => return None,
    };
    if pos3 == end {
        Some(WasmV2CodeBody { local_groups, body })
    } else {
        None
    }
}

fn decode_code_section_at(
    bytes: &[u8],
    pos: usize,
    end: usize,
    rem: u32,
    mut out: Vec<WasmV2CodeBody>,
) -> Option<Vec<WasmV2CodeBody>> {
    if rem == 0 {
        return if pos == end { Some(out) } else { None };
    }
    let (body_size, body_start) = match decode_leb_u32(bytes, pos, end) {
        Some(x) => x,
        None => return None,
    };
    let bs_us = body_size as usize;
    if body_start > end || bs_us > end - body_start {
        return None;
    }
    let body_end = body_start + bs_us;
    let cb = match decode_code_body(bytes, body_start, body_end) {
        Some(v) => v,
        None => return None,
    };
    out.push(cb);
    decode_code_section_at(bytes, body_end, end, rem - 1, out)
}

fn decode_code_section(bytes: &[u8], start: usize, end: usize) -> Option<Vec<WasmV2CodeBody>> {
    let (count, pos) = match decode_leb_u32(bytes, start, end) {
        Some(x) => x,
        None => return None,
    };
    decode_code_section_at(bytes, pos, end, count, Vec::new())
}

struct SectionAcc {
    prev_sec: u8,
    seen_type: bool,
    seen_func: bool,
    seen_mem: bool,
    seen_export: bool,
    seen_code: bool,
    types: Vec<WasmV2FuncType>,
    funcs: Vec<u32>,
    memories: Vec<WasmV2MemLimits>,
    exports: Vec<WasmV2Export>,
    codes: Vec<WasmV2CodeBody>,
}

fn apply_one_section(
    bytes: &[u8],
    sec_id: u8,
    sec_start: usize,
    sec_end: usize,
    mut acc: SectionAcc,
) -> Option<SectionAcc> {
    if sec_id <= acc.prev_sec {
        return None;
    }
    acc.prev_sec = sec_id;
    if sec_id == WASM_SECTION_TYPE {
        if acc.seen_type {
            return None;
        }
        match decode_type_section(bytes, sec_start, sec_end) {
            Some(v) => {
                acc.seen_type = true;
                acc.types = v;
                Some(acc)
            }
            None => None,
        }
    } else if sec_id == WASM_SECTION_FUNCTION {
        if acc.seen_func {
            return None;
        }
        match decode_func_section(bytes, sec_start, sec_end) {
            Some(v) => {
                acc.seen_func = true;
                acc.funcs = v;
                Some(acc)
            }
            None => None,
        }
    } else if sec_id == WASM_SECTION_MEMORY {
        if acc.seen_mem {
            return None;
        }
        match decode_memory_section(bytes, sec_start, sec_end) {
            Some(v) => {
                acc.seen_mem = true;
                acc.memories = v;
                Some(acc)
            }
            None => None,
        }
    } else if sec_id == WASM_SECTION_EXPORT {
        if acc.seen_export {
            return None;
        }
        match decode_export_section(bytes, sec_start, sec_end) {
            Some(v) => {
                acc.seen_export = true;
                acc.exports = v;
                Some(acc)
            }
            None => None,
        }
    } else if sec_id == WASM_SECTION_CODE {
        if acc.seen_code {
            return None;
        }
        match decode_code_section(bytes, sec_start, sec_end) {
            Some(v) => {
                acc.seen_code = true;
                acc.codes = v;
                Some(acc)
            }
            None => None,
        }
    } else {
        None
    }
}

fn decode_sections_at(
    bytes: &[u8],
    pos: usize,
    total: usize,
    acc: SectionAcc,
) -> Option<WasmV2Module> {
    if pos >= total {
        if !acc.seen_type || !acc.seen_func || !acc.seen_export || !acc.seen_code {
            None
        } else {
            Some(WasmV2Module {
                types: acc.types,
                funcs: acc.funcs,
                memories: acc.memories,
                exports: acc.exports,
                codes: acc.codes,
            })
        }
    } else {
        let (sec_id, pos1) = match read_u8(bytes, pos, total) {
            Some(x) => x,
            None => return None,
        };
        let (sec_size, sec_start) = match decode_leb_u32(bytes, pos1, total) {
            Some(x) => x,
            None => return None,
        };
        let sz = sec_size as usize;
        if sec_start > total || sz > total - sec_start {
            return None;
        }
        let sec_end = sec_start + sz;
        let next_acc = match apply_one_section(bytes, sec_id, sec_start, sec_end, acc) {
            Some(a) => a,
            None => return None,
        };
        decode_sections_at(bytes, sec_end, total, next_acc)
    }
}

/// Strictly decode a WebAssembly Core 1.0 MVP binary module into a flat AST.
///
/// Accepts only sections `Type (1)`, `Function (3)`, optional `Memory (5)`, `Export (7)`,
/// and `Code (10)` in canonical order, with no duplicates and no trailing bytes.
/// Fails closed on any unknown section, opcode, overlong/non-canonical LEB128, or
/// unbalanced block/end framing.
pub fn decode_wasm_v2_module(bytes: &[u8]) -> Option<WasmV2Module> {
    if bytes.len() < 8 {
        return None;
    }
    if bytes[0] != WASM_MAGIC_0
        || bytes[1] != WASM_MAGIC_1
        || bytes[2] != WASM_MAGIC_2
        || bytes[3] != WASM_MAGIC_3
        || bytes[4] != WASM_VERSION_0
        || bytes[5] != WASM_VERSION_1
        || bytes[6] != WASM_VERSION_2
        || bytes[7] != WASM_VERSION_3
    {
        return None;
    }
    let acc = SectionAcc {
        prev_sec: 0,
        seen_type: false,
        seen_func: false,
        seen_mem: false,
        seen_export: false,
        seen_code: false,
        types: Vec::new(),
        funcs: Vec::new(),
        memories: Vec::new(),
        exports: Vec::new(),
        codes: Vec::new(),
    };
    decode_sections_at(bytes, 8, bytes.len(), acc)
}

/// Encode an unsigned `u32` as canonical unsigned LEB128.
pub fn encode_leb_u32(mut v: u32, out: &mut Vec<u8>) {
    loop {
        let mut b = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

/// Encode a `u32` (interpreted as two's-complement `i32`) as canonical signed LEB128.
pub fn encode_leb_s32(v: u32, out: &mut Vec<u8>) {
    let mut sv = v as i32;
    loop {
        let byte = (sv & 0x7F) as u8;
        sv >>= 7;
        let sign_bit = (byte & 0x40) != 0;
        let done = (sv == 0 && !sign_bit) || (sv == -1 && sign_bit);
        if done {
            out.push(byte);
            break;
        } else {
            out.push(byte | 0x80);
        }
    }
}

/// Encode a `u64` (interpreted as two's-complement `i64`) as canonical signed LEB128.
pub fn encode_leb_s64(v: u64, out: &mut Vec<u8>) {
    let mut sv = v as i64;
    loop {
        let byte = (sv & 0x7F) as u8;
        sv >>= 7;
        let sign_bit = (byte & 0x40) != 0;
        let done = (sv == 0 && !sign_bit) || (sv == -1 && sign_bit);
        if done {
            out.push(byte);
            break;
        } else {
            out.push(byte | 0x80);
        }
    }
}
