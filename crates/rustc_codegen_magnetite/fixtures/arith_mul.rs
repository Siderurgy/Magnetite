#![no_std]

//! Multiplication coverage: `wrapping_mul`/`unchecked_mul` (`MulUnchecked`) and `Mul`
//! with `-C overflow-checks=off`, at every supported integer width. All of it lowers to
//! the generated `magnetite.internal.mul.*` MiniIR v2 helpers, so both verified gates
//! check the emitted code.

#[inline(never)]
pub fn wrapping_mul_u8(a: u8, b: u8) -> u8 {
    a.wrapping_mul(b)
}

#[inline(never)]
pub fn wrapping_mul_u16(a: u16, b: u16) -> u16 {
    a.wrapping_mul(b)
}

#[inline(never)]
pub fn wrapping_mul_u32(a: u32, b: u32) -> u32 {
    a.wrapping_mul(b)
}

#[inline(never)]
pub fn wrapping_mul_i32(a: i32, b: i32) -> i32 {
    a.wrapping_mul(b)
}

#[inline(never)]
pub fn wrapping_mul_i64(a: i64, b: i64) -> i64 {
    a.wrapping_mul(b)
}

#[inline(never)]
pub fn mul_u32(a: u32, b: u32) -> u32 {
    a * b
}

#[inline(never)]
pub fn mul_i32(a: i32, b: i32) -> i32 {
    a * b
}

#[inline(never)]
pub fn mul_usize(a: usize, b: usize) -> usize {
    a * b
}

#[inline(never)]
pub fn mul_add_mix_u32(a: u32, b: u32, c: u32) -> u32 {
    a.wrapping_mul(b).wrapping_add(c) ^ b.wrapping_mul(3)
}
