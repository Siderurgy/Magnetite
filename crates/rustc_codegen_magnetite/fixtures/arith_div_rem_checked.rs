#![no_std]

//! Dynamic-divisor division and remainder coverage with `-C overflow-checks=on`.
//! Both the divide-by-zero check and signed `INT_MIN / -1` / `INT_MIN % -1`
//! overflow checks survive MIR optimization as `TerminatorKind::Assert` and
//! lower through `TermV2::BrIf` to per-function `TermV2::Trap` blocks.

#[inline(never)]
pub fn div_u8_checked(a: u8, b: u8) -> u8 {
    a / b
}

#[inline(never)]
pub fn rem_u8_checked(a: u8, b: u8) -> u8 {
    a % b
}

#[inline(never)]
pub fn div_i8_checked(a: i8, b: i8) -> i8 {
    a / b
}

#[inline(never)]
pub fn rem_i8_checked(a: i8, b: i8) -> i8 {
    a % b
}

#[inline(never)]
pub fn div_u16_checked(a: u16, b: u16) -> u16 {
    a / b
}

#[inline(never)]
pub fn rem_i16_checked(a: i16, b: i16) -> i16 {
    a % b
}

#[inline(never)]
pub fn div_u32_checked(a: u32, b: u32) -> u32 {
    a / b
}

#[inline(never)]
pub fn rem_u32_checked(a: u32, b: u32) -> u32 {
    a % b
}

#[inline(never)]
pub fn div_i32_checked(a: i32, b: i32) -> i32 {
    a / b
}

#[inline(never)]
pub fn rem_i32_checked(a: i32, b: i32) -> i32 {
    a % b
}

#[inline(never)]
pub fn div_u64_checked(a: u64, b: u64) -> u64 {
    a / b
}

#[inline(never)]
pub fn rem_i64_checked(a: i64, b: i64) -> i64 {
    a % b
}
