#![no_std]

//! Checked integer arithmetic (`+`, `-`, `*`) with `-C overflow-checks=on`.
//! MIR lowers these operations to `AddWithOverflow` / `SubWithOverflow` /
//! `MulWithOverflow` tuples followed by `TerminatorKind::Assert` on `.1`.

#[inline(never)]
pub fn add_u8_checked(a: u8, b: u8) -> u8 {
    a + b
}

#[inline(never)]
pub fn sub_i8_checked(a: i8, b: i8) -> i8 {
    a - b
}

#[inline(never)]
pub fn mul_u8_checked(a: u8, b: u8) -> u8 {
    a * b
}

#[inline(never)]
pub fn mul_i8_checked(a: i8, b: i8) -> i8 {
    a * b
}

#[inline(never)]
pub fn add_i16_checked(a: i16, b: i16) -> i16 {
    a + b
}

#[inline(never)]
pub fn sub_u16_checked(a: u16, b: u16) -> u16 {
    a - b
}

#[inline(never)]
pub fn mul_i16_checked(a: i16, b: i16) -> i16 {
    a * b
}

#[inline(never)]
pub fn add_u32_checked(a: u32, b: u32) -> u32 {
    a + b
}

#[inline(never)]
pub fn sub_i32_checked(a: i32, b: i32) -> i32 {
    a - b
}

#[inline(never)]
pub fn mul_u32_checked(a: u32, b: u32) -> u32 {
    a * b
}

#[inline(never)]
pub fn mul_i32_checked(a: i32, b: i32) -> i32 {
    a * b
}

#[inline(never)]
pub fn add_i64_checked(a: i64, b: i64) -> i64 {
    a + b
}

#[inline(never)]
pub fn sub_u64_checked(a: u64, b: u64) -> u64 {
    a - b
}

#[inline(never)]
pub fn mul_u64_checked(a: u64, b: u64) -> u64 {
    a * b
}

#[inline(never)]
pub fn mul_i64_checked(a: i64, b: i64) -> i64 {
    a * b
}
