#![no_std]

//! Division/remainder coverage. Rust's division-by-zero check is an `Assert` terminator
//! that this backend rejects, so these functions only lower when MIR optimization has
//! elided the check (a provably nonzero constant divisor), which is what
//! `-C opt-level=2` provides. Signed forms must truncate toward zero with the remainder
//! sign following the dividend.

#[inline(never)]
pub fn div_u8_by_5(a: u8) -> u8 {
    a / 5
}

#[inline(never)]
pub fn rem_u8_by_5(a: u8) -> u8 {
    a % 5
}

#[inline(never)]
pub fn div_u32_by_3(a: u32) -> u32 {
    a / 3
}

#[inline(never)]
pub fn rem_u32_by_7(a: u32) -> u32 {
    a % 7
}

#[inline(never)]
pub fn rem_u64_by_big(a: u64) -> u64 {
    a % 1_000_000_007
}

#[inline(never)]
pub fn div_i32_by_neg3(a: i32) -> i32 {
    a / -3
}

#[inline(never)]
pub fn rem_i32_by_neg3(a: i32) -> i32 {
    a % -3
}

#[inline(never)]
pub fn div_i64_by_7(a: i64) -> i64 {
    a / 7
}

#[inline(never)]
pub fn rem_i64_by_7(a: i64) -> i64 {
    a % 7
}

#[inline(never)]
pub fn div_rem_chain_i32(a: i32) -> i32 {
    (a / 3) % 11
}
