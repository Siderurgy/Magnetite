#![no_std]

#[inline(never)]
pub fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    if a == 0 {
        return b;
    }
    while b != 0 {
        if a > b {
            a = a.wrapping_sub(b);
        } else {
            b = b.wrapping_sub(a);
        }
    }
    a
}

#[inline(never)]
pub fn fib_iter_u32(n: u32) -> u32 {
    let mut a: u32 = 0;
    let mut b: u32 = 1;
    let mut i: u32 = 0;
    while i < n {
        let next = a.wrapping_add(b);
        a = b;
        b = next;
        i = i.wrapping_add(1);
    }
    a
}

#[inline(never)]
pub fn clamp_i32(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

#[inline(never)]
pub fn mix_step_u64(a: u64, b: u64) -> u64 {
    let t = a.wrapping_add(b) ^ (b >> 7u32);
    t.wrapping_sub(a & 0x00FF_00FF_00FF_00FFu64)
}

#[inline(never)]
pub fn rotl_mix_u64(x: u64, y: u64, sh: u32) -> u64 {
    let s = sh & 63;
    let r = (x << s) | (x >> (64u32.wrapping_sub(s) & 63));
    mix_step_u64(r, y)
}

#[inline(never)]
pub fn sum_to_n_rec(n: u32) -> u32 {
    if n == 0 {
        0
    } else {
        n.wrapping_add(sum_to_n_rec(n.wrapping_sub(1)))
    }
}

#[inline(never)]
pub fn classify_u8(x: u8) -> u32 {
    let base: u32 = match x {
        0 => 100,
        1 => 200,
        2 => 300,
        _ => {
            let signed = (x as i8) as i32;
            (signed.wrapping_add(1000)) as u32
        }
    };
    base ^ (x as u32)
}

#[inline(never)]
pub fn ptr_width_mix_usize(a: usize, b: isize) -> usize {
    const WIDTH: usize = core::mem::size_of::<usize>();
    const BITS: usize = usize::BITS as usize;
    let sum = a.wrapping_add(b as usize);
    sum.wrapping_add(BITS) ^ WIDTH
}
