#![no_std]

#[inline(never)]
pub fn fold_word_u32(acc: u32, word: u32) -> u32 {
    let rot = (acc << 5) | (acc >> 27);
    rot.wrapping_add(word) ^ 0x9E37_79B9u32
}

#[inline(never)]
pub fn write_and_checksum_u32(base: *mut u32, count: u32, seed: u32) -> u32 {
    let mut i: u32 = 0;
    let mut acc: u32 = seed;
    let mut ptr = base;
    while i < count {
        let val = seed.wrapping_add(i << 3) ^ (i.wrapping_add(0x1234));
        unsafe {
            *ptr = val;
        }
        acc = fold_word_u32(acc, val);
        ptr = ptr.wrapping_add(1);
        i = i.wrapping_add(1);
    }
    // Read back written words and XOR them in to verify load-after-store coherence
    let mut j: u32 = 0;
    let mut rptr: *const u32 = base as *const u32;
    while j < count {
        let loaded = unsafe { *rptr };
        acc ^= loaded;
        rptr = rptr.wrapping_add(1);
        j = j.wrapping_add(1);
    }
    acc
}

#[inline(never)]
pub fn sum_signed_bytes(base: *const i8, count: u32) -> i32 {
    let mut i: u32 = 0;
    let mut sum: i32 = 0;
    let mut ptr = base;
    while i < count {
        let b = unsafe { *ptr };
        sum = sum.wrapping_add(b as i32);
        ptr = ptr.wrapping_add(1);
        i = i.wrapping_add(1);
    }
    sum
}

#[inline(never)]
pub fn swap_u64_pair(p0: *mut u64, p1: *mut u64) -> u64 {
    unsafe {
        let a = *p0;
        let b = *p1;
        *p0 = b;
        *p1 = a;
        a ^ b
    }
}
