//! Vertical packing for catalog literals.
use super::*;

/// Transpose a 64x64 tile.
fn transpose(xs: &mut [u64; 64]) {
    for (d, m) in [
        0x5555555555555555u64,
        0x3333333333333333,
        0x0f0f0f0f0f0f0f0f,
        0x00ff00ff00ff00ff,
        0x0000ffff0000ffff,
        0x00000000ffffffff,
    ]
    .into_iter()
    .enumerate()
    {
        let k = 1 << d;
        for i in (0..64).step_by(k * 2) {
            for j in i..i + k {
                let t = ((xs[j] >> k) ^ xs[j + k]) & m;
                xs[j] ^= t << k;
                xs[j + k] ^= t;
            }
        }
    }
}

pub(super) fn pack(data: col::Data, start: usize, n: usize) -> Vec<u64> {
    let (base, offset, w) = data.view();
    if w * n == 0 {
        return vec![];
    }
    let mut out = vec![0; (n * w).div_ceil(64) + 1];
    for i in (0..n).step_by(64) {
        for b in (0..w).step_by(64) {
            let mut xs = [0u64; 64];
            // Read a 64-bit window, possibly with extra bits on the high end.
            let limb = (offset + b) / 64;
            let shift = offset % 64;
            for j in 0..64.min(n - i) {
                let row = start + i + j;
                xs[j] = base.word(row, limb) >> shift;
                if shift != 0 {
                    xs[j] |= base.word(row, limb + 1) << (64 - shift);
                }
            }
            transpose(&mut xs);
            for j in 0..64.min(w - b) {
                let k = n * (b + j) + i;
                out[k / 64] |= xs[j] << (k % 64);
                if k % 64 != 0 {
                    out[k / 64 + 1] |= xs[j] >> (64 - k % 64);
                }
            }
        }
    }
    out.pop();
    out
}
