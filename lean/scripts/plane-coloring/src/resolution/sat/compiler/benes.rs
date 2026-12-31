//! Generate Beneš permutation controls (Plan Witness).
//!
//! Recurse depth-first
//! for cache locality. Even and odd recursive subnetworks involve wires at
//! regular strides, labeled in order.

use crate::sat::compiler::plan::{Bits, bits};
use crate::sat::compiler::proof::word;

/// `src[j]` is the input index for output `j`. This operation may overwrite `src`.
pub fn controls(src: &mut [u32]) -> Vec<Bits> {
    let n = src.len();
    assert!(n < u32::MAX as usize);
    // Check permutation
    let mut color = vec![0; n];
    for &i in &*src {
        assert_eq!(color[i as usize], 0);
        color[i as usize] = 1;
    }
    let mut buf = vec![0; n];
    let depth = bits(word(n.saturating_sub(1)));
    let mut ctrl: Vec<_> = (0..depth).map(|_| Bits::new(n)).collect();
    subnet(0, 1, &mut ctrl, src, &mut buf, &mut color);
    ctrl
}

/// Pairs of nearby wires (positions 2k and 2k+1) have switches on
/// input (front) and output (rear) sides. Color each permutation edge
/// to decide which subnetwork (even or odd) it uses. Each pair on
/// either side must use both colors. This is a degree-2 bipartite
/// edge-coloring: alternating cycles, plus a path if size odd. Start
/// path at unpaired output with color even (then unpaired input at
/// other end will also get color even, as needed).
fn subnet(
    base: usize,
    stride: usize,
    ctrl: &mut [Bits],
    src: &mut [u32],
    buf: &mut [u32],
    color: &mut [u8],
) {
    let n = src.len();
    if n <= 1 {
        return;
    }
    let (layer, rest) = ctrl.split_first_mut().unwrap();
    if n == 2 {
        // Front control only
        layer.set(base, src[0] != 0);
        return;
    }

    // Build inverse for the walk.
    for (j, &i) in src.iter().enumerate() {
        buf[i as usize] = j as u32;
    }
    color[..n].fill(2);
    let m = n.div_ceil(2);
    for k in (0..m).rev() {
        let mut j = k * 2;
        while color[j] == 2 {
            color[j] = 0; // edge from src[j]
            let i = src[j] as usize ^ 1; // input mate
            if i == n {
                break;
            }
            let t = buf[i] as usize;
            color[t] = 1;
            j = t ^ 1;
        }
    }

    // For each switch, flip iff color disagrees with wire parity.
    for k in 0..n / 2 {
        let j = buf[2 * k] as usize;
        layer.set(base + 2 * k * stride, color[j] == 1); // front
        layer.set(base + (2 * k + 1) * stride, color[2 * k] == 1); // rear
    }

    // Subnet permutations, in buf
    for (j, &i) in src.iter().enumerate() {
        buf[(color[j] as usize) * m + j / 2] = i / 2;
    }
    subnet(base, stride * 2, rest, &mut buf[..m], &mut src[..m], color);
    subnet(base + stride, stride * 2, rest, &mut buf[m..], &mut src[m..], color);
}

#[test]
fn test_network() {
    let mut rng = 7u64;
    for n in 0..512 {
        let mut want: Vec<_> = (0..word(n)).collect();
        let mut got = want.clone();
        for i in 1..n {
            rng ^= rng << 7;
            rng ^= rng >> 9;
            want.swap(i, rng as usize % (i + 1));
        }
        let ctrl = controls(&mut want.clone());
        let mut layer = |k: usize, rear: bool| {
            let d = 1 << k;
            let offset = if rear { d } else { 0 };
            for i in 0..(n - d) {
                if i & d == 0 && ctrl[k].get(i + offset) {
                    got.swap(i, i + d);
                }
            }
        };
        for k in 0..ctrl.len() {
            layer(k, false);
        }
        for k in (0..ctrl.len()).rev() {
            layer(k, true);
        }
        assert_eq!(got, want);
    }
}
