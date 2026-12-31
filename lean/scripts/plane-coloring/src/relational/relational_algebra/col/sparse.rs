//! Choosing representations for literals not subject to external
//! constraints. In particular expose large zero bitfields so slicing
//! and lookup payload simplification can eliminate them. Use only for
//! Table::lit and similar. This splitting (but not the eventual packed
//! representation in the certificate) depends only on the value.

use super::*;

impl Col {
    pub(crate) fn sparse(base: Rc<Column>) -> Col {
        let (n, w) = (base.len(), base.w());
        if w > 4096 {
            return Col::data(base);
        }
        if n == 0 || w == 0 {
            return Op::Lit(n, Bv::zero(w)).col();
        }

        let first = base.get(0);
        // Is the literal a repeated constant? Identity? Which bit
        // positions are used?
        let mut same = true;
        let mut index = true;
        let mut used = vec![0; w.div_ceil(64)];
        let mask = u64::MAX >> (64 - w.min(64));
        for i in 0..n {
            for (j, u) in used.iter_mut().enumerate() {
                let x = base.word(i, j);
                if same && x != first.word(j) {
                    same = false;
                }
                if index {
                    let y = if j == 0 { i as u64 & mask } else { 0 };
                    if x != y {
                        index = false;
                    }
                }
                *u |= x;
            }
            if w <= 64 && used[0] == mask && !same && !index {
                break;
            }
        }
        if same {
            return Op::Lit(n, first).col();
        }
        if index {
            return Op::Index(n, w).col();
        }

        // Fragmentation can increase symbolic optimization proof sizes.
        if n < 2048 {
            return Col::data(base);
        }
        let zero = |i: usize| used[i / 64] >> (i % 64) & 1 == 0;

        // Nontrivial runs of unused bits. Don't excessively fragment.
        let data = |start, end| {
            Col::source(Source { base: base.clone(), start, w: end - start, one: false })
        };
        let (mut pieces, mut pos, mut i) = (vec![], 0, 0);
        while i < w {
            if !zero(i) {
                i += 1;
                continue;
            }
            let start = i;
            while i < w && zero(i) {
                i += 1;
            }

            let min = if start == 0 || i == w { 3 } else { 5.max(w / 48) };
            if i - start >= min {
                if start > pos {
                    pieces.push(data(pos, start));
                }
                pieces.push(Op::Lit(n, Bv::zero(i - start)).col());
                pos = i;
            }
        }
        if pos < w {
            pieces.push(data(pos, w));
        }
        app(&pieces)
    }
}

/// Low to high.
fn app(xs: &[Col]) -> Col {
    if xs.len() == 1 {
        return xs[0];
    }
    let (lo, hi) = xs.split_at(xs.len() / 2);
    Op::App(app(hi), app(lo)).col()
}
