//! Factor through a blocker key.
//!
//! The cursor carries a key, an index `lo`, and a mask `W` with bit `lo` set.
//! A test on the key is known to pass at `lo`. Remove the bits where it fails.
//!
//! For each key, give one mask `M` covering all failures in the input masks
//! for that key. Prove that each bit of `M` fails the test. Subtracting `M`
//! from `W` then preserves bit `lo`.

use super::*;

pub(super) fn go(
    e: &mut Engine,
    words: &Rel,
    lo: Tm,
    key: &[Tm],
    test: impl Fn(&[Tm], Tm) -> Tm,
) -> Step<Rel> {
    let w = words.terms()[MASK];
    // The gated term follows by Boolean reasoning on the activation.
    e.branch(test(key, lo).not(), |_| Ok(()))?;

    let (id, left, right) = e.index_keys(words, key)?;
    let test = test(&right.cols()[..key.len()], Tm::var(6, right.cols().len()));
    let mut unions = union(e, &left, right.n());
    failures(&right.data(), &mut unions, test);
    let masks = Table::intern(Column::from_fn(64, right.n(), |j| Bv::new(64, unions[j] as usize)));

    // Refute lo ∈ M(id). Expand firing bits on these keys, then
    // activate the single test.
    let m = masks.row(id);
    e.branch(bit(m, lo), |e| {
        let mut cols = right.cols();
        let arity = cols.len();
        cols.push(masks.row(cols[arity - 1]));
        let r = e.expand_mask(&right.map(&cols), m, lo)?;
        let mut cols = r.cols();
        cols.remove(arity);
        e.retain(&r.map(&cols), &[test])?;
        Ok(())
    })?;

    // Subtract on left.
    let mut cols = left.cols();
    let ptr = cols.pop().unwrap();
    cols[MASK] = cols[MASK].and(masks.row(ptr).not());
    let words = left.map(&cols);
    let p = e.proof();
    p.mask_not(m, lo);
    p.mask_and(w, m.not(), lo);
    Ok(words)
}

/// Which bits are wanted at each key (union of W's).
fn union(e: &mut Engine, left: &Rel, n: usize) -> Vec<u64> {
    let f = left.frame();
    let w = f.cols();
    let cols = f.optimize(e.proof(), &[w[MASK], *w.last().unwrap()]);
    let i = Tm::index(left.n());
    let range = Column::from_fn(i.w(), left.n(), |j| Bv::new(i.w(), j));
    let data = crate::relational_algebra::Program::new(&[i], &cols).eval(left.n(), &[&range]);
    let mut out = vec![0; n];
    for j in 0..left.n() {
        out[data[1].word(j, 0) as usize] |= data[0].word(j, 0);
    }
    out
}

/// Intersect these with actual blockers by the selected test.
pub(super) fn failures(data: &[Column], masks: &mut [u64], test: Tm) {
    let mut vars: Vec<_> = data.iter().enumerate().map(|(j, c)| Tm::var(c.w(), j)).collect();
    vars.push(Tm::var(6, vars.len()));
    let prog = crate::relational_algebra::Program::new(&vars, &[test]);

    let batch = 4096;
    for start in (0..masks.len()).step_by(batch) {
        let mut ids = vec![];
        let mut bits = Column::new(6);
        for (j, &m) in masks[start..].iter().enumerate().take(batch) {
            let mut m = m;
            while m != 0 {
                ids.push(start + j);
                bits.push(&Bv::new(6, m.trailing_zeros() as usize));
                m &= m - 1;
            }
        }
        let mut cols: Vec<_> = data.iter().map(|c| c.select(&ids)).collect();
        cols.push(bits);
        let ok = prog.eval(ids.len(), &cols.iter().collect::<Vec<_>>()).pop().unwrap();
        let bits = cols.last().unwrap();
        for (i, j) in ids.into_iter().enumerate() {
            if ok.word(i, 0) != 0 {
                masks[j] &= !(1 << bits.word(i, 0));
            }
        }
    }
}
