//! Factor joins in the proof of the Seek losses.
//!
//! The proof is by contradiction. Consider an occurrence that has
//! supposedly been banned here. Its index in the log is one of `rows`.
//! If the two pipes are x, y, the challenge gives us z, a witness
//! for the mandatory mark. Each side (xz, zy) has a gap. By earlier
//! bans, neither side gap is arbitrary. We show the two remaining
//! masks of allowed gaps are incompatible with the required total gap.
//! In the unary case, just say the xz gap has no option.
//!
//! First, at the batch level (context, rank, marker), restrict z to
//! those in the marker that aren't yet symbol-banned. Factoring out y
//! etc., for each (batch, x, z) compute an upper gap mask via the
//! static Book bound and pair ledger bans. Likewise (batch, y, z).
//! So we can take final relation of possible (batch, x, y, totalGap, z),
//! attach the two masks, deduplicate (totalGap, masks), and only then
//! need to actualize both gaps through the feasibility constraint.
//!
//! These are untrusted-generator scripts; all domain pruning and upper
//! bounds used must become checked proofs. In particular we must show
//! each mask really over-approximates the possible gap.

use crate::band_claims::{Builder, Origin, Pack};
use crate::joins::factor::{Engine, Rel, Step};
use crate::relational_algebra::{Bv, Column, Program, Table, Tm};

pub(super) fn seek(r: &mut Pack, name: &str, unary: bool, gaps: Tm) {
    r.certify_with_dynamic(name, move |b| {
        crate::joins::factor::prove_dynamic(b.query(), |e| seek_impl(b, e, unary, gaps))
    });
}

fn seek_impl(b: &Builder, e: &mut Engine, unary: bool, gaps: Tm) -> Step {
    let rows = e.scan(b.ix())?;
    let query = &b.calls()[0]; // seek or seek_one

    let (covered, key) = b
        .origins()
        .iter()
        .enumerate()
        .find_map(|(i, o)| {
            if let Origin::Claim(a, n, _) = o
                && n == "N.Covered"
            {
                Some((i, a.key()))
            } else {
                None
            }
        })
        .unwrap();

    // At a hypothetical solution. The query has chosen z and gaps,
    // between the two data pipes or after just one of them.
    let c = b.key().extract(0, 24);
    let x = b.key().extract(24, 12);
    let z = query.witness.extract(0, 12);
    let d = query.witness.extract(12, 4);
    let m = key.extract(0, 24);

    e.learn(&rows, b.query().rules[covered].guard)?;

    let rows = e.tighten_dynamic(&rows)?;
    let rows = with_ix(e, &rows)?;

    // Join to marker coverage only after deduplicating contexts.
    let batches = e.distinct(&rows, &[m, c, b.rank()])?;
    let batch = batches.frame().i();
    let batches = with_ix(e, &batches)?;
    let mut scans = b
        .query()
        .cfg
        .hints
        .iter()
        .filter_map(|h| if let crate::joins::Hint::Scan(t) = h { Some(*t) } else { None });
    let markers = e.scan(scans.nth(1).unwrap())?;

    let marked = e.join(&batches, &markers, &[m])?;
    let possible = e.tighten_dynamic(&marked)?;
    let possible = with_ix(e, &possible)?;
    let triples = e.join(&rows, &possible, &[batch])?;

    let left = envelope(e, b, &rows, &possible, batch, c, x, x, z, d, gaps, 0)?;
    if unary {
        let distinct = e.distinct(&triples, &[left])?;
        let scan = e.scan(d)?;
        let bits = e.join(&distinct, &scan, &[])?;
        e.tighten(&bits)?;
        return Ok(());
    }
    let y = b.key().extract(40, 12);
    let d2 = query.witness.extract(16, 4);
    let right = envelope(e, b, &rows, &possible, batch, c, y, z, y, d2, gaps, 1)?;

    let g = b.key().extract(36, 4);
    finish(e, &triples, g, d, d2, left, right)
}

fn with_ix(e: &mut Engine, r: &Rel) -> Step<Rel> {
    let mut cols = r.frame().cols().to_vec();
    cols.push(Tm::index(r.n()));
    let mut names = r.terms().to_vec();
    names.push(r.frame().i());
    e.rel(r.frame().with(cols), names)
}

fn bit(set: Tm, i: Tm) -> Tm {
    set.lshr(i).extract(0, 1)
}

// Dynamic upper mask on a side pair. The cursor depends only on row
// cursor and possible marker cursor (same as triples join pattern).
fn envelope(
    e: &mut Engine,
    b: &Builder,
    rows: &Rel,
    zs: &Rel,
    batch: Tm,
    c: Tm,
    p: Tm,
    a: Tm,
    k: Tm,
    d: Tm,
    gaps: Tm,
    side: usize,
) -> Step<Tm> {
    let sides = e.distinct(rows, &[batch, p])?;
    let pairs = e.join(&sides, zs, &[batch])?;
    let raw = gaps.subst(|v| if v == Tm::var(12, 0) { a } else { k });
    e.touch(&[bit(raw, d)])?;
    assert!(e.proof().knows(bit(raw, d)));

    // shape envelope data.
    let keys = e.select(&pairs, &[c, a, k, b.rank(), raw])?;
    // ledger citation
    let choice = b
        .origins()
        .iter()
        .enumerate()
        .filter_map(|(i, o)| {
            if let Origin::Claim(_, n, _) = o
                && n == "N.Pair"
            {
                Some(i)
            } else {
                None
            }
        })
        .nth(side);
    let Some(choice) = choice else { return Ok(raw) };
    let mask = bounds(&keys, &b.query().cfg.dynamic[&choice]);
    let mask = Table::intern(mask);
    let ok = mask.row(pairs.frame().i());

    // Add data as column. Branch on the unlikely hole.
    let mut names = keys.terms().to_vec();
    names.push(ok);
    let mut cols = keys.frame().cols().to_vec();
    cols.push(mask.row(Tm::index(keys.n())));
    let keys = e.rel(keys.frame().with(cols), names)?;
    e.branch(bit(ok, d).not(), |e| {
        // Only where the mask differs is there anything to check.
        // On each distinct pair (raw, narrowed), find the holes and
        // join back: these are the actual bans we rely on.
        e.branch(raw.eqb(ok), |_| Ok(()))?;
        let narrowed = e.retain(&keys, &[keys.pos(4).eqb(keys.pos(5)).not()])?;
        let masks = e.distinct(&narrowed, &[raw, ok])?;
        let scan = e.scan(d)?;
        let comb = e.join(&masks, &scan, &[])?;
        let bits = e.tighten(&comb)?;
        let holes = e.join(&narrowed, &bits, &[raw, ok])?;
        e.filter_dynamic(&holes, &[choice])?;
        Ok(())
    })?;

    Ok(ok)
}

// Compute the needed data for an upper mask (only as a hint).
fn bounds(keys: &Rel, dynban: &crate::joins::Dynamic) -> Column {
    let c = Tm::var(24, 0);
    let x = Tm::var(12, 1);
    let y = Tm::var(12, 2);
    let t = Tm::var(keys.pos(3).w(), 3);
    let g = Tm::var(4, 4);
    let test = dynban.computed(&[Tm::pack(&[c, x, g, y]), Tm::bool(true), t]).0;
    let program = Program::new(&[c, x, y, t, g], &[test]);
    let data = keys.data();
    let mut ids = Vec::new();
    let mut ds = Column::new(4);
    let mut upper = vec![0; keys.n()];
    for i in 0..keys.n() {
        let raw = data[4].word(i, 0);
        upper[i] = (raw & 1) as usize;
        for g in 1..12 {
            if raw >> g & 1 != 0 {
                ids.push(i);
                ds.push(&Bv::new(4, g));
            }
        }
    }
    let mut inputs: Vec<_> = data[..4].iter().map(|c| c.select(&ids)).collect();
    inputs.push(ds);
    let checks = program.eval(ids.len(), &inputs.iter().collect::<Vec<_>>());
    for (j, i) in ids.into_iter().enumerate() {
        upper[i] |= (checks[0].word(j, 0) << inputs[4].word(j, 0)) as usize;
    }

    Column::from_fn(12, upper.len(), |i| Bv::new(12, upper[i]))
}

fn finish(e: &mut Engine, triples: &Rel, g: Tm, d: Tm, d2: Tm, left: Tm, right: Tm) -> Step {
    let paths = e.distinct(triples, &[g, left, right])?;
    let scan = e.scan(d)?;
    let x = e.join(&paths, &scan, &[])?;
    let x = e.tighten(&x)?;
    let scan = e.scan(d2)?;
    let f = e.join(&x, &scan, &[])?;
    e.tighten(&f)?;
    Ok(())
}
