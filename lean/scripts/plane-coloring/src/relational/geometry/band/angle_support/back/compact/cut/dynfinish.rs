//! Last stage: use context-uniform symbol masks before expanding
//! candidate members. Then cite previous bans on symbols, pairs,
//! or port pairs.

use super::*;
use crate::joins::factor::{Engine, Rel, Step};

/// Cite latest mask applicable to a cut; give explicit tokens.
pub(super) fn cite(c: Cuts, ctx: &Context, s: &mut Session, a: Atom) {
    if let Some(g) = ctx.groups.get(&Pred::Sym) {
        g.cite(s, a);
    }
    let head = Tm::var(PREF + c.rw, 0);
    let token = ctx.mask().token(head.extract(c.rw, K), head.resize(c.rw));
    let ts = crate::relational_algebra::Program::new(&[head], &[token])
        .eval(c.cuts.n(), &[&c.cuts.data()])
        .pop()
        .unwrap();
    let ix = Table::intern(ts).row(c.split(s.ix()).cut);
    s.cite(a, mask::NAME, ix);
}

/// Events columns: cut, d, zy (zone of y), set.
/// Members columns: set, y.
pub(super) fn show(
    e: &mut Engine,
    b: &crate::band_claims::Builder,
    m: mask::Mask,
    events: &Rel,
    members: &Rel,
) -> Step {
    let &[cut, d, _, set] = events.terms() else { unreachable!() };
    let y = members.terms()[1];

    let (j, ix) = b
        .origins()
        .iter()
        .enumerate()
        .find_map(|(j, o)| {
            let crate::band_claims::Origin::Claim(_, name, ix) = o else {
                return None;
            };
            (name == mask::NAME).then_some((j, *ix))
        })
        .unwrap();
    let cuts = e.scan(cut)?;
    e.learn(&cuts, b.query().rules[j].guard)?;

    let mask_id = m.id(ix, m.zone(y));
    let pos = m.pos(y);
    let part = m.chunk(pos);
    let bit = pos.resize(mask::BITS);
    let excluded = m.bitmap(mask_id, part);
    let events = e.select(events, &[cut, d, set, mask_id])?;

    // Per set, group its members by chunks of the position bitmap.
    // Give each such chunk an ID and a word of candidate bits.
    let (id, members, chunks) = e.index_keys(members, &[part, set])?;
    let marks = e.select(&members, &[id, bit])?.data();
    assert_eq!(mask::BITS, 6);
    let mut word = vec![0usize; chunks.n()];
    for (i, b) in marks[0].iter().zip(marks[1].iter()) {
        word[i.to_usize()] |= 1usize << b.to_usize();
    }
    let table = Table::intern(Column::from_fn(64, word.len(), |j| Bv::new(64, word[j])));
    let candidates = table.row(id);
    e.learn(&members, candidates.lshr(bit).resize(1))?;

    let diff = candidates.and(excluded.not());
    let uncovered = excluded.lshr(bit).resize(1).not();
    e.touch(&[uncovered])?;
    {
        let p = e.proof();
        assert!(p.knows(uncovered));
        p.mask_not(excluded, bit);
        p.mask_and(candidates, excluded.not(), bit);
    }

    // For each event enumerate remaining bits; then get y's.
    let tasks = e.join(&events, &chunks, &[set])?;
    let todo = e.expand_mask(&tasks, diff, bit)?;
    let actual = e.join(&todo, &members, &[id, bit])?;
    let actual = e.select(&actual, &[cut, d, y])?;
    e.tighten_dynamic(&actual)?;
    Ok(())
}
