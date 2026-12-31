//! Factored proof of serial cuts.

mod ports;

use super::*;
use crate::joins::factor::{Engine, Rel, Step};

/// Static geometry possibilities:
///   * a column is either from an anchor symbol x, or pinning
///     from the word origin. In the first case we'll sometimes
///     only need to know its zone.
///   * serial witness (challenging us): a symbol y at a gap d
///     from the anchor. We know constraints on d and y's zone
///     given destination cells and the anchor's zone. So we can
///     enumerate layouts before considering concrete symbols.
///   * positive join by a cut state (member of a tone mask at
///     destination cells), negative check for a crossing (either
///     witness is at gap 0, or predecessor state outside cut).
///
/// See [crate::joins::factor] for conventions.
pub(super) fn show(
    e: &mut Engine,
    b: &crate::band_claims::Builder,
    c: Cuts,
    z: Tm,
    epoch: Tm,
    i: &Instance,
) -> Step<(Rel, Rel)> {
    let t = c.split(b.ix());
    let k = b.key();
    let sp = k.resize(7);
    let has = k.extract(K, 1);
    let x = k.extract(K + 1, XW);
    let dir = k.extract(PREF - 1, 1);
    let dst = tones(k);
    let dc = cells(k);

    let step = &b.calls()[0];
    let y = step.witness.resize(XW);
    let d = step.witness.extract(XW, 4);
    let zx = crate::band_claims::sub(&[k.resize(K), x])(z).resize(4);
    let zy = crate::band_claims::sub(&[k.resize(K), y])(z).resize(4);

    let pre = step.atoms[1];
    let h = pre.guard();
    let src = tones(pre.key());
    let p = c.fill(t.cut, pre.key());

    let shape = c.shape.row(t.cut);
    let m = c.mask.row(t.slot);
    let n = c.mask.row(p.slot);
    let sel = c.slot_hit(p, pre.key());

    // Slice (forget actual context); cell slice (forget anchor
    // except zone); query form (about y but not x); palette.
    let slice = Tm::pack(&[x, epoch, dir, has, shape, sp]);
    let cell = Tm::pack(&[zx, epoch, dir, has, shape, sp]);
    let question = Tm::pack(&[epoch, h, sel, n, m, dir, zy, sp]);
    let geok = Tm::pack(&[has, dir, zx, d, zy]);
    let rayk = y.app(dir);
    let lower = b.rank().ult(b.rank()).not();

    e.touch(&[slice, cell, question, dc, geok, rayk, lower])?;
    let cuts = e.scan(t.cut)?;
    e.learn(&cuts, lower)?; // for recursive citation
    let rwl = b
        .origins()
        .iter()
        .position(|o| matches!(o,crate::band_claims::Origin::Claim(_,name,_) if name=="E.RWL"));
    let (cmp, death) = if let Some(j) = rwl {
        let r = b.query().rules[j];
        e.learn(&cuts, r.guard)?;
        let crate::relational_algebra::Node::Ult(time, death) = r.effect.node() else {
            unreachable!()
        };
        (Some(time), death)
    } else {
        (None, Tm::zero(0))
    };
    let (slice_id, cuts, slices) = e.index_keys(&cuts, &[slice])?;
    let (cell_id, slices, cells) = e.index_keys(&slices, &[cell])?;

    let geo = e.scan(geok)?;
    let geo = e.tighten(&geo)?;
    let slots = e.scan(t.slot)?;
    let layout = e.join(&cells, &slots, &[shape])?;
    let layout = e.join(&layout, &geo, &[has, dir, zx, dc])?;
    let layout = e.select(&layout, &[cell_id, d, question])?;
    // A non-seed with full predecessor mask cannot cross; deal with
    // those before considering individual colours.
    let full = full_mask(c);
    let layout = if let Some(w) = full {
        let all = h.and(sel).and(n.eqb(w));
        let test = e.locate(&layout, &[all])?[0];
        e.branch(all, |e| {
            let s = e.scan(src)?;
            e.tighten(&s)?;
            Ok(())
        })?;
        e.retain(&layout, &[test.not()])?
    } else {
        layout
    };
    let (qid, layout, questions) = e.index_keys(&layout, &[question])?;

    // Candidates crossing the cut (no numerical context or anchor
    // required). Recursive citation can now exclude every candidate
    // that is not a seed and also not coming from outside. We do this
    // at palette granularity, then factor the relation mapping questions
    // to palettes as a mapping to sets of palettes.
    let rays = e.scan(rayk)?;
    let rays = e.tighten(&rays)?;
    let (palette, rays, palettes) = e.index_keys(&rays, &[src, death, dst, dir, zy, sp])?;
    let members = e.scan(t.member)?;
    let keys = [dst, dir, zy, sp];

    // Start by pairing masks with colours. Use only occurring
    // colours (helps with full masks).
    let colours = e.distinct(&palettes, &keys)?;
    let request = [m, dir, zy, sp];
    let asks = e.distinct(&questions, &request)?;
    let paint = e.join(&asks, &colours, &[dir, zy, sp])?;
    let paint = e.join(&paint, &members, &[dst, m])?;
    let xs = e.join(&questions, &paint, &request)?;
    let ys = if let Some(time) = cmp {
        e.join_range(&xs, &palettes, &keys, time, death)?
    } else {
        e.join(&xs, &palettes, &keys)?
    };
    let ys = e.tighten(&ys)?;
    let (a, na, colours) = e.split_index(&ys, qid, questions.n(), &[palette])?;

    // Bring back the anchor; now filter both static port constraints.
    let layout = use_class(e, &layout, &[cell_id, d, zy, a], na)?;
    let jobs = e.join(&slices, &layout, &[cell_id])?;
    let v = ports::Data { unit: sp.app(zy), x, y, has, d, a };
    let (input, n, left, sets) = ports::both(e, i, v, &jobs, palette, &colours, &rays)?;
    let jobs = use_class(e, &left, &[slice_id, d, zy, input], n)?;

    // The remaining possibilities need contexts. Represented as
    // (cut,d,zy,set_of_y) and (set_of_y,y).
    let events = e.join(&cuts, &jobs, &[slice_id])?;
    let events = e.select(&events, &[t.cut, d, zy, input])?;
    let members = e.select(&sets, &[input, y])?;
    Ok((events, members))
}

/// Final term: class; keep rows where this isn't the missing-class token.
fn use_class(e: &mut Engine, r: &Rel, terms: &[Tm], n: usize) -> Step<Rel> {
    let s = e.select(r, terms)?;
    e.retain(&s, &[s.pos(terms.len() - 1).below(n)])
}

/// If there is a full mask, return its id literal.
fn full_mask(c: Cuts) -> Option<Tm> {
    let table = c.members.data();
    let width = table.w() - 8;
    let mut last = None;
    let mut count = 0;
    for row in table.iter() {
        let mask = row.extract(8, width);
        if last.as_ref() != Some(&mask) {
            count = 0;
        }
        count += 1;
        if count >= 256 {
            return Some(Tm::lit(mask));
        }
        last = Some(mask);
    }
    None
}
