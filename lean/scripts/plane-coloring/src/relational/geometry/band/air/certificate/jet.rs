//! Jet pressure.

use super::*;

/// Draw lists (ordered mark-response bows) at the run's static rank.
fn draw(pack: &mut Pack, input: &Inputs) -> Rule {
    let mut f = File::split(pack, "Air.draw_list", "Air.Draw", CTX + 2 * MARK, 0);
    for r in input.runs {
        let rank = r.static_rank;
        for &(i, [a, b], ref xs) in &r.moves {
            let prefix = Bv::pack(&[ctx(i), ctx(a), ctx(b)]);
            f.list(prefix, &stamp(rank), rank, &none(), xs.iter().map(|&x| input.bow(i, x)));
        }
    }
    f.finish(pack, |s, _| {
        let call = s.call(s.root(), "Air.draw_hits", Tm::zero(0));
        s.scan(call.witness);

        let pair = call.atoms[0];
        for sym in s.project(pair, "N.pair_proj") {
            s.project(sym, "N.SymOK");
            s.memo(sym, "N.MemoSym");
        }
        s.memo(pair, "N.MemoPair");
        // Positive hooks for each hit, to search pipe possibilities
        s.invoke(call.atoms[1]);
        s.invoke(call.atoms[2]);
    })
}

fn wind(pack: &mut Pack) -> Rule {
    let mut xs = vec![];
    super::super::wind::tests(|ds, k| {
        let mut v = Vec::from(ds.map(|d| Bv::new(GAP, d)));
        v.push(Bv::new(SPAN, k));
        xs.push(Bv::pack(&v));
    });
    let f = File::global(pack, "Air.wind", "Air.Tests", 0, xs);
    f.finish(pack, |s, _| {
        s.project(s.root(), "Air.tests_imp");
        // d,p,r,e,q,s,k. Feasible(d,p,r) etc.
        for i in [0, 2, 4, 1, 3, 5] {
            s.scan(s.key().extract(i * GAP, GAP));
        }
    })
}

/// Cross-bow masks
fn breeze(pack: &mut Pack, input: &Inputs) -> Rule {
    let wind = wind(pack);
    let mut f = File::split(pack, "Air.breeze_list", "Air.Breeze", CTX + 2 * BOW, 0);
    for r in input.runs {
        let rank = r.static_rank;
        for &(i, x, y, mask) in &r.breeze {
            let prefix = Bv::pack(&[ctx(i), input.bow(i, x), input.bow(i, y)]);
            f.list(
                prefix,
                &stamp(rank),
                rank,
                &none(),
                bits(mask as u64).map(|k| Bv::new(SPAN, k)),
            );
        }
    }
    f.finish(pack, move |s, _| {
        let atoms = s.project(s.root(), "Air.breeze_wind");
        s.scan(s.key().extract(CTX + 2 * BOW, SPAN));
        wind.use_static(s, atoms[0]);
        for &a in &atoms[1..] {
            s.memo(a, "N.MemoPair");
        }
    })
}

/// Exact negative facts, proved using these constraints jointly.
pub(super) fn register(pack: &mut Pack, input: &Inputs, flight: Rule, sight: Rule) -> Rule {
    let draw = draw(pack, input);
    let breeze = breeze(pack, input);

    const PLAY: I = EPOCH + 2 * MARK;
    let mut f = File::bans(pack, "Air.jet", "Air.Jet", PLAY + 2 * RANK_W);
    for r in input.runs {
        for p in &r.passes {
            for &(i, x, [a, b], ref banned) in &p.bans {
                let pay = Bv::pack(&[
                    epoch(r),
                    ctx(a),
                    ctx(b),
                    stamp(r.static_rank),
                    stamp(p.input_rank),
                ]);
                for &y in banned {
                    f.ban(Bv::pack(&[ctx(i), input.bow(i, x), q(y)]), p.rank, &pay);
                }
            }
        }
    }
    f.finish(pack, move |s, pay| {
        let early = pay.extract(PLAY, RANK_W);
        let latest = pay.extract(PLAY + RANK_W, RANK_W);
        let atoms = s.call(s.root(), "Air.jet_press", pay.extract(0, PLAY)).atoms;
        draw.use_list(s, atoms[0], early);
        breeze.use_list(s, atoms[1], early);
        flight.use_list(s, atoms[2], latest);
        sight.ban(s, atoms[3]);
    })
}
