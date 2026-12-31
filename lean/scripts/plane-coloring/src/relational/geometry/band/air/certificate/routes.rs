//! Flight and sight claims.
//!
//! * Flight whitelist per (context,bow), if all its realized flights
//!   must have a spot (go somewhere). Search for square support by
//!   frame and raw pipe pair: `post_course` allows joining from the bow
//!   back to this pair.
//! * Negative sight claims. Possible witnesses lie in buckets by
//!   endpoint types, distance category and far-frame orientation
//!   class. First certify a static bucket whitelist, then dynamic
//!   ones restricted to live squares.

use super::*;

pub(super) fn register(pack: &mut Pack, input: &Inputs) -> (Rule, Rule) {
    let spin = spin(pack);
    let station = station(pack);
    let fl = flight(pack, input, station, spin);

    let cosets = Cosets::new();
    deflect(pack, &cosets, spin);
    let (base, rows) = base(pack, &cosets, station, spin);
    let live = live(pack, input, &cosets, &rows, base);
    let si = sight(pack, input, &cosets, live);
    (fl, si)
}

fn spin(pack: &mut Pack) -> Rule {
    let rows = (0..T).flat_map(|t| ty(t).sym.iter().map(move |&g| gidx(g).app(&Bv::new(TY, t))));
    File::global(pack, "Air.spin", "Air.Spin", 0, rows).finish(pack, |s, _| {
        s.project(s.root(), "Air.spin_info");
    })
}

fn station(pack: &mut Pack) -> Rule {
    let rows = (0..source().sel.len()).flat_map(|z| {
        (0..4).filter(move |&u| eligible(square(z), u)).map(move |u| sq_corner(z, u))
    });
    File::global(pack, "Air.station", "Air.Station", 0, rows).finish(pack, |s, _| {
        let any = s.project(s.root(), "Air.station_info")[0];
        s.project(any, "Sq.any_valid");
        s.scan(any.key());
        s.scan(s.key().extract(SQ, IX));
    })
}

fn flight(pack: &mut Pack, input: &Inputs, station: Rule, spin: Rule) -> Rule {
    let mut f = File::split(pack, "Air.flight", "Air.Flight", EPOCH + CTX + BOW, RANK_W);
    for r in input.runs {
        for p in &r.passes {
            for &(i, x, ref options) in &p.flight {
                let prefix = Bv::pack(&[epoch(r), ctx(i), input.bow(i, x)]);
                f.list(
                    prefix,
                    &stamp(p.input_rank),
                    p.input_rank,
                    &stamp(r.stamp),
                    options.iter().map(|&y| q(y).app(&Bv::bool(true))),
                );
            }
        }
    }
    f.finish(pack, move |s, start| {
        let find = s.call(s.root(), "Air.flight_find", Tm::zero(0));
        let c = s.call(find.atoms[0], "Air.post_course", Tm::zero(0));

        spin.use_static(s, c.atoms[1]);
        s.scan(c.witness);
        station.use_static(s, c.atoms[0]);

        let one = c.atoms[2];
        let any = s.project(one, "Sq.one_any")[0];
        s.invoke(any);
        s.memo(one, "Sq.One.bad");

        s.activate(find.guarded[0]); // going flight, q formula
        let two = find.atoms[1];
        let far = s.project(two, "Sq.two_one")[1];
        square::use_one(s, far, start).scan(s);
        forbid_two(s, two);
    })
}

/// Classes of frame changes modulo the far stabilizer.
/// The classes themselves are only organizational; compatibility
/// for the relevant headings is certified by a claim below.
struct Cosets {
    table: Table,
    keys: Vec<Bv>,
}

const META: I = 2 * TY + SPAN;
const POINT: I = SQ + IX + GI;
const TABLE_G: I = 1 << GI;

fn bucket(t: I, u: I, k: I, r: I) -> Bv {
    Bv::pack(&[Bv::new(TY, t), Bv::new(TY, u), Bv::new(SPAN, k), Bv::new(GI, r)])
}

fn norm(u: I, g: I) -> I {
    if g >= 1440 { 0 } else { ty(u).sym.iter().map(|&h| h.mul(G(g)).0).min().unwrap() }
}

impl Cosets {
    fn new() -> Self {
        let mut keys = vec![];
        let mut data = Column::new(GI);
        for u in 0..T {
            let mut seen = vec![false; TABLE_G];
            for g in 0..TABLE_G {
                let r = norm(u, g);
                data.push(&Bv::new(GI, r));
                if !seen[r] {
                    seen[r] = true;
                    for t in 0..T {
                        for k in 0..3 {
                            keys.push(bucket(t, u, k, r));
                        }
                    }
                }
            }
        }
        Self { table: Table::lit(data), keys }
    }

    fn class(&self, t: Tm, h: Tm) -> Tm {
        self.table.row(t.app(h))
    }

    fn split(&self, w: Tm) -> (Tm, Tm) {
        let z = self.class(w.extract(TY, TY), w.extract(META, GI));
        let prefix = z.app(w.extract(0, META));
        (prefix, w.extract(META + GI, POINT))
    }
}

const DEFLECT: &str = "Air.deflect";
fn deflect(pack: &mut Pack, cosets: &Cosets, spin: Rule) {
    let w = pack.schema().key("Air.Deflect");
    let t = w.extract(0, TY);
    let h = w.extract(TY, GI);
    let l = w.extract(TY + GI, GI);
    pack.add(
        DEFLECT,
        Claim {
            pred: "Air.Deflect".into(),
            priority: 1,
            ix_w: 0,
            rank: Tm::zero(RANK_W),
            valid: Tm::bool(pack.prev().is_none_or(|d| d.contains(DEFLECT, &none()))),
            guard: Tm::bool(true),
            effect: cosets.class(t, h).eqb(cosets.class(t, l)),
        },
        move |s| {
            let a = s.project(s.root(), "Air.deflect_info")[0];
            spin.use_static(s, a);
            s.scan(h);
        },
    );
}

const ROW: &str = "Air.SightRow";
type Rows = std::collections::BTreeMap<Bv, Vec<(I, Bv)>>;

/// Static row whitelist. Also organize rows into buckets for later.
fn base(pack: &mut Pack, cosets: &Cosets, station: Rule, spin: Rule) -> (Rule, Rows) {
    let mut map = Rows::new();
    for b in &cosets.keys {
        map.insert(b.clone(), vec![]);
    }
    let mut rows = vec![];

    for id in 0..source().sel.len() {
        let z = square(id);
        for u in targets(z) {
            let gap = z.gap(u);
            if gap == 0 {
                continue;
            }

            let x = z.corner(u);
            let y = z.corner(u ^ 3);
            let k = match gap.min(neg(gap)) {
                1..=3 => 2,
                4 => 1,
                5 => 0,
                _ => unreachable!(),
            };
            let across = y.g.inv().mul(x.g);

            for &g in &ty(x.t).sym {
                let l = across.mul(g.inv()).0;
                let pos = gidx(g).app(&sq_corner(id, u));
                let w = bucket(x.t, y.t, k, l);
                let b = bucket(x.t, y.t, k, norm(y.t, l));
                rows.push(pos.app(&w));
                map.get_mut(&b).unwrap().push((id, pos));
            }
        }
    }
    let rule = File::global(pack, "Air.sight_base", ROW, 1, rows).finish(pack, move |s, _| {
        let a = s.project(s.root(), "Air.sightRow_info");
        station.use_static(s, a[0]);
        spin.use_static(s, a[1]);
    });
    (rule, map)
}

/// Within each bucket drop rows of dead squares.
fn live(pack: &mut Pack, input: &Inputs, cosets: &Cosets, rows: &Rows, base: Rule) -> Rule {
    let mut f = File::lists(pack, "Air.sight_live", ROW, RANK_W, |w| cosets.split(w), 0);
    for r in input.runs {
        let mut ok = vec![false; source().sel.len()];
        for &z in input.squares.alive(r.stamp) {
            ok[z as I] = true;
        }
        for (b, list) in rows {
            let allow = list.iter().filter(|(z, _)| ok[*z]).map(|(_, p)| p.clone());
            f.list(b.clone(), &stamp(r.stamp), r.static_rank, &none(), allow);
        }
    }
    f.finish(pack, move |s, _| {
        let a = s.root();
        base.use_static(s, a);
        let st = s.project(a, "Air.sightRow_info")[0];
        let any = s.project(st, "Air.station_info")[0];
        s.invoke(any);
    })
}

const POST_BAD: &str = "Air.post_bad";

fn sight(pack: &mut Pack, input: &Inputs, cosets: &Cosets, live: Rule) -> Rule {
    pack.memo(POST_BAD, "Air.Post", 2200, |s| {
        let a = s.project(s.root(), "Air.post_reach");
        s.memo(a[0], "N.MemoPair");
        s.memo(a[1], "Sq.One.bad");
    });
    pack.weight.insert(POST_BAD.into(), -3);

    // Aim lists per (epoch, context, bucket). At the first snapshot
    // when that bucket of near supports could be needed.
    const OFFSET: I = EPOCH + CTX;
    let mut aims = File::lists(
        pack,
        "Air.aim",
        "Air.Aim",
        0,
        |w| {
            let (b, pos) = cosets.split(w.extract(OFFSET, w.w() - OFFSET));
            (b.app(w.extract(0, OFFSET)), pos)
        },
        RANK_W,
    );

    let mut f = File::bans(pack, "Air.sight", "Air.Sight", 0);
    let mut covered = std::collections::BTreeSet::new();
    for r in input.runs {
        let prefix = |i, b| Bv::pack(&[epoch(r), ctx(i), b]);
        let mut lists = std::collections::BTreeMap::new();
        for p in &r.passes {
            for &(i, x, m) in &p.sight {
                let y = to_port(x);
                let t = input.node.entries[i as I].t;
                let u = input.node.entries[y.i].t;
                for k in bits(m as u64) {
                    let key = Bv::pack(&[epoch(r), ctx(i), q(x), Bv::new(SPAN, k)]);
                    f.ban(key, p.input_rank, &none());

                    let slot = prefix(i, bucket(t, u, k, norm(u, y.g.0)));
                    if covered.insert(slot.clone()) {
                        lists.insert(slot, vec![]);
                    }
                }
            }
        }

        input.squares.domains(r.stamp, |id, dom| {
            let id = id as I;
            let z = square(id);
            for u in targets(z) {
                if z.gap(u) == 0 {
                    continue;
                }
                let x = z.corner(u);
                let y = z.corner(u ^ 3);
                let k = match z.gap(u).min(neg(z.gap(u))) {
                    1..=3 => 2,
                    4 => 1,
                    5 => 0,
                    _ => unreachable!(),
                };
                let across = y.g.inv().mul(x.g);
                for &v in &dom[u] {
                    let p = to_port(v);
                    for &j in &input.node.entries[p.i].sym {
                        let g = j.mul(p.g);
                        let b = bucket(x.t, y.t, k, norm(y.t, across.mul(g.inv()).0));
                        if let Some(ps) = lists.get_mut(&prefix(small(p.i), b)) {
                            ps.push(gidx(g).app(&sq_corner(id, u)));
                        }
                    }
                }
            }
        });
        for (pref, ps) in lists {
            aims.list(pref, &none(), r.static_rank + 1, &stamp(r.stamp), ps);
        }
    }
    let aim = aims.finish(pack, move |s, start| {
        let a = s.project(s.root(), "Air.aim_info");
        live.use_list(s, a[0], start);
        s.memo(a[1], POST_BAD);
    });

    f.finish(pack, move |s, _| {
        let a = s.project(s.root(), "Air.sight_seek");
        let d = s.cite(a[0], DEFLECT, Tm::zero(0));
        s.activate(d);
        aim.use_static(s, a[1]);
        s.memo(a[2], POST_BAD);
        forbid_two(s, a[3]);
    })
}
