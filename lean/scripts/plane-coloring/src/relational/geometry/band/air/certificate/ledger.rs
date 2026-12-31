//! Reasons for additional One/Two bans: path consistency and jet projections.

use super::*;

const PATH_PAY: I = RANK_W + IX;

pub(super) fn register(pack: &mut Pack, input: &Inputs, jet: Rule) {
    let mut one = Log::new(ONE, RANK_W, PATH_PAY);
    let mut path = Log::new(TWO, RANK_W, PATH_PAY);
    let mut press = Log::new(TWO, RANK_W, 2 * GI);
    let mut miss = Log::new(TWO, RANK_W, 0);

    for r in input.runs {
        let pay = |k: u8| Bv::new(IX, k as I).app(&stamp(r.stamp));
        for c in &r.charts {
            let base = Bv::new(SQ, c.sq).app(&epoch(r));
            let end = |x: u16| {
                let i = x as I;
                let u = i % 4;
                q(c.ports[u][i / 4]).app(&Bv::new(IX, u))
            };
            let pair = |x, y| end(y).app(&end(x)).app(&base);

            for &(rank, ref rows) in &c.one {
                for &(x, k) in rows {
                    one.push(&end(x).app(&base), rank, &pay(k));
                }
            }
            for &(rank, ref rows) in &c.path {
                for &(x, y, k) in rows {
                    path.push(&pair(x, y), rank, &pay(k));
                }
            }

            for &(rank, ref rows) in &c.jet {
                for &(x, y, j) in rows {
                    let why = paths::Reason::decode(j);
                    let key = if (x as I) % 4 == why.near { pair(x, y) } else { pair(y, x) };
                    let pay = Bv::pack(&[gidx(why.near_k), gidx(why.far_k)]);
                    press.push(&key, rank, &pay);
                }
            }
            for &(x, y) in &c.miss.1 {
                miss.push(&pair(x, y), c.miss.0, &none());
            }
        }
    }

    pack.lazy_reason("Sq.One", "Air.vertex", one.keys.len(), select(one), |s, pay| {
        let a = s.project(s.root(), "Sq.one_double")[0];
        via_path(s, a, pay, false);
    });
    pack.lazy_reason("Sq.Two", "Air.path", path.keys.len(), select(path), |s, pay| {
        via_path(s, s.root(), pay, true);
    });
    pack.lazy_reason("Sq.Two", "Air.press", press.keys.len(), select(press), move |s, pay| {
        s.scan(s.ix());
        let a = s.call(s.root(), "Air.project_jet", pay).atoms[0];
        jet.ban(s, a);
    });
    pack.lazy_reason("Sq.Two", "Air.miss", miss.keys.len(), select(miss), |s, _| {
        // Already absent at snapshot opening
        s.scan(s.ix());
        forbid_two(s, s.root());
    });
}

fn select(log: Log) -> impl FnOnce(Option<&[usize]>) -> Log {
    move |ids| if let Some(ids) = ids { log.select(ids) } else { log }
}

fn via_path(s: &mut Session, a: Atom, pay: Tm, both: bool) {
    s.scan(s.ix());
    let atoms = s.call(a, "Air.two_path", pay.extract(RANK_W, IX)).atoms;
    // Narrow by square whitelist at the tested corner.
    let b = s.project(atoms[0], "Sq.two_one")[1];
    square::use_one(s, b, pay.extract(0, RANK_W)).scan(s);
    forbid_two(s, atoms[0]);
    if both {
        forbid_two(s, atoms[1]);
    }
}
