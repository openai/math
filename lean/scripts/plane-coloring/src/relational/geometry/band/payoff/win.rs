//! Try assigning knot biases to surviving final nodes. Check the Payoff
//! goals (as a convenience to the solver; untrusted). Return false at
//! first failure. For D-D lanes, use full Join (want absent) if available,
//! half constraints always.
//!

use super::Row;
use crate::geometry::band::*;
use std::{collections::BTreeSet, path::Path};

const UNIVERSE: Color = 63;
const HERE: Color = 15;

fn sub(a: Color, b: Color) -> bool {
    a & b == a
}
fn one(a: Color) -> bool {
    a.count_ones() == 1
}
fn tip(p: Pipe, nar: Color) -> bool {
    (p.l == nar) != (p.r == nar)
}

fn hit(p: Pipe, wide: Color, outer: Color) -> bool {
    p.on()
        && p.pal() & HERE == wide
        && sub(outer, p.pal())
        && !(p.t == S && sub(p.g.color(3), wide | outer))
}

/// A sufficient test of the pipe, spacing goals; also set a flag
/// if any surviving node symbol appears inconsistent with the edge goal.
fn node(v: &VVert, wide: Color) -> Result<(Row, bool), String> {
    let nar = HERE ^ wide;
    let mut suspect = false;
    let mut side_n = vec![];
    for &i in &v.a.ps {
        let p = pipe(D, i);
        if !p.on() {
            continue;
        }
        if p.t != D {
            if sub(nar, p.pal()) {
                return Err(format!("non-D sees narrow: {i}"));
            }
            continue;
        }
        let seen = HERE & p.pal();
        if tip(p, nar) {
            side_n.push(i);
        }

        // Narrow or wide edge forces >=3 common; otherwise shaft.
        // In shaft case warmth determines bias uniquely.
        if seen.count_ones() == 2 && seen != (if p.hot == 0 { wide } else { nar }) {
            suspect = true;
        }
    }

    let mark = |outer| {
        (0..v.n)
            .find(|&m| {
                v.a.ps.iter().all(|&i| v.dot[i] & (1 << m) == 0 || hit(pipe(D, i), wide, outer))
            })
            .map(|m| v.marks[m])
            .ok_or_else(|| format!("no hit mark outer={outer}"))
    };
    let row = (v.ctx, wide == 10, mark(16)?, mark(32)?);

    for &i in &side_n {
        for &j in &v.a.ps {
            if pipe(D, j).t == D && (v.a.get(i, 2, j) || v.a.get(i, 10, j)) {
                return Err(format!("spacing {i} {j}"));
            }
        }
    }

    Ok((row, suspect))
}

fn choose(v: &VVert) -> Result<Row, String> {
    match (node(v, 5), node(v, 10)) {
        (Err(a), Err(b)) => Err(format!("ctx {}: AC {a}; BD {b}", v.ctx)),
        (Ok((row, _)), Err(_)) | (Err(_), Ok((row, _))) => Ok(row),
        (Ok((a, x)), Ok((b, y))) => {
            if x == y {
                eprintln!("Ambiguous bias ctx {}", v.ctx);
            }
            Ok(if x && !y { b } else { a })
        }
    }
}

struct Tips {
    orig: Port,
    canon: Port,
    pal: Color,
    wide: Color,
    nar: Color,
    tip: bool,
    warm: bool,
}

fn shaft(x: &Tips, y: &Tips) -> bool {
    x.warm && !y.warm && x.nar == y.wide && x.pal ^ y.nar == UNIVERSE && x.wide ^ y.pal == UNIVERSE
}

fn edge_ok(x: &Tips, y: &Tips) -> bool {
    if x.tip != y.tip {
        return false;
    }
    if x.tip {
        return sub(x.nar, y.pal) && sub(y.nar, x.pal) && one(x.nar & y.nar);
    }
    shaft(x, y)
        || shaft(y, x)
        || (sub(x.wide, y.pal)
            && sub(y.wide, x.pal)
            && one(x.wide & y.wide)
            && (x.pal & y.pal).count_ones() == 3)
}

fn tips(n: &Net, l: &LaneX, r: usize, rows: &[Row]) -> Vec<Tips> {
    let half = l.half[r].iter().map(|(p, _)| *p).collect::<BTreeSet<_>>();
    let side = l.sp()[r];
    let mut out = vec![];
    for &(i, flip, _, _) in rows {
        let wide = if flip { 10 } else { 5 };
        let nar = HERE ^ wide;
        for &g in &ty(D).sym {
            let orig = Port { i, g };
            let canon = Port { i, g: n.cos[i].norm(g) };

            let p = orig.pivot(side);
            if !half.contains(&canon) || !n.nodes.vs[i].a.get(p, 0, p) {
                continue;
            }
            let h = side.g.mul(g.inv());
            out.push(Tips {
                orig,
                canon,
                pal: h.color(HERE),
                wide: h.color(wide),
                nar: h.color(nar),
                tip: tip(pipe(D, p), nar),
                warm: pipe(D, p).hot != 0,
            });
        }
    }
    out
}

fn lane(n: &Net, l: &LaneX, rows: &[Row]) -> Result<(), String> {
    let xs = tips(n, l, 0, rows);
    if xs.is_empty() {
        return Ok(());
    }
    let ys = tips(n, l, 1, rows);
    let joined = l
        .join
        .as_ref()
        .filter(|j| j.want.is_none())
        .map(|j| j.rows.iter().map(|(pp, _)| *pp).collect::<BTreeSet<_>>());
    for x in &xs {
        for y in &ys {
            if !edge_ok(x, y) && joined.as_ref().is_none_or(|set| set.contains(&[x.canon, y.canon]))
            {
                return Err(format!(
                    "edge {} full-join={} {:?} {:?}",
                    l.id,
                    joined.is_some(),
                    x.orig,
                    y.orig
                ));
            }
        }
    }
    Ok(())
}

fn solve(n: &Net) -> Result<Vec<Row>, String> {
    if n.nodes.vs.iter().any(|v| v.live() && v.t == P) {
        return Err("P survives".into());
    }
    let rows = n
        .nodes
        .vs
        .iter()
        .filter(|v| v.live() && v.t == D)
        .map(choose)
        .collect::<Result<Vec<_>, _>>()?;
    if rows.len() > 4096 {
        return Err("too many D".into());
    }
    for l in &n.ls {
        if l.sp().iter().all(|s| s.t == D) {
            lane(n, l, &rows)?;
        }
    }
    Ok(rows)
}

/// On success write pay_win log. On failure writes nothing (caller
/// should use a clean dir, or mind stale logs).
pub(crate) fn try_win(n: &Net, dir: &Path) -> bool {
    match solve(n) {
        Ok(rows) => {
            super::win(dir, rows);
            true
        }
        Err(e) => {
            eprintln!("pay: {e}");
            false
        }
    }
}
