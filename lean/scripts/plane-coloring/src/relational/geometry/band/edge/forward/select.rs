//! Optional selective split scheduling by global pressure.
//!
//! For a ray y at side r of its spine (with D there), consider live contexts
//! supporting that ray in some half row. Eliminating that supporting set,
//! e.g. by refining all its contexts, would exclude the ray globally. We may
//! defer splitting contexts not currently members of any small such set:
//! splitting them may well produce bans, but they are less likely to feed back
//! into global progress.

use super::*;

const MAX: usize = 10000;

#[derive(Default, Clone)]
struct Stat {
    // smallest supporting set size (unblocked vs any)
    min: [usize; 2],
    rays: usize,
}

fn accumulate(net: &Net, can: &[bool]) -> Vec<Stat> {
    let mut st = vec![Stat { min: [MAX; 2], rays: 0 }; can.len()];
    for l in &net.ls {
        for r in 0..2 {
            if l.sp()[r].t != D {
                continue;
            }
            let mut sup = vec![vec![]; l.rays.len()];
            for (p, bits) in &l.half[r] {
                let i = p.i;
                if i >= can.len() || !net.nodes.vs[i].live() {
                    continue;
                }
                st[i].rays += bits.count();
                for y in bits.iter() {
                    let s = &mut sup[y];
                    if s.last() != Some(&i) {
                        s.push(i);
                    }
                }
            }
            // Supports normally grouped by i; overcount okay.

            for s in &sup {
                let dirty = s.iter().any(|&i| !can[i]) as usize;
                for &i in s {
                    st[i].min[dirty] = st[i].min[dirty].min(s.len());
                }
            }
        }
    }
    for e in &mut st {
        e.min[1] = e.min[1].min(e.min[0]);
    }
    st
}

// Suffix after dot: k or -k; positive excludes supports blocked by unsplittable
// contexts. Keep all P/T/S.
pub(super) fn select(net: &Net, s: &str) -> Vec<bool> {
    let can = net.nodes.can_d();
    let st = accumulate(net, &can);
    if s == "?" {
        println!("#ctx icon can sym marks pipes rays clean any");
        for v in &net.nodes.vs {
            if !v.live() || v.t != D {
                continue;
            }
            let i = v.ctx;
            println!(
                "{i} {} {} {} {} {} {} {} {}",
                net.nodes.icon_group_d(v),
                can[i] as usize,
                v.sym.len(),
                v.n,
                v.a.ps.len(),
                st[i].rays,
                st[i].min[0],
                st[i].min[1]
            );
        }
        return vec![false; can.len()];
    }
    let k = s.parse::<isize>().unwrap();
    st.iter().map(|e| e.min[(k < 0) as usize] <= k.unsigned_abs()).collect()
}
