//! Emit the recursive parts of grounding certificates.

use crate::finite_model::{
    binary::{Out, column},
    bridge::{Signed, idx},
    justify::{Path, leaf_count},
    num::Num,
    schema::{D, Eval, Schema},
};
use std::collections::HashMap;

/// OFFSET
pub fn offset(w: &mut impl Out, xs: &[u32]) {
    let max = xs.iter().max().copied().unwrap_or(0);
    let width = u32::BITS - max.leading_zeros();
    w.u32(width);
    column(w, width as usize, xs, |&v| v);
}

/// One child row of a COVER.
pub struct Child {
    pub parent: usize,
    pub pos: Num,
}

/// COVER. Children in parent+position order. Output rows per order, a
/// permutation (new→old).
pub fn cover(w: &mut impl Out, width: usize, n: usize, children: &[Child], order: &[usize]) {
    w.us(children.len());
    let mut index = vec![0; children.len()];
    for (j, &i) in order.iter().enumerate() {
        index[i] = idx(j);
    }
    let mut first = vec![0; n];
    let mut last = vec![0; n];
    for (i, c) in children.iter().enumerate() {
        if i == 0 || c.parent != children[i - 1].parent {
            first[c.parent] = index[i];
        }
        last[c.parent] = i;
    }

    column(w, 32, &first, |&v| v);
    column(w, 32, order, |&i| idx(children[i].parent));
    column(w, width, order, |&i| children[i].pos.clone());
    column(w, width, order, |&i| children[last[children[i].parent]].pos.clone());
    column(w, 32, order, |&i| index[last[children[i].parent].min(i + 1)]);
}

/// BACK. Rows all for one leaf.
pub fn back(w: &mut impl Out, mut d: &D, rows: &[&Path]) {
    let mut leaf = rows[0].leaf;
    let mut index = 0;
    loop {
        match d {
            D::Lit(_) => {
                assert_eq!(leaf, 0);
                return;
            }
            D::Or(a, b) => {
                let count = leaf_count(a);
                if leaf < count {
                    w.u32(0);
                    d = a;
                } else {
                    w.u32(1);
                    leaf -= count;
                    d = b;
                }
            }
            D::Guard(_, a) => d = a,
            D::Loop(width, _, a) => {
                column(w, *width, rows, |p| p.indices[index].clone());
                index += 1;
                d = a;
            }
        }
    }
}

/// Row environment at the root of FWD.
pub struct Root {
    pub lot: u32, // actual value
    pub arg: Num,
    pub offsets: HashMap<Signed, u32>,
}

struct Row<'a> {
    root: &'a Root,
    index: Num,
}

impl Row<'_> {
    fn set(&self, ev: &mut Eval) {
        ev.set(self.root.lot, &self.root.arg);
        ev.set_idx(self.index.clone());
    }
}

/// FWD
pub fn forward(w: &mut impl Out, s: &Schema, ev: &mut Eval, d: &D, roots: &[Root]) {
    let rows: Vec<_> = roots.iter().map(|root| Row { root, index: Num::ZERO }).collect();
    fwd(w, s, ev, d, &rows, &vec![true; rows.len()]);
}

fn fwd(w: &mut impl Out, s: &Schema, ev: &mut Eval, d: &D, rows: &[Row], active: &[bool]) {
    if !active.contains(&true) {
        w.u32(0);
        return;
    }
    w.u32(1);

    match d {
        D::Lit(l) => {
            let offsets: Vec<_> = rows
                .iter()
                .zip(active)
                .map(|(r, &on)| {
                    if !on {
                        return 0;
                    }
                    r.set(ev);
                    r.root.offsets[&ev.lit(s, l)]
                })
                .collect();
            offset(w, &offsets);
        }
        D::Or(a, b) => {
            fwd(w, s, ev, a, rows, active);
            fwd(w, s, ev, b, rows, active);
        }
        D::Guard(g, a) => {
            let keep: Vec<_> = rows
                .iter()
                .zip(active)
                .map(|(r, &on)| {
                    if !on {
                        return false;
                    }
                    r.set(ev);
                    ev.get(s, *g).bool()
                })
                .collect();
            fwd(w, s, ev, a, rows, &keep);
        }
        D::Loop(width, bounds, a) => {
            let mut children = Vec::new();
            for (parent, r) in rows.iter().enumerate() {
                if active[parent] {
                    r.set(ev);
                    ev.unroll(s, *width, *bounds, |_, x| {
                        children.push(Child { parent, pos: x.clone() });
                    });
                }
            }
            cover(w, *width, rows.len(), &children, &(0..children.len()).collect::<Vec<_>>());

            let next: Vec<_> = children
                .into_iter()
                .map(|c| Row { root: rows[c.parent].root, index: c.pos })
                .collect();
            fwd(w, s, ev, a, &next, &vec![true; next.len()]);
        }
    }
}
