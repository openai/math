//! Guide and frame API: small step-building helpers.

use super::*;

impl Proof {
    pub fn new_guide(&self, guide: Guide) -> G {
        let (i, new) = self.guides.borrow_mut().add(guide.clone());
        let g = G(i);
        if new {
            let k = guide.k;
            match guide.prev[..] {
                [] => step!(self, singleGet, g, k, guide.ord, guide.reg),
                [a] => step!(self, doubleGet, g, k, a),
                [a, b] => step!(self, tripleGet, g, k, a, b),
                _ => unreachable!(),
            }
        }
        g
    }

    pub fn basic(&self, k: K, ord: bool) -> G {
        self.new_guide(Guide { k, ord, reg: false, prev: vec![] })
    }

    pub fn anchors(&self, k: K, prev: Vec<Tie>) -> G {
        self.new_guide(Guide { k, ord: false, reg: false, prev })
    }

    pub fn field(&self, g: G, left: S, right: S, target: S) -> F {
        F(self.frames.borrow_mut().add(Frame { g, left, right, target }).0)
    }

    pub fn frame(&self, f: F) -> Frame {
        self.frames.borrow().data[f.0 as usize]
    }

    /// Frame for an exit; target is cols \ rows. Proves the split.
    pub fn exit(&self, g: G, rows: S, cols: S) -> F {
        let t = self.minus(cols, rows);
        self.split(cols, rows, t);
        self.field(g, rows, cols, t)
    }

    /// Balanced union of nonempty list of disjoint sets,
    /// calling `combine` for each Split in postorder.
    pub fn aggregate(&self, sets: &[S], combine: &impl Fn(S, S, S)) -> S {
        assert!(!sets.is_empty());
        if sets.len() == 1 {
            return sets[0];
        }
        let (a, b) = sets.split_at(sets.len() / 2);
        let x = self.aggregate(a, combine);
        let y = self.aggregate(b, combine);
        let u = self.join(x, y);
        combine(u, x, y);
        u
    }

    /// Close the frame: derive No(rows,target), combining No
    /// facts for each subrectangle of this subdivision.
    pub fn combine_grid(&self, f: F, rows: &[S], cols: &[S]) {
        let fr = self.frame(f);
        for &u in rows {
            let t = self.aggregate(cols, &|v, x, y| step!(self, noCols, f, u, v, x, y));
            assert_eq!(t, fr.target);
        }
        let a = self.aggregate(rows, &|u, x, y| step!(self, noRows, f, u, fr.target, x, y));
        assert_eq!(a, fr.left);
    }

    /// Combine No facts given for each singleton in v.
    pub fn no_cols(&self, f: F, u: S, v: S) {
        assert!(!v.empty());
        if let Node::Fork(x, y) = self.node(v) {
            self.no_cols(f, u, x);
            self.no_cols(f, u, y);
            step!(self, noCols, f, u, v, x, y);
        }
    }

    /// Combine No facts given for each singleton in u.
    pub fn no_rows(&self, f: F, u: S, v: S) {
        assert!(!u.empty());
        if let Node::Fork(x, y) = self.node(u) {
            self.no_rows(f, x, v);
            self.no_rows(f, y, v);
            step!(self, noRows, f, u, v, x, y);
        }
    }

    /// Close the frame when all singleton cells in rows × target are No.
    pub fn close(&self, f: F) {
        let fr = self.frame(f);
        for w in self.words(fr.left) {
            self.no_cols(f, self.one(w), fr.target);
        }
        self.no_rows(f, fr.left, fr.target);
    }

    /// Establish Left bound for column v. Requires bound from (or
    /// from=rows), and No(f,singleton,v) for each removed row.
    pub fn left(&self, f: F, v: S, from: S, to: S) {
        if from == self.frame(f).left {
            step!(self, leftInit, f, v);
        }
        if from != to {
            let d = self.minus(from, to);
            self.split(from, to, d);
            self.no_rows(f, d, v);
            step!(self, leftTrim, f, v, from, to, d);
        }
    }

    /// Analogous Right bound for row u.
    pub fn right(&self, f: F, u: S, from: S, to: S) {
        if from == self.frame(f).right {
            step!(self, rightInit, f, u);
        }
        if from != to {
            let d = self.minus(from, to);
            self.split(from, to, d);
            self.no_cols(f, u, d);
            step!(self, rightTrim, f, u, from, to, d);
        }
    }

    /// Use the indicated Never, given corresponding Left and Right bounds.
    pub fn peel(&self, f: F, ((u, a), (v, b)): Tie) {
        step!(self, peel, f, u, v, a, b);
    }

    /// Export No to Avoid. Requires unanchored default guide,
    /// rows and columns locally isolated, target=columns.
    pub fn avoid(&self, f: F, u: S, v: S) {
        let fr = self.frame(f);
        self.sub(u, fr.left);
        self.sub(v, fr.right);
        step!(self, toAvoid, self.guide(fr.g).k, f, u, v);
    }

    /// Pull back Avoid through a symmetry of k. Caller has proved Maps.
    pub fn pull_avoid(&self, k: K, z: Sy, u: S, v: S) {
        let (a, b) = (self.image(z, u), self.image(z, v));
        let (x, y) = if z.rev() { (b, a) } else { (a, b) };
        step!(self, avoidMove, k, u, v, z, x, y);
    }
}
