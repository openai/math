//! For the cases surviving cuts: constrain possible jumps
//! (left sample, right sample). Force further jumps after anchors.

use super::*;

type Edges = BTreeSet<Edge>;

impl Stage<'_> {
    /// The upper graph on jumps: for two words within a single
    /// domain, every nonedge has an Avoid fact on the pair of
    /// singletons.
    pub(super) fn jump(&mut self, plan: &Jump) {
        let mut edges: Edges = plan.edges.iter().copied().collect();
        self.upper_graph(&edges);

        for &(edge, ref tail) in &plan.wins {
            self.win(&mut edges, edge, tail);
            self.components(&mut edges);
        }
    }

    /// Establish initial graph by all block pairs.
    fn upper_graph(&self, edges: &Edges) {
        let p = self.p;
        let q = p.tight(self.k, self.x);
        let mut reps = Representatives::default();
        for &d in &self.domains.sets {
            let parts = self.blocks.within(p, d);
            for &i in &parts {
                for &j in &parts {
                    let z = reps.find(self, i, j);
                    self.block_pair(edges, q, i, j, z);
                }
            }
        }
    }

    fn block_pair(&self, edges: &Edges, q: K, i: S, j: S, z: Option<Sy>) {
        let p = self.p;
        let mut empty = true;
        let mut nonedges = vec![];
        for a in p.words(i) {
            for b in p.words(j) {
                if edges.contains(&(a, b)) {
                    empty = false;
                } else {
                    nonedges.push((p.one(a), p.one(b)));
                }
            }
        }

        // If this whole block pair has no edges, establish Avoid
        // in bulk. Otherwise export the individual cells needed.
        if let Some(z) = z {
            if empty {
                p.pull_avoid(self.k, z, i, j);
            } else {
                for &(u, v) in &nonedges {
                    p.pull_avoid(self.k, z, u, v);
                }
            }
        } else {
            let f = p.field(p.basic(self.k, false), i, j, j);
            let remain = matrix(p, self.tiles, q, f);
            assert!(remain.iter().all(|e| edges.contains(e)));
            if empty {
                p.close(f);
                p.avoid(f, i, j);
            } else {
                for &(u, v) in &nonedges {
                    p.avoid(f, u, v);
                }
            }
        }
        if empty {
            for (u, v) in nonedges {
                p.sub(u, i);
                p.sub(v, j);
                step!(p, avoidShrink, self.k, u, v, i, j);
            }
        }
    }

    /// Eliminate an orbit of edges.
    fn win(&self, edges: &mut Edges, (x, y): Edge, tail: &Tail) {
        let (p, k) = (self.p, self.k);
        let d = self.domains.get(x);
        let q = p.tight(k, self.x);
        let (u, v) = (p.one(x), p.one(y));

        step!(p, isoLocal, k, d);
        let f = p.field(p.basic(k, false), d, d, d);

        // Rule out cell (u,v) by anchored tail. Import prior
        // Avoid information in all of its row and column.
        let task = Task { st: self, d, q, edges };
        task.import_row(f, x);
        for w in p.words(d) {
            if !edges.contains(&(w, y)) {
                step!(p, fromAvoid, f, p.one(w), v);
            }
        }
        task.deny(f, (x, y), &p.words(d), Some(tail));
        p.avoid(f, u, v);

        assert!(edges.remove(&(x, y)));
        for &z in self.group {
            let (a, b) = z.edge((x, y));
            if edges.remove(&(a, b)) {
                p.pull_avoid(k, z.inv(), p.one(a), p.one(b));
            }
        }
    }
}

/// Anchored denials within one domain d, using tight context q.
struct Task<'a> {
    st: &'a Stage<'a>,
    d: S,
    q: K,
    edges: &'a Edges,
}

impl Task<'_> {
    /// For every y in the domain such that x→y isn't an edge,
    /// import to the frame.
    fn import_row(&self, f: F, x: Raw) {
        let p = self.st.p;
        let u = p.one(x);
        for y in p.words(self.d) {
            if !self.edges.contains(&(x, y)) {
                step!(p, fromAvoid, f, u, p.one(y));
            }
        }
    }

    /// Derive No on indicated cell. Requires:
    ///
    /// * nonedges in its row and column imported;
    /// * prefix is a subset of rows; cells in this column outside
    ///   prefix are already No;
    /// * columns are the domain d.
    fn deny(&self, f: F, (x, y): Edge, prefix: &[Raw], tail: Option<&Tail>) {
        let p = self.st.p;
        let fr = p.frame(f);
        let (u, v) = (p.one(x), p.one(y));

        // Conditional bounds.
        let a = p.set(prefix.iter().copied().filter(|&w| self.edges.contains(&(w, y))));
        let b = p.set(p.words(self.d).into_iter().filter(|&w| self.edges.contains(&(x, w))));
        p.left(f, v, fr.left, a);
        p.right(f, u, fr.right, b);

        // Narrow with blocks.
        let i = self.st.blocks.get(x);
        let j = self.st.blocks.get(y);
        p.sub(u, i);
        p.sub(v, j);
        let a2 = p.meet(a, i);
        let b2 = p.meet(b, j);
        let tie = ((u, a2), (v, b2));

        // Rule out this tie.
        if let Some(tail) = tail {
            self.tail(fr.g, tie, tail);
        } else {
            self.tile(fr.g, tie);
        }
        step!(p, widen, fr.g, u, a, v, b, i, j, a2, b2);
        p.peel(f, ((u, a), (v, b)));
    }

    /// Never from multiphase tile, possibly dropping an anchor.
    fn tile(&self, g: G, t: Tie) {
        let (p, k) = (self.st.p, self.st.k);
        let test = |h| self.st.tiles.deny(p, h, t, self.q);
        if test(g) {
            return;
        }
        let [a, b] = p.guide(g).prev[..] else {
            panic!("missing tile");
        };
        let h = p.anchors(k, vec![b]);
        if test(h) {
            step!(p, dropFirst, k, g, h, a, b, t);
        } else {
            let h = p.anchors(k, vec![a]);
            assert!(test(h));
            step!(p, dropSecond, k, g, h, a, b, t);
        }
    }

    /// Never by forced exit.
    fn tail(&self, g: G, t: Tie, plan: &Tail) {
        let (p, k) = (self.st.p, self.st.k);
        let mut prev = p.guide(g).prev;
        prev.push(t);
        let x = (prev[0].0).0; // first anchor's left hit
        let h = p.anchors(k, prev.clone());
        if prev.len() == 1 {
            step!(p, advanceFirst, k, g, t, h);
        } else {
            step!(p, advanceSecond, k, g, t, h, prev[0]);
        }

        let a = p.set(plan.order.iter().copied());
        let f = p.exit(h, a, self.d);
        let target = p.frame(f).target;
        let y = p.image(ROT, x);
        p.sub(y, target);
        p.sub((t.1).0, a);

        // Peel rows of the exit frame, from last to first.
        // At a row we need only handle edges going to the target.
        // So in that same column, cells at all later rows have
        // already been excluded, and this justifies the prefix bounds.
        for &u in &plan.order {
            self.import_row(f, u);
        }
        for (i, &u) in plan.order.iter().enumerate().rev() {
            for v in p.words(target) {
                if self.edges.contains(&(u, v)) {
                    self.deny(f, (u, v), &plan.order[..=i], plan.again.get(&(u, v)));
                }
            }
        }
        p.close(f);
        step!(p, tail, g, t, f, x, y);
    }
}

type Adj = HashMap<Raw, Vec<Raw>>;

fn dfs(adj: &Adj, seen: &mut HashSet<Raw>, out: &mut Vec<Raw>, u: Raw) {
    if !seen.insert(u) {
        return;
    }
    if let Some(list) = adj.get(&u) {
        for &v in list {
            dfs(adj, seen, out, v);
        }
    }
    out.push(u);
}

/// Strong components, sinks first, Kosaraju algorithm.
fn scc(words: Vec<Raw>, next: &Adj, prev: &Adj) -> Vec<Vec<Raw>> {
    let mut order = vec![];
    let mut seen = HashSet::new();
    for w in words {
        dfs(prev, &mut seen, &mut order, w);
    }
    seen.clear();
    let mut parts = vec![];
    for w in order.into_iter().rev() {
        if !seen.contains(&w) {
            let mut part = vec![];
            dfs(next, &mut seen, &mut part, w);
            parts.push(part);
        }
    }
    parts
}

impl Stage<'_> {
    /// Split domains into strong components and trim.
    fn components(&mut self, edges: &mut Edges) {
        let mut next = Adj::new();
        let mut prev = Adj::new();
        for &(u, v) in edges.iter() {
            next.entry(u).or_default().push(v);
            prev.entry(v).or_default().push(u);
        }
        for d in self.domains.sets.clone() {
            self.separate(d, &scc(self.p.words(d), &next, &prev));
        }
        self.trim();
        let who = &self.domains.who;
        edges.retain(|(u, v)| who.contains_key(u) && who.get(u) == who.get(v));
    }

    fn separate(&mut self, d: S, parts: &[Vec<Raw>]) {
        if parts.len() <= 1 {
            return;
        }
        let (l, r) = parts.split_at(parts.len() / 2);
        // Isolate sink side: no outgoing edges to other side,
        // so all these pairs are known avoided.
        let (p, k) = (self.p, self.k);
        let a = p.set(l.iter().flatten().copied());
        let f = p.exit(p.basic(k, false), a, d);
        let b = p.frame(f).target;
        for u in p.words(a) {
            for v in p.words(b) {
                step!(p, fromAvoid, f, p.one(u), p.one(v));
            }
        }
        p.close(f);
        step!(p, isolate, k, false, f);
        step!(p, isoDiff, k, false, d, a, b);

        self.domains.divide(p, d, a, b);
        self.within(if p.len(a) <= p.len(b) { a } else { b });
        self.separate(a, l);
        self.separate(b, r);
    }
}
