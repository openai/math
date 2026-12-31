//! Replay for one site, one or more bases.

use super::*;

pub struct Play<'a> {
    g: &'a Grid<'a>,
    index: index::Index<'a>,
    /// Initial mask on raw shots
    initial: Bits,
    /// After AC, or same as initial
    last: Bits,
    /// Must explain loss within initial mask
    ac: Bits,
    /// Must explain failure of initial mask
    bad: Bits,
    pub pairs: pairs::Pairs,
    pub edges: edges::Reject,
    pub count: Count,
}

impl<'a> Play<'a> {
    pub fn new(g: &'a Grid<'a>) -> Self {
        let zero = || Bits::new(g.w.xs.len());
        let mut count = [0; 15];
        count[0] = 1;
        count[1] = g.w.xs.len() as u64;
        Self {
            g,
            index: index::Index::new(g),
            initial: zero(),
            last: zero(),
            ac: zero(),
            bad: zero(),
            pairs: pairs::Pairs::default(),
            edges: edges::Reject::new(),
            count,
        }
    }

    fn mask(&mut self, _full: bool, b: &Base) -> Option<Need> {
        self.g.partial(b, &mut self.initial)
    }

    pub fn base(&mut self, full: bool, ac: u8, qs: &[Query]) -> Response {
        self.count[2] += 1;
        let b = &qs[0].base;
        let mut fail = self.mask(full, b);
        self.last.0.copy_from_slice(&self.initial.0);

        // Only run AC if some request needs it.
        let mut steps = vec![];
        if fail.is_none()
            && qs.iter().any(|q| q.vote.is_none_or(|v| self.index.via(v).meets(&self.initial)))
        {
            assert!(ac != 0 && full);
            self.count[5] += 1;
            fail = arc_consistency::prune(
                ac,
                self.g,
                b.map(Option::unwrap),
                &mut self.last,
                |_, x, why| {
                    steps.push(Step { x, why });
                },
            );
        }

        // Use the failing demand (for all requests) if we must;
        // otherwise individual Votes.
        let has = qs
            .iter()
            .any(|q| q.vote.is_none_or(|v| self.index.via(v).meets(&self.last)))
            .then(|| fail.expect("tube request not negative"));

        let mut res = Response { has, votes: vec![], steps: vec![] };
        self.ac.clear();
        self.bad.clear();
        if let Some(need) = has {
            let targets = self.index.target(b, need);
            seed(&mut self.bad, &mut self.ac, &self.initial, targets);
            self.count[3] += 1;
            self.count[9] += targets.count as u64;
        } else {
            for q in qs {
                let v = q.vote.unwrap();
                res.votes.push(v);
                let targets = self.index.via(v);
                seed(&mut self.bad, &mut self.ac, &self.initial, targets);
                self.count[4] += 1;
                self.count[10] += targets.count as u64;
            }
        }

        for step in steps.into_iter().rev() {
            if !self.ac.get(step.x) {
                continue;
            }
            self.ac.del(step.x);
            self.backward(b, &step);
            res.steps.push(step);
        }
        assert!(!self.ac.any(), "missing AC step");
        self.edges.assign(self.g, b, &mut self.bad);
        res
    }

    fn backward(&mut self, b: &Base, step: &Step) {
        let Self { g, index, initial, ac, bad, pairs, count, .. } = self;
        let xs = &g.w.xs;
        let z = xs[step.x].z as I;

        match &step.why {
            Why::Need(t) => {
                let targets = index.target(b, *t);
                count[6] += 1;
                count[11] += targets.count as u64;
                let probe = pairs.probe(g, b, step.x);
                let gaps = &arc_consistency::gaps()[matches!(t, Need::Cell(_)) as I][z];
                for &(i, w) in &targets.words {
                    bad.0[i] |= w & !initial.0[i];
                    for j in bits(w & initial.0[i]) {
                        let y = i * 64 + j;
                        if probe.needed(&xs[y], gaps[xs[y].z as I]) {
                            ac.add(y);
                        }
                    }
                }
            }
            Why::Exit(side, k) => {
                count[7] += 1;
                let targets = index.exits(*side, *k);
                count[12] += targets.count as u64;
                seed(bad, ac, initial, targets);
            }
        }
    }
}

fn seed(bad: &mut Bits, ac: &mut Bits, initial: &Bits, targets: &index::List) {
    for &(i, w) in &targets.words {
        bad.0[i] |= w & !initial.0[i];
        ac.0[i] |= w & initial.0[i];
    }
}
