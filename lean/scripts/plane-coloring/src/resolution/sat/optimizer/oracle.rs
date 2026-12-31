//! BCP-driven window enlargement. Scope-local batches.

use crate::sat::optimizer::{build::Build, db::*, up::Up};

pub struct Oracle {
    up: Up,
    dead: bool,
    batch: u32,
    attached: Vec<u32>,
    ass: Vec<Lit>,
    mark: Vec<Id>,
    work: Vec<(Id, Lit)>,
    add: Vec<Id>,
    steps: Vec<Step>,
}

impl Oracle {
    pub fn new(d: &Db) -> Self {
        Self {
            up: Up::new(d.nl()),
            dead: false,
            batch: 0,
            attached: vec![],
            ass: vec![],
            mark: vec![NONE; d.nl()],
            work: vec![],
            add: vec![],
            steps: vec![],
        }
    }

    pub fn clear(&mut self) {
        self.up.clear();
        self.dead = false;
        self.batch += 1;
    }

    fn unit(&mut self, b: &mut Build, j: Id, skip: Lit) -> Id {
        // Clause j is unit (or conflict if skip = NONE) given root units.
        self.steps.clear();
        for &l in b.d.lits(j) {
            if l != skip {
                self.steps.push((self.up.reason[l as usize], l ^ 1));
            }
        }
        if self.steps.is_empty() {
            return j;
        }
        self.steps.push((j, NONE));
        let clause = if skip == NONE { &[] } else { std::slice::from_ref(&skip) };
        b.intern(b.d.common(&self.steps), Kind::Learned, clause, &[], &self.steps)
    }

    /// As we attach clauses, keep the root closed under propagation.
    /// Package root facts as unit lemmas so we can refer to them cheaply.
    pub fn attach(&mut self, b: &mut Build, j: Id) {
        if self.dead {
            return;
        }
        if j as usize >= self.attached.len() {
            self.attached.resize(b.d.n(), 0);
        }
        if self.attached[j as usize] == self.batch {
            return;
        }
        self.attached[j as usize] = self.batch;
        let n = self.up.trail.len();
        let conflict = self.up.attach(&b.d, j);
        for k in n..self.up.trail.len() {
            let l = self.up.trail[k];
            let j = self.up.reason[l as usize];
            let u = self.unit(b, j, l ^ 1);
            self.up.reason[l as usize] = u;
        }
        if let Some(j) = conflict {
            self.unit(b, j, NONE);
            self.dead = true;
        }
    }

    fn want(&mut self, stamp: Id, l: Lit) {
        if self.up.val(l) >= 0 || self.mark[l as usize] == stamp {
            return;
        }
        self.mark[l as usize] = stamp;
        let j = self.up.reason[l as usize];
        if j != NONE {
            self.work.push((j, l ^ 1));
        }
    }

    /// Probe assumptions. Collect reasons of relevant propagations.
    pub fn probe(
        &mut self,
        d: &Db,
        stamp: Id,
        c: &[Lit],
        proof: &[Step],
        score: impl Fn(Lit) -> u32,
    ) -> &[Id] {
        if self.dead || c.is_empty() {
            return &[];
        }
        let n = self.up.trail.len();

        self.ass.clear();
        self.ass.extend_from_slice(c);
        self.ass.sort_unstable_by_key(|&l| (!score(l), l));

        for &l in &self.ass {
            let v = self.up.val(l);
            if v > 0 {
                break;
            }
            if v < 0 {
                continue;
            }
            let k = self.up.trail.len();
            self.up.push(l, NONE);
            if let Some(j) = self.up.run(k) {
                self.work.push((j, NONE));
                break;
            }
        }

        for &l in c {
            self.want(stamp, l);
            self.want(stamp, l ^ 1);
        }
        for &(_, p) in proof {
            if p != NONE {
                self.want(stamp, p);
                self.want(stamp, p ^ 1);
            }
        }
        self.add.clear();
        while let Some((j, skip)) = self.work.pop() {
            self.add.push(j);
            for &l in d.lits(j) {
                if l != skip {
                    self.want(stamp, l);
                }
            }
        }
        self.up.undo(n);
        &self.add
    }
}
