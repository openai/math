//! Sparse bans and whitelist claims.
//!
//! Each logged row enforces: for this prefix of the predicate arguments,
//! only these suffixes can occur. Token = row number. By default the
//! prefix uses all arguments, and no suffixes allowed (negative claim).
//! Rows indexed by prefix and optional tag (e.g. round); keep earliest
//! row per index. Compaction prunes and renumbers.

use super::*;

pub(super) struct File {
    name: &'static str,
    pred: &'static str,
    priority: u32,
    /// Function of predicate key (usually some initial arguments).
    prefix: Tm,
    tag_w: I,
    /// Lookup key = prefix ++ tag.
    log: Log,
    ends: Vec<I>,
    /// Suffix function, allowed suffixes.
    lists: Option<(Tm, Column)>,
}

#[derive(Clone, Copy)]
pub(super) struct Rule {
    name: &'static str,
    prefix: Tm,
    keys: Table,
    lists: Option<(Tm, Table)>,
}

impl Rule {
    /// Negative citation (exact-key bans)
    pub fn ban(self, s: &mut Session, a: Atom) {
        s.cite_dynamic(a, self.name, self.keys.rank(Tm::var(a.key().w(), 0)));
    }

    /// Activate whitelist and join it
    pub fn use_list(self, s: &mut Session, a: Atom, tag: Tm) {
        let row = self.keys.rank(self.prefix.at(a.key()).app(tag));
        let i = s.cite(a, self.name, row);
        s.activate(i);

        let (suffix, table) = self.lists.expect("not a whitelist claim");
        let record = suffix.at(a.key()).app(row);
        s.hint(crate::joins::Hint::If(table.has(record)));
        s.scan(table.rank(record));
    }

    /// Empty tag
    pub fn use_static(self, s: &mut Session, a: Atom) {
        self.use_list(s, a, Tm::zero(0));
    }
}

impl File {
    fn new(
        name: &'static str,
        pred: &'static str,
        prefix: Tm,
        tag_w: I,
        suffix: Option<Tm>,
        payload_w: I,
    ) -> Self {
        File {
            name,
            pred,
            priority: 0,
            prefix,
            tag_w,
            log: Log::new(prefix.w() + tag_w, RANK_W, payload_w),
            ends: vec![0],
            lists: suffix.map(|u| (u, Column::new(u.w()))),
        }
    }

    pub fn bans(pack: &Pack, name: &'static str, pred: &'static str, payload_w: I) -> Self {
        Self::new(name, pred, pack.schema().key(pred), 0, None, payload_w)
    }

    pub fn ban(&mut self, key: Bv, rank: Stamp, payload: &Bv) {
        assert!(self.lists.is_none());
        self.log.push(&key, rank, payload);
    }

    pub fn lists(
        pack: &Pack,
        name: &'static str,
        pred: &'static str,
        tag_w: I,
        body: impl FnOnce(Tm) -> (Tm, Tm),
        payload_w: I,
    ) -> Self {
        let (prefix, suffix) = body(pack.schema().key(pred));
        Self::new(name, pred, prefix, tag_w, Some(suffix), payload_w)
    }

    /// Tag width Rank, splitting key at k from LSB
    pub fn split(pack: &Pack, name: &'static str, pred: &'static str, k: I, payload_w: I) -> Self {
        Self::lists(
            pack,
            name,
            pred,
            RANK_W,
            |x| (x.extract(0, k), x.extract(k, x.w() - k)),
            payload_w,
        )
    }

    pub fn list(
        &mut self,
        prefix: Bv,
        tag: &Bv,
        rank: Stamp,
        payload: &Bv,
        allow: impl IntoIterator<Item = Bv>,
    ) {
        assert_eq!(tag.w(), self.tag_w);
        self.log.push(&prefix.app(tag), rank, payload);
        let c = &mut self.lists.as_mut().unwrap().1;
        for v in allow {
            c.push(&v);
        }
        self.ends.push(c.len());
    }

    pub fn global(
        pack: &Pack,
        name: &'static str,
        pred: &'static str,
        priority: u32,
        allow: impl IntoIterator<Item = Bv>,
    ) -> Self {
        let mut f = Self::lists(pack, name, pred, 0, |x| (Tm::zero(0), x), 0);
        f.priority = priority;
        f.list(none(), &none(), 0, &none(), allow);
        f
    }

    pub fn finish(self, pack: &mut Pack, proof: impl Fn(&mut Session, Tm) + 'static) -> Rule {
        let mut ids: Vec<I> = vec![];
        for i in self.log.keys.argsort() {
            if let Some(j) = ids.last_mut() {
                if self.log.keys.cmp_at(i, *j).is_eq() {
                    if self.log.ranks.cmp_at(i, *j).is_lt() {
                        *j = i;
                    }
                    continue;
                }
            }
            ids.push(i);
        }
        if let Some(d) = pack.prev() {
            let w = crate::relational_algebra::bits(ids.len());
            ids = ids
                .into_iter()
                .enumerate()
                .filter(|&(j, _)| d.contains(self.name, &Bv::new(w, j)))
                .map(|(_, i)| i)
                .collect();
        }

        let n = ids.len();
        let ix_w = crate::relational_algebra::bits(n);
        let ix = Tm::var(ix_w, 1);
        let keys = Table::lit(self.log.keys.select(&ids));
        let rank = Table::lit(self.log.ranks.select(&ids)).row(ix);
        let payload = Table::lit(self.log.payload.select(&ids)).row(ix);
        let lists = self.lists.map(|(u, c)| {
            let mut col = Column::new(ix_w + u.w());
            for (i, r) in ids.into_iter().enumerate() {
                let idx = Bv::new(ix_w, i);
                for j in self.ends[r]..self.ends[r + 1] {
                    col.push(&c.get(j).app(&idx));
                }
            }
            (u, Table::lit(col.select(&col.argsort())))
        });

        pack.add(
            self.name,
            Claim {
                pred: self.pred.into(),
                priority: self.priority,
                ix_w,
                rank,
                valid: ix.below(n),
                guard: self.prefix.eqb(keys.row(ix).extract(self.tag_w, self.prefix.w())),
                effect: lists.map_or(Tm::bool(false), |(u, table)| table.has(u.app(ix))),
            },
            move |s| {
                s.scan(ix);
                if n > 0 {
                    proof(s, payload);
                }
            },
        );
        Rule { name: self.name, prefix: self.prefix, keys, lists }
    }
}
