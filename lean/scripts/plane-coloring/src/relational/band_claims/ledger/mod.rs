use super::*;
use crate::relational_algebra::{Table, bits};

mod envelope;

/// Aggregates explicit negative logs, with an optional projection (e.g.
/// to ancestor contexts).
///
/// All fields terms are meant to be independent of compacting: the same
/// data/ranks/projection behavior in full and compact modes.
#[derive(Clone, Debug)]
pub struct Ledger {
    pub pred: String,
    /// Width of compressed log keys, and decoder term to predicate key.
    pub decode: (usize, Tm),
    /// Address of a predicate key.
    pub addr: Tm,
    /// Interval in address space affected by banning a predicate key.
    /// Inclusive, lo ≤ hi.
    pub lo: Tm,
    pub hi: Tm,
    /// Projection: if addr(k) in banned interval of q, this rule
    /// at k should produce an atom for q. Play term in k(var0), q(var1).
    /// Rule should produce exactly one atom, no scalar facts, no witnesses.
    /// None means direct citation at k.
    pub project: Option<(String, Tm)>,
    /// Reason claim priority. The aggregate has priority + 1.
    pub priority: u32,
    /// If Some: install hook in given group.
    pub group: Option<String>,
}

impl Ledger {
    pub fn exact(pred: &str, w: usize) -> Self {
        let k = Tm::var(w, 0);
        Ledger {
            pred: pred.into(),
            decode: (w, k),
            addr: k,
            lo: k,
            hi: k,
            project: None,
            priority: 1,
            group: Some("".into()),
        }
    }
}

/// For each reason, loads rows (all, or filtered to sorted demand).
type Load<'a> = Box<dyn FnOnce(Option<&[usize]>) -> Log + 'a>;
struct Pending<'a> {
    name: String,
    len: usize,
    load: Load<'a>,
    build: Box<dyn Fn(&mut Session, Tm) + 'a>,
}
struct PendingLedger<'a> {
    spec: Option<Ledger>,
    reasons: Vec<Pending<'a>>,
}
impl Default for PendingLedger<'_> {
    fn default() -> Self {
        Self { spec: None, reasons: vec![] }
    }
}

struct Sealed {
    keys: Table,
    ranks: Table,
    /// Choose a reason row index from predicate key.
    choose: Tm,
    /// Projection rule and play in predicate key and row index.
    play: Option<(String, Tm)>,
}

#[derive(Default)]
pub(crate) struct State<'a> {
    pending: BTreeMap<String, PendingLedger<'a>>,
    done: BTreeMap<String, Option<Sealed>>,
}

impl Log {
    pub fn select(&self, ids: &[usize]) -> Log {
        Log {
            keys: self.keys.select(ids),
            ranks: self.ranks.select(ids),
            payload: self.payload.select(ids),
        }
    }
}

impl<'a> Pack<'a> {
    /// After seal: raw ledger key and rank tables, or None if empty ledger.
    pub fn ledger_tables(&self, name: &str) -> Option<(Table, Table)> {
        self.ledgers.done[name].as_ref().map(|s| (s.keys, s.ranks))
    }
    /// Is this ledger declared yet?
    pub fn has_ledger(&self, name: &str) -> bool {
        self.ledgers.done.contains_key(name)
            || self.ledgers.pending.get(name).is_some_and(|x| x.spec.is_some())
    }

    /// Declare a ledger; name is also the aggregate claim name.
    /// Finish all ledgers with [Pack::seal].
    pub fn ledger(&mut self, name: &str, ledger: Ledger) {
        let w = self.schema().w(&ledger.pred);
        check(&[Tm::var(ledger.decode.0, 0)], &[(ledger.decode.1, w)]);
        let k = Tm::var(w, 0);
        let b = ledger.addr.w();
        check(&[k], &[(ledger.addr, b), (ledger.lo, b), (ledger.hi, b)]);
        if let Some((rule, t)) = &ledger.project {
            let r = self.schema().rule(rule);
            assert_eq!(r.pred, ledger.pred);
            assert_eq!(r.wit_w, 0);
            check(&[k, Tm::var(w, 1)], &[(*t, r.play_w)]);
            assert_eq!(r.facts.len(), 1);
            assert!(matches!(&r.facts[0].what, What::Atom{pred,..} if *pred == r.pred));
        }

        if let Some(g) = &ledger.group {
            let name = name.to_string();
            self.on_group(&ledger.pred, g, move |s, a| s.cite_ledger(a, &name));
        }
        let p = self.ledgers.pending.entry(name.into()).or_default();
        assert!(p.spec.replace(ledger).is_none());
    }

    /// Like reason, but allows lazily loading the rows (at seal time).
    /// If compact: supplies sorted demanded row indices; return only these rows.
    pub fn lazy_reason(
        &mut self,
        ledger: &str,
        reason: &str,
        len: usize,
        load: impl FnOnce(Option<&[usize]>) -> Log + 'a,
        build: impl Fn(&mut Session, Tm) + 'a,
    ) {
        self.ledgers.pending.entry(ledger.into()).or_default().reasons.push(Pending {
            name: reason.into(),
            len,
            load: Box::new(load),
            build: Box::new(build),
        });
    }
    /// Finalize pending ledgers and memos. Call before building.
    pub fn seal(&mut self) {
        let mut ls: Vec<_> = std::mem::take(&mut self.ledgers.pending)
            .into_iter()
            .map(|(name, p)| {
                let total: usize = p.reasons.iter().map(|r| self.real_len(r)).sum();
                (total, name, p)
            })
            .collect();
        // biggest scratch first
        ls.sort_by_key(|x| std::cmp::Reverse(x.0));
        for (n, name, p) in ls {
            eprintln!("ledger {name}: {n} bans");
            let spec = p.spec.unwrap_or_else(|| panic!("undeclared ledger {name}"));
            let result = self.finish_one(n, &name, spec, p.reasons);
            assert!(self.ledgers.done.insert(name, result).is_none());
        }
        self.finish_memos();
        self.finish_postseal();
    }

    fn real_len(&self, p: &Pending) -> usize {
        self.prev().map_or(p.len, |d| d.len(&p.name))
    }

    fn finish_one(
        &mut self,
        n: usize,
        name: &str,
        spec: Ledger,
        reasons: Vec<Pending<'a>>,
    ) -> Option<Sealed> {
        let mut segments = vec![];
        let mut bs = vec![];
        let mut keys = Column::with_capacity(spec.decode.0, n);
        let mut ranks = Column::with_capacity(self.rank_w(), n);
        let priority = spec.priority.checked_add(1).unwrap();

        for p in reasons {
            let len = self.real_len(&p);

            if len == 0 {
                self.add_empty(&p.name, &spec.pred, spec.priority);
                continue;
            }
            let ids: Option<Vec<_>> = self
                .prev()
                .map(|d| d.sorted(&p.name, bits(p.len)).iter().map(|i| i.to_usize()).collect());
            let log = (p.load)(ids.as_deref());
            assert_eq!(log.keys.len(), len);
            assert_eq!(log.ranks.len(), len);
            assert_eq!(log.payload.len(), len);

            segments.push(Segment { name: p.name, off: keys.len(), len });
            keys.append(&log.keys);
            ranks.append(&log.ranks);
            let payload = log.payload;
            bs.push((p.build, Table::lit(payload)));
        }

        if n == 0 {
            self.add_empty(name, &spec.pred, priority);
            return None;
        }

        let choose = envelope::choose(&spec, &keys, &ranks);
        let keys = Table::lit(keys);
        let ranks = Table::lit(ranks);
        let k = self.schema().key(&spec.pred);
        let decode = |row| spec.decode.1.at(keys.row(row));
        let claim = |len: usize, row: Tm, priority| Claim {
            pred: spec.pred.clone(),
            priority,
            ix_w: bits(len),
            rank: ranks.row(row),
            valid: Tm::var(bits(len), 1).below(len),
            guard: k.eqb(decode(row)),
            effect: Tm::bool(false),
        };

        for (seg, (build, t)) in segments.iter().zip(bs) {
            let ix = Tm::var(bits(seg.len), 1);
            self.add(&seg.name, claim(seg.len, seg.global(n, ix), spec.priority), move |s| {
                build(s, t.row(ix))
            });
        }

        let ix = Tm::var(bits(n), 1);
        self.aggregate(name, n, claim(n, ix, priority), segments);
        let q_row = decode(ix);
        let play = spec.project.map(|(r, t)| (r, sub(&[k, q_row])(t)));
        Some(Sealed { keys, ranks, choose, play })
    }

    fn add_empty(&mut self, name: &str, pred: &str, priority: u32) {
        self.add(
            name,
            Claim { valid: Tm::bool(false), priority, ..Claim::goal(pred, self.rank_w()) },
            |_| {},
        );
    }
    /// Symbolic proof helper: combine claims on consecutive nonempty
    /// segments of an n-row domain. The aggregate's rank, guard and effect
    /// specialized at Segment::global should coincide with the respective
    /// segment claim's. All valid = index.below(length), widths bits(length);
    /// aggregate priority higher. n > 0.
    pub fn aggregate(&mut self, name: &str, n: usize, claim: Claim, segments: Vec<Segment>) {
        let for_build = segments.clone();
        self.add(name, claim, move |s| {
            for seg in &for_build {
                s.cite(s.root(), &seg.name, seg.local(n, s.ix()));
            }
        });

        let segs = segments.clone();
        self.certify_with(name, move |b| certify_aggregate(b, &segs));

        self.custom(name, move |_, _, xs| {
            let mut outs: Vec<_> = segments.iter().map(|s| Column::new(bits(s.len))).collect();
            for x in xs.iter() {
                let i = x.to_usize();
                let j = segments.partition_point(|s| s.off <= i) - 1;
                outs[j].push(&Bv::new(bits(segments[j].len), i - segments[j].off));
            }
            segments
                .iter()
                .zip(outs)
                .filter(|x| x.1.len() != 0)
                .map(|(s, c)| (s.name.clone(), c))
                .collect()
        });
    }
}

#[derive(Clone)]
pub struct Segment {
    pub name: String,
    pub off: usize,
    pub len: usize,
}
impl Segment {
    pub fn global(&self, n: usize, i: Tm) -> Tm {
        if n == self.len {
            return i;
        }
        i.resize(bits(n)).add(Tm::nat(bits(n), self.off))
    }
    pub fn local(&self, n: usize, i: Tm) -> Tm {
        if n == self.len {
            return i;
        }
        i.sub(Tm::nat(bits(n), self.off)).resize(bits(self.len))
    }
}

impl Session<'_> {
    /// Like cite_ledger, but look up the candidate banned row via a
    /// different address. `via` in variable 0 (current atom key).
    pub fn cite_ledger_via(&mut self, a: Atom, name: &str, via: Tm) {
        let Some(l) = &self.pack().ledgers.done[name] else {
            return;
        };
        self.flexible(a, name, l.choose.at(via), l.play.clone());
    }

    /// Try citing an explicit ban in a ledger.
    pub fn cite_ledger(&mut self, a: Atom, name: &str) {
        let Some(l) = &self.pack().ledgers.done[name] else {
            return;
        };
        self.flexible(a, name, l.choose, l.play.clone());
    }
}
// Purely symbolic proof for the aggregate: split the index range to
// find the relevant reason; contradiction citing that claim.
fn certify_aggregate(b: &Builder, segs: &[Segment]) -> crate::relational_algebra::Thm {
    let mut p = crate::relational_algebra::Proof::new(&b.query().hyps());
    // Rank weak comparison when citing equal ranks.
    p.ult_self(b.rank());
    let x = b.ix();
    if segs.len() > 1 {
        // derive lower bound 0
        p.disprove(x.ult(Tm::zero(x.w())), |p| {
            p.bound(x, 0);
            Ok::<_, ()>(())
        })
        .unwrap();

        fn go(p: &mut crate::relational_algebra::Proof, x: Tm, segs: &[Segment]) -> Result<(), ()> {
            if segs.len() == 1 {
                p.local_index(x, segs[0].off, segs[0].len);
                assert!(p.contradiction());
                Ok(())
            } else {
                let (l, r) = segs.split_at(segs.len() / 2);
                p.cases(x.ult(Tm::nat(x.w(), r[0].off)), |p, b| go(p, x, if b { l } else { r }))
            }
        }
        go(&mut p, x, segs).unwrap();
    }
    p.prove(Tm::bool(false))
}
