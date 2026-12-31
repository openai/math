//! Atomic snapshots of solver state during replay.
//!
//! This is local (one job at a time) and temporary. Sequence is decreasing.
//! Symbol removals implicitly restrict pairs; no automatic effects on beats
//! (we can separately use emptiness).

use super::*;

#[derive(Clone)]
enum Pairs {
    All,
    Node(Rc<Dyads>),
    Pin(Rc<(Relation, Vec<usize>)>),
}

/// Restricted Beats, by (tune id, zone). Absent means initial track.
pub(super) struct Beats {
    pub items: Vec<(u32, Z)>,
    set: std::collections::HashSet<(u32, Z)>,
}

impl Beats {
    fn new(items: Vec<(u32, Z)>) -> Rc<Self> {
        Rc::new(Self { set: items.iter().copied().collect(), items })
    }
}

#[derive(Clone)]
pub(super) struct Snapshot {
    pub live: Rc<Vec<bool>>,
    pairs: Pairs,
    pub beats: Vec<Option<Rc<Beats>>>,
}

impl Snapshot {
    pub fn pin(&self) -> (&Relation, &[usize]) {
        let Pairs::Pin(p) = &self.pairs else { panic!() };
        (&p.0, &p.1)
    }
    /// Includes implicit losses via symbols. Invalid gaps already excluded.
    /// Pair(x,d,y): anchor x, gap d, **row y column x**.
    pub fn pair(&self, l: &Local, p: Pair) -> bool {
        let Pair(x, d, y) = p;
        if !self.live[x] || !self.live[y] || !l.valid(p) {
            return false;
        }
        match &self.pairs {
            Pairs::All => true,
            Pairs::Node(t) => t.get(y, neg(d), x),
            Pairs::Pin(data) => {
                let (rel, idx) = &**data;
                rel.get(idx[y], idx[x], 2 - order(l.z[x], d, l.z[y]).unwrap())
            }
        }
    }

    pub fn beat(&self, l: &Local, Beat { i, id, z }: Beat) -> bool {
        match &self.beats[i] {
            None => l.ends[i].e.track.unwrap().binary_search(&id).is_ok(),
            Some(b) => b.set.contains(&(id, z)),
        }
    }

    /// Serial candidate.
    pub fn carries(&self, l: &Local, col: Col, y: X, d: Gap) -> bool {
        match col {
            None => l.geo.pin(l.z[y]) == d && self.live[y],
            Some(x) => self.pair(l, Pair(x, d, y)),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Action {
    Mark,
    Serial,
    Diag,
    Parallel(Ep, bool), // in pin trim?
    PairInput,
    Joint,
    Meet,
}

pub(super) struct Stage {
    pub rank: Stamp,
    pub action: Action,
    pub pre: Snapshot,
}

/// Replay specializing to Has/Sym targets.
pub(super) enum Focus {
    Entire,
    Symbols(Vec<X>),
}

impl Focus {
    pub fn new(l: &Local, targets: &[(Pred, Bv)]) -> Option<Self> {
        if !targets.iter().all(|(p, _)| matches!(p, Pred::Sym | Pred::Has)) {
            return None;
        }
        if targets.iter().any(|(p, _)| *p == Pred::Has) {
            return Some(Focus::Entire);
        }

        let index: HashMap<_, _> = l.symbol.iter().cloned().zip(0..).collect();
        let xs = targets
            .iter()
            .filter_map(|(_, key)| index.get(&key.extract(l.key.w(), l.symbol_w)).copied())
            .collect();
        Some(Focus::Symbols(xs))
    }
}

/// Room for substeps 0..6 in each transition.
pub(super) struct History {
    pub stages: Vec<Stage>,
    pub current: Snapshot,
    pub focus: Option<Focus>,
    pub unmet: HashMap<u32, u128>,
    rank: Stamp,
    max: Stamp,
}

impl History {
    pub fn new(l: &Local) -> Self {
        History {
            stages: vec![],
            focus: None,
            current: Snapshot {
                live: Rc::new(vec![true; l.count()]),
                pairs: Pairs::All,
                beats: vec![None; l.ends.len()],
            },
            unmet: HashMap::new(),
            rank: l.base + 2,
            max: l.top - 7,
        }
    }

    /// First snapshot where pair dead (require dead by end).
    /// Also whether its second endpoint is dead by then.
    pub fn death(&self, l: &Local, p: Pair) -> (usize, bool) {
        let i = self.stages.partition_point(|st| st.pre.pair(l, p));
        let s = self.stages.get(i).map_or(&self.current, |st| &st.pre);
        (i, !s.live[p.2])
    }

    fn advance(&mut self, action: Action) {
        self.stages.push(Stage { rank: self.rank, action, pre: self.current.clone() });
        self.rank += 7;
        assert!(self.rank <= self.max, "too many stages in angular solver");
    }

    fn pin_stage(&mut self, a: Action, echo: pinned::EchoRef) {
        self.advance(a);
        if let Action::Parallel(i, _) = a {
            self.current.beats[i] =
                Some(Beats::new(echo.unwrap().iter().map(|&(id, z)| (id, z.index())).collect()));
        }
    }

    pub fn node(&mut self, input: Node) {
        let mut tr = node_solver::Trace::default();
        let (fin, survivors) =
            node_solver::run(super::super::super::catalog(), input, Some(&mut tr));

        self.advance(Action::PairInput);
        self.current.pairs = Pairs::Node(Rc::new(input.pair.clone()));

        self.advance(Action::Parallel(0, false));
        self.current.pairs = Pairs::Node(Rc::new(tr.raw.unwrap()));
        self.current.beats[0] = Some(Beats::new(survivors.into_iter().map(|id| (id, 0)).collect()));
        self.unmet = tr.unmet;

        self.advance(Action::Meet);
        self.current.pairs = Pairs::Node(Rc::new(tr.before_clean.unwrap()));

        self.advance(Action::Diag);
        self.current.live = Rc::new(fin.ord.iter().map(|&i| i != 0).collect());
    }
}

impl pinned::TracePin for History {
    fn replay(&self) -> bool {
        true
    }
    fn warm(&self) -> bool {
        self.focus.is_some()
    }
    fn done(&self) -> bool {
        matches!(&self.focus, Some(Focus::Symbols(xs))
            if xs.iter().all(|&x| !self.current.live[x]))
    }
    fn trim(&mut self, k: pinned::Trim, old: &[usize], live: &[bool], echo: pinned::EchoRef) {
        self.pin_stage(
            match k {
                pinned::Trim::Serial => Action::Serial,
                pinned::Trim::Diag => Action::Diag,
                pinned::Trim::Mark => Action::Mark,
                pinned::Trim::Para(i) => Action::Parallel(i, true),
            },
            echo,
        );
        let bs = Rc::make_mut(&mut self.current.live);
        for (&x, &b) in old.iter().zip(live) {
            bs[x] = b;
        }
    }

    fn pair(&mut self, k: pinned::Pair, old: &[usize], rel: &Relation, echo: pinned::EchoRef) {
        self.pin_stage(
            match k {
                pinned::Pair::Init => Action::PairInput,
                pinned::Pair::Joint => Action::Joint,
                pinned::Pair::Meet => Action::Meet,
                pinned::Pair::Serial => Action::Serial,
                pinned::Pair::Mark => Action::Mark,
                pinned::Pair::Para(i) => Action::Parallel(i, false),
            },
            echo,
        );
        let mut idx = vec![usize::MAX; self.current.live.len()];
        for (i, &x) in old.iter().enumerate() {
            idx[x] = i;
        }
        self.current.pairs = Pairs::Pin(Rc::new((rel.clone(), idx)));
    }
}
