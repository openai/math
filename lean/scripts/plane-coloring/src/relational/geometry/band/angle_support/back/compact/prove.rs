//! Proof queries for the reasons.

use super::*;
use boundary::Sel;

pub(super) fn build(c: &Context, s: &mut Session, why: Why, data: Tm) {
    s.scan(s.ix());
    let mut p = Proof { c, s, job: None };
    let mut play = data;
    if why.uses_job() {
        p.job = Some(data.resize(32));
        play = data.extract(32, data.w() - 32);
    }
    p.explain(why, play);
}

struct Proof<'a, 'p> {
    c: &'a Context<'a>,
    s: &'a mut Session<'p>,
    job: Option<Tm>,
}

impl Proof<'_, '_> {
    fn ban(&mut self, a: Atom, p: Pred) {
        self.c.cite(self.s, a, p);
    }

    fn call(&mut self, a: Atom, rule: &str, play: Tm) -> Vec<Atom> {
        self.s.call(a, &self.c.name(rule), play).atoms
    }

    fn project(&mut self, a: Atom, rule: &str) -> Vec<Atom> {
        self.call(a, rule, Tm::zero(0))
    }

    fn active(&mut self, a: Atom, rule: &str, play: Tm) -> Vec<Atom> {
        let call = self.s.call(a, &self.c.name(rule), play);
        for i in call.guarded {
            self.s.activate(i);
        }
        call.atoms
    }

    /// Restrict symbol witness to inputs; also try direct negatives.
    fn witness(&mut self, a: Atom, sel: Sel<Tm>) {
        match sel {
            Sel::Mark(d) if self.c.prefix == "E" => {
                let prev = self.s.rank().sub(Tm::nat(self.s.rank().w(), 1));
                let r = self.s.cite(a, "E.RWL", prev.app(a.key().resize(7)));
                self.s.activate(r);
                self.c.shapes.as_ref().unwrap().cite(self.c, self.s, a, d);
                if let Some(g) = self.c.groups.get(&Pred::Sym) {
                    g.cite(self.s, a);
                }
                return;
            }
            _ => self.c.boundary.cite(self.s, a, self.job.unwrap(), sel),
        }
        self.ban(a, Pred::Sym);
    }

    fn dummy(&self) -> Tm {
        Tm::zero(self.c.symbol_w)
    }

    fn explain(&mut self, why: Why, data: Tm) {
        let root = self.s.root();
        use self::Why::*;
        match why {
            Prior(_) => self.s.invoke(root),
            HasMark => {
                let y = self.active(root, "has_demand", data)[0];
                self.witness(y, Sel::Mark(data));
            }
            SymEmpty => {
                let a = self.project(root, "sym_facts")[0];
                self.ban(a, Pred::Has);
            }
            SymDiag => {
                let a = self.project(root, "sym_diag")[0];
                self.ban(a, Pred::Pair);
            }
            SymMark => {
                let a = self.active(root, "sym_demand", data)[0];
                let y = self.project(a, "pair_facts")[1];
                self.witness(y, Sel::Mark(data));
                if self.c.prefix == "E" {
                    // Join gap through zone compatibility on both rays.
                    let k = root.key().resize(109);
                    let zone = |b: Atom| {
                        self.c.instance.scalars["E.zone"]
                            .at(&[k, b.key().extract(109, 18)])
                            .resize(4)
                    };
                    self.s.scan(zone(root).app(zone(y)).app(a.key().extract(127, 4)));
                }
                self.ban(a, Pred::Pair);
            }
            PairSym => {
                for a in self.project(root, "pair_facts") {
                    self.ban(a, Pred::Sym);
                }
            }
            PairSwap => {
                let a = self.project(root, "pair_swap")[0];
                self.ban(a, Pred::Pair);
            }

            SymReach | PairReach | SymNote | PairNote => {
                let serial = if why.pred() == Pred::Sym {
                    self.call(root, "sym_serial", self.dummy())[0]
                } else {
                    self.project(root, "pair_serial")[0]
                };
                if matches!(why, SymReach | PairReach) {
                    if let Some(c) = self.c.cuts {
                        c.cite(self.s, serial, data);
                    } else {
                        let a = self.call(serial, "serial_reach", data)[0];
                        self.ban(a, Pred::SReach);
                    }
                } else {
                    let a = self.call(serial, "serial_note", data)[0];
                    self.ban(a, Pred::Note);
                }
            }

            BeatEmpty => {
                let a = self.project(root, "beat_has")[0];
                self.ban(a, Pred::Has);
            }
            BeatRot => {
                let a = self.call(root, "beat_shift", data)[0];
                self.ban(a, Pred::Beat);
            }
            BeatPort => {
                let port = self.port(root);
                self.ban(port, Pred::PortBeat);
            }
            BeatEdge => {
                // payload two slots j≤k in view order, i.e. node order.
                let j = data.resize(3);
                let k = data.extract(3, 3);
                let n = self.port(root);
                let b = self.s.call(n, "N.beat_shift", j).atoms[0];
                let a = self.s.call(b, "N.beat_pair", k.sub(j)).atoms[0];
                self.ban(a, Pred::PortPair);
            }
            BeatPin => {
                let parallel = self.call(root, "beat_pin", self.dummy())[0];
                self.gates(parallel, true);
            }
            BeatSeed => self.seed(data),
            BeatMark => {
                let atoms = self.active(root, "beat_demand", data);
                self.witness(atoms[0], Sel::Mark(data));
                let diag = self.project(atoms[0], "sym_diag")[0];
                self.ban(diag, Pred::Pair);
                self.project(atoms[1], "parallel_static");
                self.gates(atoms[1], true);
            }

            NoteSymbols => self.symbols(),
            SReach => self.sreach(),
            PairJL | PairJR | JReach => super::joint::build(self.s, why, data),
            NoteArcs => self.arcs(),
            PReach => self.preach(),
        }
    }

    /// Beat projects to node beat, Tune unchanged.
    fn port(&mut self, b: Atom) -> Atom {
        if self.c.node() { b } else { self.project(b, "Beat.node")[0] }
    }

    /// A fixed arc candidate: check note support at slots; optionally
    /// its reach conditions.
    fn gates(&mut self, parallel: Atom, reach: bool) {
        for j in 0..6 {
            let a = self.call(parallel, "parallel_note", Tm::nat(3, j))[0];
            self.ban(a, Pred::Note);
            if self.c.node() {
                let q = self.project(a, "note_pair")[0];
                self.project(q, "pair_proj");
            } else {
                let b = self.call(a, "note_pin", self.dummy())[0];
                self.ban(b, Pred::Note);
            }
        }
        if reach {
            for fwd in [true, false] {
                let a = self.call(parallel, "parallel_reach", Tm::bool(fwd))[0];
                self.ban(a, Pred::PReach);
            }
        }
    }

    fn seed(&mut self, j: Tm) {
        let shifted = self.call(self.s.root(), "beat_shift", j)[0];
        let parallel = if self.c.node() {
            self.project(shifted, "beat_self")[0]
        } else {
            let atoms = self.active(shifted, "beat_seed", Tm::zero(0));
            let key = shifted.key();
            let k = self.c.key_w;
            let sel =
                Sel::Note(key.extract(k, 2), key.extract(k + 2, 12), key.extract(k + 2 + 72, 8));
            self.witness(atoms[0], sel);
            atoms[1]
        };
        self.gates(parallel, true);
    }

    fn serial_witness(&mut self, serial: Atom, sel: Sel<Tm>) {
        let facts = self.project(serial, "serial_facts");
        self.witness(facts[0], sel);
        self.project(facts[1], "pair_facts");
        self.ban(facts[1], Pred::Pair);
    }

    fn symbols(&mut self) {
        let root = self.s.root();
        if self.c.node() {
            let a = self.project(root, "note_pair")[0];
            self.project(a, "pair_facts");
            self.ban(a, Pred::Pair);
        } else {
            let serial = self.project(root, "note_serial")[0];
            let key = root.key();
            let k = self.c.key_w + 1 + self.c.symbol_w;
            self.serial_witness(
                serial,
                Sel::Note(key.extract(k, 2), key.extract(k + 2, 12), key.extract(k + 14, 8)),
            );
        }
    }

    fn sreach(&mut self) {
        let root = self.s.root();
        let step = self.project(root, "sreach_step");
        let key = root.key();
        let k = self.c.key_w + 1 + self.c.symbol_w;
        // Split side: gap can now join on the resulting cell.
        self.split(key.extract(k, 1));
        self.s.scan(step[0].key().extract(k + self.c.symbol_w, 4));
        self.serial_witness(
            step[0],
            Sel::Side(key.extract(k, 1), key.extract(k + 1, 16), key.extract(k + 17, 6)),
        );
        self.ban(step[1], Pred::SReach);
    }

    fn rev(&self, key: Tm) -> Tm {
        // key starts with context, column, endpoint
        let k = self.c.key_w;
        let i = key.extract(k + 1 + self.c.symbol_w, 2);
        self.c.instance.scalars[&self.c.name("rev")].at(&[key.resize(k), i])
    }

    fn flip(&self, j: Tm) -> Tm {
        self.c.instance.scalars["SlotId.flip"].at(&[j])
    }

    fn split(&mut self, t: Tm) {
        self.s.hint(crate::joins::Hint::Split(t));
    }

    /// Alternatives to a Note challenge.
    fn arcs(&mut self) {
        let root = self.s.root();
        let parallel = self.project(root, "note_parallel")[0];
        let k = self.c.key_w + 1 + self.c.symbol_w + 2 + 12 + 8;
        let j = root.key().extract(k + 1, 3);
        let v = self.rev(root.key()).mux(self.flip(j), j);
        for i in 0..6 {
            self.split(v.eqb(Tm::nat(3, i)));
        }
        self.tune_check(parallel, true);
    }

    fn preach(&mut self) {
        let root = self.s.root();
        let step = self.project(root, "preach_step");
        let parallel = step[0];
        let k = self.c.key_w + 1 + self.c.symbol_w + 2;
        self.split(self.rev(root.key()));
        self.split(root.key().extract(k, 1));
        let d = parallel.key().extract(k + 80, 4);
        let z = parallel.key().extract(k + 72, 8);
        self.s.scan(d);
        self.split(d.eqb(Tm::zero(4)));
        self.s.scan(z);
        self.tune_check(parallel, false);
        self.ban(step[1], Pred::PReach);
    }

    /// Large query common to Note and PReach. Static tune catalog for
    /// candidates; slot gates and reach conditions; port pair and beat
    /// blockers as well as internal (earlier) beat blockers.
    fn tune_check(&mut self, parallel: Atom, reach: bool) {
        self.project(parallel, "parallel_static");
        let beat = self.project(parallel, "parallel_facts")[0];
        let port = self.port(beat);
        for i in self.s.call(port, "N.catalog", Tm::zero(0)).guarded {
            self.s.activate(i);
        }

        // Scan a tune + rotation id.
        let lib = TuneLib::new(self.c.instance);
        let n_key_w = self.s.schema().w("N.Has");
        let t = port.key().extract(n_key_w + 2, 72);
        let j = lib.rot(t);
        self.s.scan(lib.gid(t).app(j));

        self.gates(parallel, reach);

        // Whole-beat blockers use the catalog representative.
        let play = self.rev(parallel.key()).mux(j, self.flip(j));
        let rep = self.call(beat, "beat_shift", play)[0];
        self.ban(rep, Pred::Beat);
        let n = self.port(rep);
        self.ban(n, Pred::PortBeat);

        if self.c.groups.contains_key(&Pred::PortPair) {
            for i in 0..6 {
                let b = self.s.call(n, "N.beat_shift", Tm::nat(3, i)).atoms[0];
                for d in 0..6 - i {
                    let a = self.s.call(b, "N.beat_pair", Tm::nat(3, d)).atoms[0];
                    self.ban(a, Pred::PortPair);
                }
            }
        }
    }
}
