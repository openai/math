//! Hearing anchor whitelist.
//!
//! For one loss task — lane row, marker request — any occurrence
//! meeting that request must be one of the task candidates. Prove
//! via nested positive constraints:
//!
//! * Lane rays, at this phase.
//! * Those hitting the given marker (or wish-test gate).
//! * Restricted using the half-row on one side.
//! * Candidates, incorporating also the other endpoint for joint tasks.
//!
//! Rays excluded in the last two steps incur demands for E.MemoSym
//! on respectively the half or full link.

use super::*;

const LINK: I = SPINE + 2 * PORT + 32;
const MARK: I = 6 + 24;

/// One spine at a Tube phase
struct Shore<'a> {
    phase: &'a Phase,
    sp: I,
    by_port: [HashMap<I, &'a Bits>; 2],
}

impl<'a> Shore<'a> {
    fn new(phase: &'a Phase, sp: I) -> Self {
        let lane = &phase.snap.lanes[&sp];
        let by_port = from_fn(|r| lane.h[r].values().map(|(p, m)| (port(*p), m)).collect());
        Self { phase, sp, by_port }
    }
    fn lane(&self) -> &Lane {
        &self.phase.snap.lanes[&self.sp]
    }
}

/// Restricted to mark hit only. For a marker, depends only on
/// the marker id and the frame of one endpoint; group tasks by
/// these to do the pipe/ray filter just once.
struct Class {
    shore: I,
    mark: I,
    frame: I,     // unused if wish
    rays: Vec<I>, // lane-local
}

/// Mark on this shore. List restricted using old half-row at r.
/// If marker, this is the mark side; if wish, pick arbitrarily.
/// (The edge rule uses Wants #0, which records gated rays.)
struct Fringe {
    shore: I,
    class: I,
    port: I,
    candidates: Vec<I>,
}

/// Group the tasks. Compute intermediate whitelists.
struct Coast<'a> {
    shores: Vec<Shore<'a>>,
    classes: Vec<Class>,
    fringes: Vec<Fringe>,
    which: Vec<I>, // fringe per task
}

impl<'a> Coast<'a> {
    fn new(tasks: &[Task<'a>], wants: Table) -> Self {
        let mut shores = vec![];
        let mut classes = vec![];
        let mut by_class = HashMap::new();
        let mut fringes = vec![];
        let mut by_sp = HashMap::new();
        let mut by_mark = HashMap::new();
        let mut which = vec![];
        for t in tasks {
            let u = *by_sp.entry((t.phase.pre, t.lane)).or_insert_with(|| {
                shores.push(Shore::new(t.phase, t.lane));
                shores.len() - 1
            });

            let (r, mark) = t.batch.marker.map_or((0, 1), |(r, m)| (r, (r << 5) | (m << 6)));
            let p = t.edge().0[r];
            let shore = &shores[u];
            let lane = shore.lane();
            let frame = if mark & 1 == 0 { p.g.0 } else { 0 };
            let class = *by_class.entry((u, mark, frame)).or_insert_with(|| {
                let mut rays = vec![];
                if let Some((_, m)) = t.batch.marker {
                    let v = &t.phase.snap.vertices[&p.i];
                    let j = v.marks.iter().position(|&x| x == m).unwrap();
                    let perm = &ty(v.t).perm[p.g.0];
                    for x in 0..lane.ids.len() {
                        let q = perm[lane.rays[x].q[r]];
                        if v.dot[q] >> j & 1 != 0 {
                            rays.push(x);
                        }
                    }
                } else {
                    for x in 0..lane.ids.len() {
                        let y = lane.ids[x];
                        if wants.data().word(y, 0) & 1 != 0 {
                            rays.push(x);
                        }
                    }
                }
                classes.push(Class { shore: u, mark, frame, rays });
                classes.len() - 1
            });
            let idx = by_mark.entry((class, port(p))).or_insert_with(|| {
                let mask = shore.by_port[r][&port(p)];
                let candidates = classes[class]
                    .rays
                    .iter()
                    .copied()
                    .filter(|&x| mask.get(x))
                    .map(|x| lane.ids[x])
                    .collect();
                fringes.push(Fringe { shore: u, class, port: port(p), candidates });
                fringes.len() - 1
            });
            which.push(*idx);
        }
        Self { shores, classes, fringes, which }
    }
}

// Positive claim wrapper. Token = absolute row id, width JOB,
// count restricted by demand at compaction. y is high ray field.
// Stamp decreasing by level (task→fringe→class→shore).
const SYM: &str = "E.Sym";
fn ix() -> Tm {
    Tm::var(JOB, 1)
}
fn k() -> Tm {
    Tm::var(LINK + RAY, 0).resize(LINK)
}
fn spine() -> Tm {
    k().resize(SPINE)
}
fn y() -> Tm {
    Tm::var(LINK + RAY, 0).extract(LINK, RAY)
}

#[derive(Clone, Copy)]
struct List {
    name: &'static str,
    allowed: Table,
}

impl List {
    fn make(
        p: &mut Register,
        name: &'static str,
        rank: Table,
        guard: Tm,
        aux: Option<Tm>,
        allow: impl Fn(I) -> Vec<I>,
        proof: impl Fn(&mut Session) + 'static,
    ) -> Self {
        let n = rank.n();
        assert!(crate::relational_algebra::bits(n) <= JOB);
        let mut col = Column::new(JOB + RAY);
        let mut live = Column::new(1);
        let mut count = 0;
        for i in 0..n {
            let tok = Bv::new(JOB, i);
            let yes = p.prev().is_none_or(|d| d.contains(name, &tok));
            live.push(&Bv::bool(yes));
            if yes {
                count += 1;
                for y in allow(i) {
                    col.push(&tok.app(&Bv::new(RAY, y)));
                }
            }
        }
        let allowed = Table::lit(col.select(&col.argsort()));
        // Unclaimed case
        let mut valid = ix().ult(Tm::nat(JOB, n));
        if count == 0 {
            valid = Tm::bool(false);
        } else if count < n {
            valid = valid.and(Table::lit(live).row(ix()));
        }
        let mut effect = allowed.has(ix().app(y()));
        if let Some(t) = aux {
            effect = effect.and(t);
        }
        p.add(
            name,
            Claim {
                pred: SYM.into(),
                ix_w: JOB,
                rank: rank.row(ix()),
                priority: 0,
                valid,
                guard,
                effect,
            },
            move |s| {
                if count != 0 {
                    s.scan(ix());
                    proof(s);
                }
            },
        );
        Self { name, allowed }
    }

    fn cite(self, s: &mut Session, a: Atom, token: Tm) {
        let r = s.cite(a, self.name, token);
        s.activate(r);
        let y = a.key().extract(LINK, RAY);
        s.scan(self.allowed.rank(token.app(y)));
    }
}

fn col<X>(w: I, xs: &[X], f: impl Fn(&X) -> I) -> Table {
    Table::lit(Column::from_fn(w, xs.len(), |i| {
        let n = f(&xs[i]);
        assert!(crate::relational_algebra::bits(n) <= w);
        Bv::new(w, n)
    }))
}

/// Alive spine rays via E.RWL
fn shore(p: &mut Register, xs: &[Shore], qraw: [Tm; 2]) -> (List, [Table; 2]) {
    let rank = col(RANK_W, xs, |s| s.phase.post - 4);
    let pre = col(RANK_W, xs, |s| s.phase.pre);
    let sp = col(SPINE, xs, |s| s.sp);
    let guard = spine().eqb(sp.row(ix()));
    // Auxiliary raw pipe alphabets, to factor the hit test by pipe
    // rather than enumerate rays.
    let alpha = from_fn(|r| {
        let mut col = Column::new(JOB + PIPE);
        for (j, s) in xs.iter().enumerate() {
            let t = book().sp[s.sp][r].t;
            let set: BTreeSet<_> = s.lane().rays.iter().map(|y| q(t, y.q[r])).collect();
            for v in set {
                col.push(&Bv::new(JOB, j).app(&Bv::new(PIPE, v)));
            }
        }
        Table::lit(col)
    });
    let side = |r: I| alpha[r].has(ix().app(qraw[r]));
    let aux = Some(side(0).and(side(1)));
    let list = List::make(
        p,
        "T.shore",
        rank,
        guard,
        aux,
        |i| xs[i].lane().ids.clone(),
        move |s| {
            s.project(s.root(), "E.SymStatic");
            let r = s.cite(s.root(), "E.RWL", pre.row(ix()).app(spine()));
            s.activate(r);
            s.scan(y());
        },
    );
    (list, alpha)
}

fn endpoint(r: Tm) -> Tm {
    r.mux(k().extract(SPINE + PORT, PORT), k().extract(SPINE, PORT))
}

fn class(p: &mut Register, i: &crate::relational_rules::Instance, c: &Coast) -> (List, Table) {
    let qraw = from_fn(|r| i.scalars["Raw.q"].at(&[y(), Tm::bool(r != 0)]));
    let (alive, alpha) = shore(p, &c.shores, qraw);
    let xs = &c.classes;
    let rank = col(RANK_W, xs, |f| c.shores[f.shore].phase.post - 3);
    let sp = col(SPINE, xs, |f| c.shores[f.shore].sp);
    let lane = col(JOB, xs, |f| f.shore);
    let mark = col(MARK, xs, |f| f.mark);
    let frame = col(11, xs, |f| f.frame);

    let m = mark.row(ix());
    let r = m.extract(5, 1);
    let same = m.resize(1).or(endpoint(r).extract(PORT - 11, 11).eqb(frame.row(ix())));
    let hit = i.scalars["T.anchorHit"].at(&[k(), m, y()]);
    let guard = spine().eqb(sp.row(ix())).and(same).and(hit);
    let list = List::make(
        p,
        "T.class",
        rank,
        guard,
        None,
        |i| {
            let ids = &c.shores[xs[i].shore].lane().ids;
            xs[i].rays.iter().map(|&x| ids[x]).collect()
        },
        move |s| {
            s.hint(crate::joins::Hint::Split(m.resize(1)));
            s.hint(crate::joins::Hint::Split(r));
            let a = s.root();
            let token = lane.row(ix());
            let call = s.cite(a, alive.name, token);
            s.activate(call);
            for j in 0..2 {
                s.hint(crate::joins::Hint::If(m.resize(1).not()));
                s.hint(crate::joins::Hint::If(if j == 0 { r.not() } else { r }));
                s.scan(alpha[j].rank(token.app(qraw[j])));
            }
            s.scan(alive.allowed.rank(token.app(y())));
        },
    );
    (list, mark)
}

#[derive(Clone, Copy)]
struct Marker {
    class: Table,
    value: Table,
}
impl Marker {
    fn row(self, x: Tm) -> Tm {
        self.value.row(self.class.row(x))
    }
}

/// Restricted by half-row.
fn fringe(p: &mut Register, i: &crate::relational_rules::Instance, c: &Coast) -> (List, Marker) {
    let (class, value) = class(p, i, c);
    let xs = &c.fringes;
    let rank = col(RANK_W, xs, |f| c.shores[f.shore].phase.post - 2);
    let sp = col(SPINE, xs, |f| c.shores[f.shore].sp);
    let port = col(PORT, xs, |f| f.port);
    let mark = Marker { class: col(JOB, xs, |f| f.class), value };

    let m = mark.row(ix());
    let r = m.extract(5, 1);

    let given = endpoint(r);
    let hit = i.scalars["T.anchorHit"].at(&[k(), m, y()]);
    let guard = spine().eqb(sp.row(ix())).and(given.eqb(port.row(ix()))).and(hit);
    let list = List::make(
        p,
        "T.fringe",
        rank,
        guard,
        None,
        |i| xs[i].candidates.clone(),
        move |s| {
            let a = s.root();
            s.hint(crate::joins::Hint::Split(m.resize(1)));
            s.hint(crate::joins::Hint::Split(r));
            class.cite(s, a, mark.class.row(ix()));
            let play = Tm::pack(&[r.not(), r, Tm::bool(false)]);
            let half = s.call(a, "E.SymSlice", play).atoms[0];
            s.memo(half, "E.MemoSym");
        },
    );
    (list, mark)
}

#[derive(Clone, Copy)]
pub(super) struct Anchor {
    pre: Table,
    setup: Table,
    via: Table,
    mark: Marker,
    list: List,
}

impl Anchor {
    pub(super) fn claim(
        p: &mut Register,
        xs: &[Task],
        i: &crate::relational_rules::Instance,
    ) -> Self {
        let c = Coast::new(xs, i.args.tables["wantsTable"]);
        let (fringe, mark) = fringe(p, i, &c);
        let via = col(JOB, &c.which, |&x| x);
        let rank = col(RANK_W, xs, |t| t.phase.post - 1);
        let pre = col(RANK_W, xs, |t| t.phase.pre);
        let setup = col(EPOCH + 2, xs, |t| {
            let flags = match t.loss.kind {
                0 => 1,
                1 => 2,
                _ => 3,
            };
            t.phase.snap.epoch | flags << EPOCH
        });
        let link = Table::lit(Column::from_fn(LINK, xs.len(), |j| xs[j].link().resize(LINK)));

        let fid = via.row(ix());
        let hit = i.scalars["T.anchorHit"].at(&[k(), mark.row(fid), y()]);
        let guard = k().eqb(link.row(ix())).and(hit);

        let list = List::make(
            p,
            "T.anchor",
            rank,
            guard,
            None,
            |j| xs[j].batch.candidates.iter().map(|&y| xs[j].ray(y)).collect(),
            move |s| {
                let a = s.root();
                fringe.cite(s, a, fid);
                s.memo(a, "E.MemoSym");
            },
        );
        Anchor { pre, setup, via, mark, list }
    }

    pub(super) fn entry(self, s: &mut Session, t: Tm) {
        s.scan(s.ix());
        let play = self.setup.row(t).app(self.mark.row(self.via.row(t)));
        let call = s.call(s.root(), "T.entry", play);
        let sym = call.atoms[0];
        let a = call.atoms[1];

        // Activate the mark hit, then whitelist restricted by it.
        for r in call.guarded {
            s.activate(r);
        }
        self.list.cite(s, sym, t);
        s.scan(call.witness.extract(RAY, BAR));

        let sq = s.project(a, "T.assign_any")[0];
        s.invoke(sq);
        assign::reject(s, a, self.pre.row(t));
    }
}
