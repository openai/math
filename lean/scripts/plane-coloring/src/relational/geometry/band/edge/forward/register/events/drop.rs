//! Challenges for missing symbols (zone, want or mark).
//!
//! Use a custom factored join for compact proof generation,
//! projecting blockers to root, one side, then the other.
//! Untrusted certificate generation for this proof's finite instances.

use super::*;
mod retro;
use crate::band_claims::Builder;
use crate::joins::factor::{self, Engine, Rel, Step};
use crate::relational_rules::Instance;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Test {
    Zone,
    Want,
    Mark(bool),
}
use self::Test::*;

impl Test {
    fn decode(n: Need) -> (Self, I) {
        if n < 12 {
            (Zone, n as I)
        } else if n == WANT {
            (Want, 0)
        } else {
            assert!(n >= 16);
            (Mark(n % 2 != 0), mk_mark(n) >> 6)
        }
    }

    fn left(self) -> bool {
        self == Mark(true)
    }

    /// Root challenge producing a symbol matching this test.
    fn challenge(self, s: &mut Session, t: Tm) -> crate::band_claims::Call {
        let (rule, payload) = match self {
            Zone => ("E.ask_zone", t.resize(ZONE)),
            Want => ("E.ask_mark", Tm::nat(MARK, 1)),
            Mark(r) => ("E.ask_hit", t.app(Tm::bool(r))),
        };
        s.call(s.root(), rule, payload)
    }
}

pub(super) fn register<'a>(p: &mut Pack<'a>, f: &'a EdgeData, i: &Instance) {
    let ops = Ops {
        mask: i.scalars["Drop.mask"].body,
        q: i.scalars["Raw.q"].body,
        ty: i.scalars["Drop.ty"].body,
        gap: i.scalars["Drop.gap"].body,
    };

    for (tag, test, width) in [
        ("DropZone", Zone, GAP),
        ("DropWant", Want, 0),
        ("DropMark0", Mark(false), CTX),
        ("DropMark1", Mark(true), CTX),
    ] {
        record(
            p,
            HAS,
            tag,
            (CODE, width),
            move |emit| {
                for t in &f.tape {
                    for &(k, s, n) in &t.drop {
                        let (kind, play) = Test::decode(n);
                        if kind == test {
                            emit(k, s, play);
                        }
                    }
                }
            },
            move |s, t| {
                let c = test.challenge(s, t);
                for i in c.guarded {
                    s.activate(i);
                }
                s.project(c.atoms[0], "E.SymStatic");
                blockers(s, &c.atoms, test.left());
                // Hint for automatic planner (retro).
                if c.witness.w() > Y {
                    s.scan(c.witness.extract(Y, 12));
                }
                s.scan(c.witness.resize(Y));
            },
        );

        let name = format!("E.loss.{tag}");
        retro::register(p, f, i, &name, test, ops);
        p.certify_with_dynamic(&name, move |b| {
            factor::prove_dynamic(b.query(), |eng| script(eng, b, test, ops))
        });
    }
}

#[derive(Clone, Copy)]
struct Ops {
    mask: Tm,
    q: Tm,
    ty: Tm,
    gap: Tm,
}

/// Dynamic negative blockers. Tags are also planner priorities; a stage
/// can be empty (e.g., no demands made it through to that depth).
#[derive(Clone, Copy)]
enum Stage {
    Has,
    Note,
    Root,
    PairNote,
    Left,
    Right,
    Full,
}
use self::Stage::*;

fn blockers(s: &mut Session, atoms: &[crate::band_claims::Atom], left: bool) {
    let a = atoms[0];
    for stage in [Has, Note, Root, PairNote, Left, Right, Full] {
        let n = s.origins().len();
        match stage {
            Has => s.memo(s.root(), "E.NoPort"),
            Root => {
                let root = s.call(a, "E.SymSlice", Tm::zero(3)).atoms[0];
                s.cite_ledger(root, SYM);
            }
            Note if atoms.len() > 1 => s.memo(atoms[2], "N.MemoSym"),
            PairNote if atoms.len() > 1 => s.memo(atoms[1], "N.MemoPair"),
            Note | PairNote => {}
            Left | Right => {
                let (bits, name) =
                    if left == matches!(stage, Left) { (6, "E.Half1") } else { (5, "E.Half0") };
                let side = s.call(a, "E.SymSlice", Tm::nat(3, bits)).atoms[0];
                s.memo(side, name);
            }
            Full => s.cite_ledger(a, SYM),
        }
        for i in n..s.origins().len() {
            s.config().order.insert(i, stage as i32);
        }
    }
}

impl Stage {
    fn ids(self, b: &Builder) -> Vec<I> {
        let cfg = &b.query().cfg;
        cfg.dynamic.keys().copied().filter(|i| cfg.order[i] == self as i32).collect()
    }
    fn filter(self, e: &mut Engine, b: &Builder, r: &Rel) -> Step<Rel> {
        e.filter_dynamic(r, &self.ids(b))
    }
}

fn script(e: &mut Engine, b: &Builder, test: Test, ops: Ops) -> Step {
    let ev = e.scan(b.ix())?;
    let c = &b.calls()[0]; // challenge
    let ev = Has.filter(e, b, &ev)?;
    let (_, ev) = expose(e, &ev)?;
    let sp = b.key().resize(SP);
    let gate = b.key().extract(ENDS, 32);
    let l = b.key().extract(SP + PORT * (test.left() as I), PORT);
    let r = b.key().extract(SP + PORT * ((!test.left()) as I), PORT);
    let v = b.rank();
    let y = c.witness.resize(Y);

    // Match the challenge on the left.
    let el = e.distinct(&ev, &[sp, c.play, v, l, gate])?;
    let (lid, el) = expose(e, &el)?;
    for &i in &c.guarded {
        e.learn(&el, b.query().rules[i].guard)?;
    }
    let rays = e.scan(y)?;
    let rays = e.tighten(&rays)?;
    let t = if let Mark(side) = test {
        let mask = ops.mask.at(c.play.extract(1, CTX));
        let ctx = l.resize(CTX);
        let ty = ops.ty.at(ctx);
        let q = crate::band_claims::sub(&[y, Tm::bool(side)])(ops.q);
        let d = crate::band_claims::sub(&[y, Tm::bool(side)])(ops.gap);
        let qn = c.witness.extract(Y, 12);

        // The test is in port coordinates; scan that pipe first.
        let p = e.scan(qn)?;
        let p = e.tighten(&p)?;
        let prefixes = e.distinct(&el, &[ctx, mask, v])?;
        let types = e.distinct(&prefixes, &[ty, mask])?;
        let s = e.join(&types, &p, &[ty])?;
        let s = e.tighten(&s)?;
        let s = e.join(&prefixes, &s, &[ty, mask])?;
        let s = Note.filter(e, b, &s)?;
        let s = e.join(&el, &s, &[ctx, mask, v])?;

        // Root survivors per raw pipe.
        let raw = e.distinct(&s, &[sp, q, v])?;
        let ys = e.join(&raw, &rays, &[sp, q])?;
        let ys = Root.filter(e, b, &ys)?;

        // Still coarser than rays: pivot-gap.
        let gaps = [sp, q, v, d];
        let proj = e.distinct(&ys, &gaps)?;
        let s = e.join(&s, &proj, &[sp, q, v])?;
        let s = PairNote.filter(e, b, &s)?;
        e.join(&s, &ys, &gaps)?
    } else {
        let z = if test == Zone { c.play } else { Tm::zero(0) };
        let zv = e.distinct(&el, &[sp, z, v])?;
        let s = e.join(&zv, &rays, &[sp, z])?;
        let s = Root.filter(e, b, &s)?;
        e.join(&el, &s, &[sp, z, v])?
    };
    let t = Left.filter(e, b, &t)?;

    // Classify left prefixes by their surviving symbol sets. Factor through
    // pairs (left class, right prefix) to try the right blocker; survivors
    // are rare and for them join back with the original events.
    let class = classes(e, &t, lid, el.n(), y)?;
    let sets = e.distinct(&t, &[y, class])?;
    let pc = e.distinct(&ev, &[sp, v, r, gate, class])?;
    let (pid, pc) = expose(e, &pc)?;

    let t = e.join(&pc, &sets, &[class])?;
    let t = Right.filter(e, b, &t)?;
    let t = e.join(&ev, &t, &[pid])?;
    Full.filter(e, b, &t)?;
    panic!("unblocked challenge");
}

/// Add row-number column.
fn expose(e: &mut Engine, t: &Rel) -> Step<(Tm, Rel)> {
    let id = t.frame().i();
    let mut cols = t.frame().cols().to_vec();
    let mut ts = t.terms().to_vec();
    cols.push(Tm::index(t.n()));
    ts.push(id);
    Ok((id, e.rel(t.frame().with(cols), ts)?))
}

/// Class of key (index < n) by payload set.
fn classes(e: &mut Engine, t: &Rel, key: Tm, n: I, payload: Tm) -> Step<Tm> {
    let d = e.select(t, &[key, payload])?.data();
    let mut xs = vec![Vec::new(); n];
    for (k, y) in d[0].iter().zip(d[1].iter()) {
        xs[k.to_usize()].push(y.to_usize());
    }
    let mut codes = crate::relational_algebra::DHashMap::default();
    let cs: Vec<I> = xs
        .into_iter()
        .map(|mut ys| {
            ys.sort_unstable();
            ys.dedup();
            let c = codes.len();
            *codes.entry(ys).or_insert(c)
        })
        .collect();
    let w = crate::relational_algebra::bits(codes.len());
    Ok(Table::lit(Column::from_fn(w, n, |i| Bv::new(w, cs[i]))).row(key))
}
