use super::*;
use crate::band_claims::Builder;
use crate::joins::factor::{Engine, Step};
use dictionary::{Claims, Kind};

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Mask => NAME,
            Kind::Forest => "ang/E/Sym/Cumulative",
            Kind::Unary => "ang/E/Sym/Unary",
            Kind::Pair => "ang/E/Sym/Dyad",
            Kind::Shot => "ang/E/Sym/Shot",
            Kind::Local => "ang/E/Sym/Local",
        }
    }
    fn priority(self) -> u32 {
        match self {
            Kind::Mask => 100,
            Kind::Forest => 99,
            _ => 98,
        }
    }
}

pub(super) fn register(p: &mut Pack, claims: Claims) {
    let c = Rc::new(claims);
    let rw = p.rank_w();
    let pred = "E.Sym";
    let key = p.schema().key(pred);
    let y = key.extract(K, Y);
    let m = c.mask;
    for k in Kind::ALL {
        let f = &c.sets[k as usize];
        let ix = Tm::var(f.head.bits(), 1);
        let head = f.head.row(ix);
        let mut guard = key.resize(K).eqb(head.extract(rw, K));
        if k == Kind::Mask {
            guard = ix.eqb(Tm::zero(ix.w())).or(guard);
        }
        let spec = Claim {
            pred: pred.into(),
            ix_w: ix.w(),
            valid: ix.below(f.head.n()),
            guard,
            effect: Path::new(m, f.shape.row(ix), y).bit.not(),
            rank: head.resize(rw),
            priority: k.priority(),
        };

        let ds = c.clone();
        p.add(k.name(), spec, move |s| {
            let f = &ds.sets[k as usize];
            let a = s.root();
            match k {
                Kind::Mask | Kind::Forest => {
                    for &(child, t) in &f.children {
                        let idx = t.row(ix);
                        let atom = if child == Kind::Forest {
                            let link = ds.sets[child as usize].head.row(idx).extract(rw, K);
                            s.call(a, "E.SymLower", link).atoms[0]
                        } else {
                            a
                        };
                        s.cite(atom, child.name(), idx);
                    }
                }

                Kind::Unary | Kind::Pair if f.head.n() > 0 => {
                    s.project(a, "E.SymStatic");
                    let pair = k == Kind::Pair;
                    let atoms = s.call(a, "AC.pivot", f.side.row(ix)).atoms;
                    if pair {
                        s.cite_ledger(atoms[0], "N.Pair");
                    } else {
                        s.cite_ledger(atoms[1], "N.Sym");
                    }
                }
                _ => s.invoke(a),
            }
        });

        let c = c.clone();
        p.certify_with_dynamic(k.name(), move |b| {
            crate::joins::factor::prove_dynamic(b.query(), |e| {
                if matches!(k, Kind::Mask | Kind::Forest) {
                    union(e, b, &c, k)
                } else {
                    terminal(e, b, &c, k)
                }
            })
        });
    }
}

#[derive(Copy, Clone)]
struct Path {
    shape: Tm,
    id: Tm,
    word: Tm,
    bit: Tm,
}
impl Path {
    fn new(m: Mask, shape: Tm, y: Tm) -> Self {
        let pos = m.pos(y);
        let id = m.from_shape(shape, m.zone(y));
        Path { shape, id, word: m.bitmap(id, m.chunk(pos)), bit: m.member(id, pos) }
    }
}

/// Whenever this path ends in an asserted bit, shape is not the
/// distinguished empty shape.
fn nonempty(e: &mut Engine, m: Mask, z: Tm, pos: Tm, p: Path) -> Step {
    e.branch(p.shape.eqb(Tm::zero(p.shape.w())), |e| {
        let zones = e.scan(z)?;
        e.learn(&zones, p.id.eqb(Tm::zero(p.id.w())))?;
        let chunks = e.scan(m.chunk(pos))?;
        e.learn(&chunks, p.word.eqb(Tm::zero(p.word.w())))?;
        e.proof().mask_zero(p.word.w(), pos.resize(BITS));
        Ok(())
    })
}

fn union(e: &mut Engine, b: &Builder, c: &Claims, k: Kind) -> Step {
    let m = c.mask;
    let f = &c.sets[k as usize];
    let y = b.key().extract(K, Y);
    let pos = m.pos(y);
    let z = m.zone(y);
    let out = Path::new(m, f.shape.row(b.ix()), y);

    // Effect violation gives output bit. Remove dummy token by
    // demonstrating its shape would be empty.
    let mut tokens = e.scan(b.ix())?;
    if k == Kind::Mask {
        let empty = out.shape.eqb(Tm::zero(out.shape.w()));
        let ix = b.ix();
        // If wildcard would give empty shape.
        e.learn(&tokens, ix.eqb(Tm::zero(ix.w())).not().or(empty))?;
        nonempty(e, m, z, pos, out)?;
        // Need remove dummy from relation before guard activations.
        let notzero = ix.eqb(Tm::zero(ix.w())).not();
        e.record(notzero)?;
        let ti = tokens.pos(0);
        tokens = e.retain(&tokens, &[ti.eqb(Tm::zero(ix.w())).not()])?;
    }

    let mut paths = vec![out];
    for (j, &(child, t)) in f.children.iter().enumerate() {
        let cf = &c.sets[child as usize];
        let idx = t.row(b.ix());
        let p = Path::new(m, cf.shape.row(idx), y);

        // Child bit cannot hold: if bit, shape nonempty, so we
        // didn't use the OOB sentinel. For those rows check the
        // citation is applicable (including projection guard).
        e.branch(p.bit, |e| {
            nonempty(e, m, z, pos, p)?;

            // Selector is shape nonzero; filter using positional
            // computation rather than constraint-aware inference.
            let shape = cf.shape.row(t.row(tokens.pos(0)));
            let real = e.retain(&tokens, &[shape.eqb(Tm::zero(shape.w())).not()])?;
            e.touch(&[p.bit])?;
            // Locate guard without assuming citation rule
            // (which in this branch would imply !guard).
            e.focus(&b.query().pos);
            e.learn(&real, b.query().rules[j].guard)?;
            Ok(())
        })?;

        // On this common ray, unequal bits throughout the paths imply
        // different shapes as well as different mask IDs here.
        e.branch(p.shape.eqb(out.shape), |_| Ok(()))?;
        e.branch(p.id.eqb(out.id), |_| Ok(()))?;
        paths.push(p);
    }

    // Filter by these disequalities while enumerating layers.
    fn neq(e: &mut Engine, r: &crate::joins::factor::Rel) -> Step<crate::joins::factor::Rel> {
        let xs = r.cols().into_iter().skip(1).map(|x| x.eqb(r.pos(0)).not()).collect::<Vec<_>>();
        e.retain(r, &xs)
    }

    let shapes = e.select(&tokens, &paths.iter().map(|p| p.shape).collect::<Vec<_>>())?;
    let shapes = neq(e, &shapes)?;
    let zones = e.scan(z)?;
    let per_zone = e.join(&shapes, &zones, &[])?;
    let ids = paths.iter().map(|p| p.id).collect::<Vec<_>>();
    let per_zone = e.select(&per_zone, &ids)?;
    let changed = neq(e, &per_zone)?;
    let distinct = e.distinct(&changed, &ids)?;
    let chunks = e.scan(m.chunk(pos))?;
    let pairs = e.join(&distinct, &chunks, &[])?;

    // Finite rows check that the bitmap OR computes the parent.
    let chunk = pairs.pos(ids.len());
    let word = |j| m.bitmap(pairs.pos(j), chunk);
    let union = (2..ids.len()).fold(word(1), |x, j| x.or(word(j)));
    e.assert_pos(&pairs, union.eqb(word(0)));
    let mut u = paths[1].word;
    for p in paths.iter().skip(2) {
        e.proof().mask_or(u, p.word, pos.resize(BITS));
        u = u.or(p.word);
    }
    Ok(())
}

fn terminal(e: &mut Engine, b: &Builder, c: &Claims, k: Kind) -> Step {
    let m = c.mask;
    let f = &c.sets[k as usize];
    let ix = b.ix();
    let y = b.key().extract(K, Y);
    let sp = b.key().resize(SP);
    let r = f.side.row(ix);
    let p = Path::new(m, f.shape.row(ix), y);
    let z = m.zone(y);
    let pos = m.pos(y);
    let chunk = m.chunk(pos);
    let raw = crate::band_claims::sub(&[y, r])(c.raw);

    let tokens = e.scan(ix)?;

    // Nonempty zone masks only.
    let id_zero = p.id.eqb(Tm::zero(p.id.w()));
    let chunks = e.scan(chunk)?;
    let bit = pos.resize(BITS);
    e.branch(id_zero, |e| {
        e.learn(&chunks, p.word.eqb(Tm::zero(p.word.w())))?;
        e.proof().mask_zero(p.word.w(), bit);
        Ok(())
    })?;
    let zones = e.scan(z)?;
    let by_zone = e.join(&tokens, &zones, &[])?;
    let zs = e.select(&by_zone, &[ix, z, p.id])?;
    let zs = e.retain(&zs, &[zs.pos(2).eqb(Tm::zero(p.id.w())).not()])?;

    // All set bits for the terminal masks in question.
    let blocks = e.join(&zs, &chunks, &[])?;
    let hits = e.expand_mask(&blocks, p.word, bit)?;

    let rays = e.scan(y)?;
    if k == Kind::Unary || k == Kind::Pair {
        // Classify positions by raw pipe payload sets.
        let sides = e.scan(r)?;
        let both = e.join(&rays, &sides, &[])?;
        let mut payload = vec![raw];
        if k == Kind::Pair {
            payload.push(z);
        }
        let cell = Tm::pack(&[pos, z, r, sp]);
        let (class, _, classes) = e.split_index(&both, cell, 1 << cell.w(), &payload)?;
        let used = e.distinct(&hits, &[ix, class])?;
        let rows = e.join(&used, &classes, &[class])?;
        e.filter_dynamic(&rows, &[0])?;
    } else {
        let hits = e.select(&hits, &[ix, z, pos])?;
        let rows = e.join(&hits, &rays, &[sp, z, pos])?;
        let rows = e.select(&rows, &[ix, y])?;
        e.tighten_dynamic(&rows)?;
    }
    Ok(())
}
