//! Small helpers for cursor-based factorization in script.

use super::*;

/// Find a term by direct evaluation from columns. First exact column
/// wins; no cone inference here.
#[track_caller]
pub(super) fn pos(r: &Rel, t: Tm) -> Tm {
    fn go(r: &Rel, t: Tm, cache: &mut HashMap<Tm, Tm>) -> Result<Tm, Tm> {
        if let Some(&v) = cache.get(&t) {
            return Ok(v);
        }
        if let Some(i) = r.terms().iter().position(|&x| x == t) {
            return Ok(r.pos(i));
        }
        if let Node::Var(..) = t.node() {
            return Err(t);
        }
        let v = t.node().try_map(|x| go(r, x, cache))?.tm();
        cache.insert(t, v);
        Ok(v)
    }
    go(r, t, &mut HashMap::new()).expect("column unavailable")
}

pub(super) fn join(e: &mut Engine, r: &Rel, s: &Rel, t: Tm) -> Step<Rel> {
    e.eqjoin(r, s, pos(r, t), pos(s, t))
}
pub(super) fn keep(e: &mut Engine, r: &Rel, t: Tm) -> Step<Rel> {
    e.retain(r, &[pos(r, t)])
}
pub(super) fn select(r: &Rel, ts: &[Tm]) -> Rel {
    r.map(&ts.iter().map(|&t| pos(r, t)).collect::<Vec<_>>())
}

fn append(e: &mut Engine, r: &Rel, t: Tm, col: Tm) -> Step<Rel> {
    let mut ts = r.terms().to_vec();
    ts.push(t);
    let mut cols = r.frame().cols().to_vec();
    cols.push(col);
    e.rel(r.frame().with(cols), ts)
}

fn index(w: usize, is: &[usize]) -> Table {
    Table::intern(Column::from_fn(w, is.len(), |i| Bv::new(w, is[i])))
}

/// For data queries also reuse the planner's placement optimizations.
fn data(e: &mut Engine, r: &Rel, queries: &[Tm]) -> Vec<Column> {
    let r = r.map(queries);
    let f = r.frame();
    let cols = f.optimize(e.proof(), f.cols());
    let i = Tm::index(f.n());
    let inputs = Column::from_fn(i.w(), f.n(), |j| Bv::new(i.w(), j));
    Program::new(&[i], &cols).eval(f.n(), &[&inputs])
}

/// A (sorted) distinct projection. Also keep the new cursor in the
/// original relation. The cursor is named by a global term; usable as a
/// join key.
pub(super) struct Image {
    pub domain: Rel,
    pub dest: Rel,
    pub id: Tm,
}
pub(super) fn project(e: &mut Engine, r: &Rel, ts: &[Tm]) -> Step<Image> {
    let query = select(r, ts);
    let values = data(e, &query, &[Tm::pack(&query.cols())]).pop().unwrap();
    let mut ids = vec![0; r.n()];
    let mut reps = vec![];
    for group in values.argsort().chunk_by(|&i, &j| values.cmp_at(i, j).is_eq()) {
        for &i in group {
            ids[i] = reps.len();
        }
        reps.push(group[0]);
    }
    let to = index(crate::relational_algebra::bits(reps.len()), &ids);
    let map = to.row(Tm::index(r.n()));
    let dest = cover(e, &query, values.select(&reps), map)?;
    let id = dest.frame().i();
    let dest = append(e, &dest, id, Tm::index(dest.n()))?;
    let domain = append(e, r, id, map)?;
    Ok(Image { domain, dest, id })
}

/// Cover by literal rows via unary map.
fn cover(e: &mut Engine, r: &Rel, dst: Column, map: Tm) -> Step<Rel> {
    let tab = Table::intern(dst);
    let word = tab.row(Tm::index(tab.n()));
    let mut offset = 0;
    let cols = r
        .terms()
        .iter()
        .map(|t| {
            let col = word.extract(offset, t.w());
            offset += t.w();
            col
        })
        .collect();
    e.cover(r, tab.n(), cols, map)
}

/// A class for each input ID: same iff same set of output
/// payloads. As Engine::split, but input keys small and dense.
/// Class zero reserved for no payloads.
pub(super) struct Lists {
    pub tag: Tm,
    /// Columns payloads..., tag; sorted by tag.
    pub rows: Rel,
}

/// Child rows have an ID < n. Split by payloads.
pub(super) fn split(e: &mut Engine, n: usize, id: Tm, child: &Rel, payload: &[Tm]) -> Step<Lists> {
    let mut ps = payload.to_vec();
    ps.push(id);
    let r = select(child, &ps);
    let cols = r.cols();
    let (&key, msg) = cols.split_last().unwrap();
    let values = data(e, &r, &[key, Tm::pack(msg)]);
    let (keys, values) = (&values[0], &values[1]);
    let mut order = values.argsort();
    keys.sort(&mut order);
    let mut dests = vec![0; n];
    let mut ids = vec![0; r.n()];
    let mut dst = vec![];
    let mut cache = HashMap::new();
    let mut word = vec![];

    for group in order.chunk_by(|&i, &j| keys.cmp_at(i, j).is_eq()) {
        let mut count = 0;
        word.clear();
        let by_value = || group.chunk_by(|&i, &j| values.cmp_at(i, j).is_eq());
        for bucket in by_value() {
            for &i in bucket {
                ids[i] = count;
            }
            count += 1;
            for b in 0..values.w().div_ceil(64) {
                word.push(values.word(bucket[0], b));
            }
        }
        let (tag, off) = if let Some(&v) = cache.get(&word) {
            v
        } else {
            let tag = cache.len() + 1;
            let off = dst.len();
            cache.insert(word.clone(), (tag, off));
            dst.extend(by_value().map(|bucket| (bucket[0], tag)));
            (tag, off)
        };
        for &i in group {
            ids[i] += off;
        }
        dests[keys.word(group[0], 0) as usize] = tag;
    }

    let w = crate::relational_algebra::bits(cache.len());
    drop(cache);
    let classes = index(w, &dests);
    let tag = classes.row(id);
    let mut cols = msg.to_vec();
    cols.push(classes.row(key));
    let rows = cover(
        e,
        &r.map(&cols),
        Column::from_fn(w + values.w(), dst.len(), |j| {
            let (i, c) = dst[j];
            Bv::new(w, c).app(&values.get(i))
        }),
        index(crate::relational_algebra::bits(dst.len()), &ids).row(Tm::index(r.n())),
    )?;
    e.assert_pos(&rows, pos(&rows, live(tag)));
    Ok(Lists { tag, rows })
}

pub(super) fn live(t: Tm) -> Tm {
    t.eqb(Tm::zero(t.w())).not()
}

impl Image {
    /// Extremal value by destination.
    pub fn bound(&self, e: &mut Engine, value: Tm, max: bool) -> Step<Tm> {
        let d = &self.domain;
        let args = [pos(d, self.id), pos(d, value)];
        let data = data(e, d, &args);
        let (keys, values) = (&data[0], &data[1]);
        let mut arg: Vec<Option<usize>> = vec![None; self.dest.n()];
        for i in 0..d.n() {
            let k = keys.word(i, 0) as usize;
            if arg[k].is_none_or(|j| values.cmp_at(i, j).is_gt() == max) {
                arg[k] = Some(i);
            }
        }
        let tab =
            Table::intern(values.select(&arg.into_iter().map(Option::unwrap).collect::<Vec<_>>()));
        let bound = tab.row(args[0]);
        let t = if max { bound.ult(args[1]) } else { args[1].ult(bound) };
        let term = d.frame().expr(e.proof(), t.not());
        e.proof().check_at(d.n(), d.frame().i(), &[], term);
        Ok(tab.row(self.id))
    }
}
