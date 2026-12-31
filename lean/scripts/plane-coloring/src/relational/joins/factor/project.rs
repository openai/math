//! Deduplication and factoring.

use super::*;

fn ids(w: usize, is: &[usize]) -> Column {
    Column::from_fn(w, is.len(), |i| Bv::new(w, is[i]))
}

/// Sorted quotient. Representatives and map to dense ids.
fn quotient(xs: &Column) -> (Vec<usize>, Vec<usize>) {
    let mut reps = vec![];
    let mut index = vec![0; xs.len()];
    for i in xs.argsort() {
        if reps.last().is_none_or(|&j| xs.cmp_at(i, j).is_ne()) {
            reps.push(i);
        }
        index[i] = reps.len() - 1;
    }
    (reps, index)
}

/// Compute equivalence class of key by set of possible payloads.
fn group(keys: &Column, payload: &Column, mut emit: impl FnMut(&[usize], usize)) -> usize {
    let mut order = payload.argsort();
    keys.sort(&mut order);
    let mut cache = crate::relational_algebra::DHashMap::default();

    let stride = payload.w().div_ceil(64);
    let mut list = Vec::new();
    for block in order.chunk_by(|&i, &j| keys.cmp_at(i, j).is_eq()) {
        list.clear();
        if stride != 0 {
            let mut last = None;
            for &i in block {
                if last.is_none_or(|j| payload.cmp_at(i, j).is_ne()) {
                    last = Some(i);
                    for w in 0..stride {
                        list.push(payload.word(i, w));
                    }
                }
            }
        }
        let id = match cache.get(&list) {
            Some(&id) => id,
            None => {
                let id = cache.len();
                cache.insert(list.clone(), id);
                id
            }
        };
        emit(block, id);
    }
    cache.len()
}

/// Map + columns for a distinct projection.
fn projection(next: Column, index: &[usize], terms: &[Tm]) -> (Vec<Tm>, Tm) {
    let n = next.len();
    let (tuple, map) = if n == 1 {
        (Tm::lit(next.get(0)), Tm::zero(1))
    } else {
        (
            Table::intern(next).row(Tm::index(n)),
            Table::intern(ids(bits(n), index)).row(Tm::index(index.len())),
        )
    };
    (unpack(tuple, terms), map)
}

fn unpack(tuple: Tm, terms: &[Tm]) -> Vec<Tm> {
    let mut bit = 0;
    terms
        .iter()
        .map(|t| {
            let x = if t.w() == tuple.w() { tuple } else { tuple.extract(bit, t.w()) };
            bit += t.w();
            x
        })
        .collect()
}

impl Engine {
    /// Select columns (as [Engine::select]) and deduplicate.
    #[track_caller]
    pub fn distinct(&mut self, r: &Rel, ts: &[Tm]) -> Step<Rel> {
        let s = self.select(r, ts)?;
        self.dedup(&s)
    }

    /// Deduplicate rows by values in current columns.
    pub fn dedup(&mut self, r: &Rel) -> Step<Rel> {
        self.unique(r, false)
    }

    /// Deduplicate rows; sort on packed columns (last column high).
    pub fn sort_unique(&mut self, r: &Rel) -> Step<Rel> {
        self.unique(r, true)
    }

    fn unique(&mut self, r: &Rel, sorted: bool) -> Step<Rel> {
        if r.n() <= 1 {
            return Ok(r.clone());
        }
        let col = frame::rows(r.n(), &[Tm::pack(r.frame.cols())]).pop().unwrap();
        let (reps, index) = quotient(&col);
        let n = reps.len();

        if n == r.n() && (!sorted || reps.iter().copied().eq(0..n)) {
            return Ok(r.clone());
        }
        let (cols, map) = projection(col.select(&reps), &index, &r.terms);
        self.cover(r, n, cols, map)
    }

    /// Manually specified containing relation, via unary map on indices.
    /// Requires valid map and equal column values (map preserves *all*
    /// columns, not just those needed by downstream reasoning). Use e.g.
    /// with an explicit projection first.
    pub fn cover(&mut self, r: &Rel, n: usize, cols: Vec<Tm>, map: Tm) -> Step<Rel> {
        let frame = self.cover_with(r, n, cols, map, |_, x, y| x.eqb(y));
        self.rel(frame, r.terms.clone())
    }

    fn cover_with(
        &mut self,
        r: &Rel,
        n: usize,
        cols: Vec<Tm>,
        map: Tm,
        check: impl Fn(usize, Tm, Tm) -> Tm,
    ) -> Frame {
        assert_eq!(cols.len(), r.terms.len());
        let old = r.frame.optimize(&mut self.proof, r.frame.cols());
        let mut checks = vec![map.below(n)];
        for (i, (&x, y)) in cols.iter().zip(old).enumerate() {
            checks.push(check(i, x.at(map), y));
        }
        self.proof.check_at(r.n(), r.frame.i(), &[], Tm::all(&checks));
        Frame::new(n, map.at(r.frame.i()), cols)
    }
}

impl Engine {
    /// Project to keys plus one rank column, minimized within each key.
    /// Returns fresh term lower (marked opaque) for that final column,
    /// and records `rank.ult(lower).not()`.
    /// For example, one can now join and filter at this lower bound.
    #[track_caller]
    pub fn min_rank(&mut self, r: &Rel, rank: Tm, keys: &[Tm]) -> Step<(Tm, Rel)> {
        let mut terms = keys.to_vec();
        terms.push(rank);
        let r = self.select(r, &terms)?;

        let (rank_col, key_cols) = r.frame.cols().split_last().unwrap();
        let rows = frame::rows(r.n(), &[Tm::pack(key_cols), *rank_col]);
        let values = &rows[1];
        let (mut reps, index) = quotient(&rows[0]);
        for (i, &j) in index.iter().enumerate() {
            if values.cmp_at(i, reps[j]).is_lt() {
                reps[j] = i;
            }
        }

        let n = reps.len();

        let (mut cols, map) = projection(rows[0].select(&reps), &index, keys);
        let table = Table::lit(values.select(&reps));
        cols.push(table.row(Tm::index(n)));
        let frame = self.cover_with(&r, n, cols, map, |i, x, y| {
            if i == keys.len() { y.ult(x).not() } else { x.eqb(y) }
        });
        let lower = table.row(frame.i());
        self.record(rank.ult(lower).not())?;
        self.hide(lower);
        terms[keys.len()] = lower;
        Ok((lower, self.rel(frame, terms)?))
    }
}

impl Engine {
    /// Append arbitrary column. Fresh term uses cursor and is opaque to
    /// cone inference.
    pub fn decorate(&mut self, r: &Rel, data: Column) -> (Tm, Rel) {
        assert_eq!(r.n(), data.len());
        let table = Table::lit(data);
        let t = table.row(r.frame.i());
        self.hide(t);
        let mut terms = r.terms.clone();
        let mut cols = r.frame.cols().to_vec();
        terms.push(t);
        cols.push(table.row(Tm::index(r.n())));
        (t, Rel { terms, frame: r.frame.with(cols) })
    }
}

impl Engine {
    /// Allocate dense ids for values of `keys` (as [Engine::select]).
    /// Returns (id term, original with id, sorted distinct keys with id).
    /// Both relations add the id column at end. Id term is fresh and
    /// opaque to inference (so not recoverable just from the keys).
    /// Row order for distinct keys (and hence id values) by packing,
    /// last key high.
    #[track_caller]
    pub fn index_keys(&mut self, r: &Rel, keys: &[Tm]) -> Step<(Tm, Rel, Rel)> {
        let k = self.select(r, keys)?;
        let col = frame::rows(r.n(), &[Tm::pack(k.frame.cols())]).pop().unwrap();
        let (reps, index) = quotient(&col);
        let n = reps.len();

        let (t, left) = self.decorate(r, ids(bits(n), &index));

        let map = *left.frame.cols().last().unwrap();
        let tuple = Table::intern(col.select(&reps)).row(Tm::index(n));
        let mut right = self.cover(&k, n, unpack(tuple, keys), map)?;
        // Add the id column: cursor on right is id term itself.
        right.terms.push(t);
        let mut cols = right.frame.cols().to_vec();
        cols.push(Tm::index(n));
        right.frame = right.frame.with(cols);

        Ok((t, left, right))
    }

    /// Factor a relation whose keys are dense IDs in `[0,n)`, as produced by
    /// [Engine::index_keys].
    ///
    /// The result consists of a class term, the number of classes `m`, and a
    /// relation with columns `[payload..., class]` sorted with the class column
    /// high. The term takes values in `[0,m)` on present keys and `m` on
    /// missing keys.
    #[track_caller]
    pub fn split_index(
        &mut self,
        r: &Rel,
        id: Tm,
        n: usize,
        payload: &[Tm],
    ) -> Step<(Tm, usize, Rel)> {
        let mut ts = payload.to_vec();
        ts.push(id);
        let r = self.select(r, &ts)?;
        let (&k, v) = r.frame.cols().split_last().unwrap();
        let rows = frame::rows(r.n(), &[k, Tm::pack(v)]);
        let mut cl = vec![n; n];
        let m = group(&rows[0], &rows[1], |block, c| {
            cl[rows[0].get(block[0]).to_usize()] = c;
        });
        for c in &mut cl {
            *c = (*c).min(m);
        }

        let table = Table::lit(ids(bits(m), &cl));
        let mut pos = r.cols();
        let p = pos.last_mut().unwrap();
        *p = table.row(*p);
        let out = self.sort_unique(&r.map(&pos))?;
        self.assert_pos(&out, out.pos(payload.len()).below(m));
        Ok((table.row(id), m, out))
    }
}
