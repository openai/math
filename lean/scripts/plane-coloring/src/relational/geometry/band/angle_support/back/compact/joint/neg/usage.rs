//! Guess which of the three bulk blockers a candidate actually
//! needs. In the proof, candidates may share a template when all
//! needed blockers match. More sharing if we drop unneeded ones.
//!
//! Use the same order here as in the proof: subtract blocked bits,
//! keep a blocker only if it fires.

use super::*;

pub(super) fn plan(input: &Rel, h: &Layout, bs: &[Blocker; S]) -> Column {
    let data = input.data();
    let cols = input.cols();
    let last = crate::relational_algebra::Program::new(&cols[..1], &[(h.last)(cols[0])])
        .eval(input.n(), &[&data[0]])
        .pop()
        .unwrap();
    let b = Tm::var(last.w(), 4);
    let pos = [cols[0], cols[1], cols[2], cols[3], b];
    let prog = crate::relational_algebra::Program::new(&pos, &[h.waiver(&cols, b)]);

    let mut out = vec![0usize; input.n()];
    let chunk = 1 << 17;
    for start in (0..input.n()).step_by(chunk) {
        let mut rows = vec![];
        let mut block = Column::new(b.w());
        for i in start..input.n().min(start + chunk) {
            for j in 0..=last.get(i).to_usize() {
                rows.push(i);
                block.push(&Bv::new(b.w(), j));
            }
        }
        let mut inputs: Vec<_> = data[..4].iter().map(|c| c.select(&rows)).collect();
        inputs.push(block);
        let words = prog.eval(rows.len(), &inputs.iter().collect::<Vec<_>>()).pop().unwrap();
        let mut words: Vec<_> = (0..rows.len()).map(|j| words.word(j, 0)).collect();
        let block = &inputs[4];

        for (k, ban) in bs.iter().enumerate() {
            // Compute blockers only for bits needed at this key.
            let mut keys = [&data[0], &data[4 + k], block].map(|c| Column::new(c.w()));
            let mut ptr = vec![None; rows.len()];
            let mut masks = vec![];
            let mut dict = HashMap::new();

            for (j, &i) in rows.iter().enumerate() {
                if words[j] == 0 {
                    continue;
                }
                let page = data[0].get(i);
                let key = data[4 + k].get(i);
                let b = block.get(j);
                let id = *dict.entry([page, key, b]).or_insert_with_key(|values| {
                    let id = masks.len();
                    for (c, v) in keys.iter_mut().zip(values) {
                        c.push(v);
                    }
                    masks.push(0);
                    id
                });
                masks[id] |= words[j];
                ptr[j] = Some(id);
            }
            let key = Tm::var(keys[1].w(), 1);
            let label = Tm::var(b.w(), 2).app(Tm::var(6, 3));
            let test = ban.at(key, (h.decode)(cols[0], label));
            subtract::failures(&keys, &mut masks, test);

            for (j, &i) in rows.iter().enumerate() {
                let Some(id) = ptr[j] else {
                    continue;
                };
                if words[j] & masks[id] != 0 {
                    out[i] |= 1 << k;
                    words[j] &= !masks[id];
                }
            }
        }
    }
    Column::from_fn(S, input.n(), |i| Bv::new(S, out[i]))
}
