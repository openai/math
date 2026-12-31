//! Translate the SAT proof interface into packed literal and index tables.

use crate::finite_model::{
    binary::{self, In, Out, Pack},
    schema::Interval,
};

pub struct Row {
    pub id: u32,
    pub range: Interval,
    pub goal: bool,
    pub lits: Vec<u32>,
}

pub fn read_row(r: &mut impl In) -> Row {
    Row {
        id: r.u32(),
        range: Interval { lo: r.u32(), hi: r.u32() },
        goal: r.u32() != 0,
        lits: (0..r.us()).map(|_| r.u32()).collect(),
    }
}

fn table(r: &mut impl In, side: &mut impl In, w: &mut impl Out) {
    let mut remaining = r.us();
    let chunks = side.us();
    assert_ne!(chunks, 0);
    w.us(chunks);

    let mut start = 0u32;
    for _ in 0..chunks {
        let n = side.us();
        remaining = remaining.checked_sub(n).unwrap();
        let mut rows = Pack::new(n, 129);
        let mut lits = Vec::new();
        for i in 0..n {
            let t = read_row(r);
            let _reason = t.id;
            let len = t.lits.len() as u32;
            rows.put(i, 0, t.range.lo);
            rows.put(i, 32, t.range.hi);
            rows.put(i, 64, start);
            rows.put(i, 96, len);
            rows.put(i, 128, t.goal as u32);
            if len == 0 {
                lits.push(0);
            }
            lits.extend(t.lits);
            start = start.checked_add(len.max(1)).unwrap();
        }
        rows.finish(w);

        let mut pack = Pack::new(lits.len(), 32);
        for (i, l) in lits.into_iter().enumerate() {
            pack.put(i, 0, l);
        }
        pack.finish(w);
    }
    assert_eq!(remaining, 0);
}

pub fn tables(interface: &str, chunks: &str, out: &str) {
    let mut r = binary::open(interface);
    let mut side = binary::open(chunks);
    let mut w = binary::create(out);
    table(&mut r, &mut side, &mut w);
    table(&mut r, &mut side, &mut w);
    w.sync();
}
