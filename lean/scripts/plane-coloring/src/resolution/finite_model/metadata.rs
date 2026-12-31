//! Scan solver trace after trimming, recording additional grounding
//! metadata. Output cores with key ranges for matching to query rows.

use crate::finite_model::{
    binary::{self, In, Out},
    formula::{Formula, Lit, Mark, Reason},
    schema::{ALL, App, Interval},
};
use std::io::Seek;

const NONE: u32 = u32::MAX;

pub struct SessionMeta {
    pub lot: u32,
    pub num_vars: usize,
    pub vars: Vec<(u32, App, bool)>, // sparse; application, global
    pub inputs: Vec<(u32, Reason)>,  // sparse
    pub goals: Vec<Reason>,
    pub outputs: Vec<Option<Core>>,
}

pub struct Core {
    pub range: Interval, // ix coverage
    pub lits: Vec<u32>,  // trace literal numbering
}

const MAGIC: u32 = 0x4d000002;
const LEGACY: u32 = 0x4d000001;

pub fn app(w: &mut impl Out, a: &App) {
    w.varint(a.id as u64);
    w.num(&a.arg);
}

fn interval(w: &mut impl Out, i: Interval) {
    w.u32(i.lo);
    w.u32(i.hi);
}

fn reason(w: &mut impl Out, why: &Reason) {
    app(w, &why.rule);
    interval(w, why.range);
}

// Trace reader pass: dependency intervals of clauses; remember clause file
// offsets to later retrieve output literals. Count positions in words.
pub fn write(stem: &str, f: &Formula, sent: Mark) {
    let mut r = binary::open(&binary::trace(stem));
    let mut w = binary::create(&binary::meta(stem));
    w.u32(MAGIC);
    w.u32(f.lot);

    assert_eq!(r.us(), sent.vars);
    w.us(sent.vars);
    for i in 0..sent.vars {
        let v = f.info((i + 1) as Lit);
        assert_eq!(r.u32(), v.global as u32);
    }
    let mut vars = vec![false; sent.vars];
    assert_eq!(r.us(), sent.goals);
    for _ in 0..sent.goals {
        vars[r.us() / 2] = true;
        vars[r.us() / 2] = true;
    }

    let mut used = vec![false; sent.clauses];
    let count = r.us();
    let mut pos = (3 + sent.vars + 2 * sent.goals) as u64;
    let mut rows: Vec<(u64, Interval)> = Vec::with_capacity(count);
    for _ in 0..count {
        let len = r.u32();
        for _ in 0..len {
            vars[r.us() / 2] = true;
        }
        let (tag, v) = (r.u32(), r.us());
        let mut range = match tag {
            0 => {
                used[v] = true;
                f.reason(v).range
            }
            1 => rows[v].1,
            2 => {
                vars[v / 2] = true;
                ALL
            }
            3 => f.goal_reason(v).range,
            _ => panic!("trace tag {tag}"),
        };
        let n = r.u32();
        for _ in 0..n {
            range = range.cap(rows[r.us()].1);
            vars[r.us() / 2] = true;
        }
        rows.push((pos, range));
        pos += 4 + len as u64 + 2 * n as u64;
    }

    w.us(vars.iter().filter(|&&u| u).count());
    for (i, u) in vars.into_iter().enumerate() {
        if u {
            let v = f.info((i + 1) as Lit);
            w.us(i);
            app(&mut w, &v.app);
            w.raw(&[v.global as u8]);
        }
    }

    w.us(used.iter().filter(|&&u| u).count());
    for (i, u) in used.into_iter().enumerate() {
        if u {
            w.us(i);
            reason(&mut w, f.reason(i));
        }
    }
    w.us(sent.goals);
    for i in 0..sent.goals {
        reason(&mut w, f.goal_reason(i));
    }

    let n = r.us();
    let ids: Vec<_> = (0..n).map(|_| r.u32()).collect();
    pos += 1 + n as u64;
    assert_eq!(r.stream_position().unwrap(), 4 * pos);
    w.us(n);
    for id in ids {
        if id == NONE {
            w.u32(NONE);
            continue;
        }
        let (target, range) = rows[id as usize];
        r.seek_relative(4 * (target as i64 - pos as i64)).unwrap();
        let len = r.u32();
        w.u32(len);
        interval(&mut w, range);
        for _ in 0..len {
            w.u32(r.u32());
        }
        pos = target + 1 + len as u64;
    }
    w.sync();
}

pub fn read_app(r: &mut impl In) -> App {
    App { id: r.varint() as u32, arg: r.num() }
}
fn read_interval(r: &mut impl In) -> Interval {
    Interval { lo: r.u32(), hi: r.u32() }
}
fn read_reason(r: &mut impl In) -> Reason {
    Reason { rule: read_app(r), range: read_interval(r) }
}

pub fn read(stem: &str) -> SessionMeta {
    let mut r = binary::open(&binary::meta(stem));
    let format = r.u32();
    assert!(matches!(format, MAGIC | LEGACY));
    let lot = r.u32();
    let num_vars = r.us();
    let n = if format == LEGACY { num_vars } else { r.us() };
    SessionMeta {
        lot,
        num_vars,
        vars: (0..n)
            .map(|i| {
                let j = if format == LEGACY { i as u32 } else { r.u32() };
                (j, read_app(&mut r), r.arr::<1>()[0] != 0)
            })
            .collect(),
        inputs: (0..r.us()).map(|_| (r.u32(), read_reason(&mut r))).collect(),
        goals: (0..r.us()).map(|_| read_reason(&mut r)).collect(),
        outputs: (0..r.us())
            .map(|_| {
                let len = r.u32();
                if len == NONE {
                    None
                } else {
                    Some(Core {
                        range: read_interval(&mut r),
                        lits: (0..len).map(|_| r.u32()).collect(),
                    })
                }
            })
            .collect(),
    }
}
