//! Binary bridge to the Python client.

use crate::finite_model::{
    binary::{In, Out},
    formula::{Domain, Formula, Set},
    num::Num,
    schema::{Layout, Schema},
    solver::Session,
};
use std::{collections::HashMap, io};

fn path(r: &mut impl In) -> Option<String> {
    let n = r.us();
    if n == 0 { None } else { Some(String::from_utf8(r.raw(n)).expect("trace stem encoding")) }
}

fn number(r: &mut impl In, w: usize) -> Num {
    // Little-endian ceil(w/8) bytes.
    let mut limb = || u64::from_le_bytes(r.arr());
    let mut v: Vec<_> = (0..w / 64).map(|_| limb()).collect();
    if w % 64 != 0 {
        let mut tail = [0; 8];
        r.read_exact(&mut tail[..(w % 64).div_ceil(8)]).unwrap();
        v.push(u64::from_le_bytes(tail));
    }
    let n = Num::from_vec(v);
    assert!(n.bits() <= w);
    n
}

fn domains(r: &mut impl In, layout: &Layout) -> Vec<Domain> {
    let mut ds = vec![];
    let mut i = 0;
    while i < layout.widths.len() {
        let stop = i + r.us();
        assert!(stop > i);
        let width = layout.widths[i..stop].iter().sum();
        let set = match r.u32() {
            0 => Set::Range(Num::ZERO, Num::pow2(width)),
            1 => Set::Range(number(r, width), number(r, width).succ()),
            2 => Set::List((0..r.us()).map(|_| number(r, width)).collect()),
            _ => panic!("bad domain kind"),
        };
        ds.push(Domain { width, set });
        i = stop;
    }
    ds
}

fn list(r: &mut impl In) -> Vec<i32> {
    (0..r.us()).map(|_| r.i32()).collect()
}

fn send(w: &mut impl Out, v: &[i32]) {
    w.us(v.len());
    for &x in v {
        w.i32(x);
    }
}

pub fn run(s: &Schema, exe: &str) {
    let mut sessions = HashMap::new();
    let mut ev = s.eval();
    let mut r = io::stdin().lock();
    let mut w = io::BufWriter::new(io::stdout().lock());
    w.u32(1); // version
    w.sync();
    loop {
        let tag = r.u32();
        if tag == 0 {
            assert!(sessions.is_empty());
            return;
        }
        let id = r.u32();
        match tag {
            1 => {
                let lot = r.u32();
                let session = Session::open(Formula::new(s, &mut ev, lot), path(&mut r));
                assert!(sessions.insert(id, session).is_none());
            }
            2 => {
                let new = sessions.get_mut(&r.u32()).unwrap().branch(path(&mut r));
                assert!(sessions.insert(id, new).is_none());
            }
            3 => {
                sessions.remove(&id).unwrap().finish();
                w.u32(0);
                w.sync();
            }
            4 => {
                // Query keys rows id..id+n.
                for i in 0..r.u32() {
                    let (lot, ix) = ev.query_key(s, id + i).unwrap_or((0, u32::MAX));
                    w.u32(lot);
                    w.u32(ix);
                }
                w.sync();
            }
            _ => {
                let session = sessions.get_mut(&id).unwrap();
                match tag {
                    10 => {
                        let rule = r.us();
                        let ix = match r.u32() {
                            u32::MAX => None,
                            i => Some(i),
                        };
                        let ds = domains(&mut r, &s.rules[rule].params);
                        session.f.add(s, &mut ev, rule, &ds, ix);
                    }
                    11 => {
                        let sym = r.us();
                        let ds = domains(&mut r, &s.syms[sym].params);
                        send(&mut w, &session.f.vars(s, &mut ev, sym, &ds));
                        w.sync();
                    }
                    12 => {
                        session.priority().sym.insert(r.u32(), r.i32());
                    }
                    13 => {
                        let priority = session.priority();
                        let p = r.i32();
                        for l in list(&mut r) {
                            priority.var.insert(l.abs(), p);
                        }
                    }

                    15 => {
                        let m = session.f.mark;
                        w.us(m.vars);
                        w.us(m.clauses);
                        w.us(m.words - m.clauses);
                        w.us(m.goals);
                        w.u32(session.f.active.lo);
                        w.u32(session.f.active.hi);
                        w.sync();
                    }
                    16 => {
                        match session.f.assumptions(s, &mut ev, r.u32()) {
                            None => w.u32(u32::MAX),
                            Some(a) => send(&mut w, &a),
                        }
                        w.sync();
                    }
                    17 => {
                        let (b, v) = session.ask(exe, &list(&mut r), &list(&mut r));
                        w.us(session.f.mark.vars);
                        w.u32(b);
                        w.us(v.len());
                        w.raw(&v);
                        w.sync();
                    }
                    18 => {
                        let v = session.f.info(r.i32());
                        w.u32(v.global as u32);
                        w.u32(v.app.id);
                        w.us(v.app.arg.slice().len());
                        for &x in v.app.arg.slice() {
                            w.raw(&x.to_le_bytes());
                        }
                        w.sync();
                    }

                    _ => panic!("IPC tag {tag}"),
                }
            }
        }
    }
}
