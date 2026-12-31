//! Send clauses to a solver session and read its responses.

use crate::finite_model::{
    binary::{self, In, Out},
    formula::{Formula, Lit, Mark},
    metadata,
};
use std::{
    collections::HashMap,
    io::{BufReader, BufWriter},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};

#[derive(Clone, Default)]
pub struct Priority {
    pub sym: HashMap<u32, i32>,
    pub var: HashMap<Lit, i32>,
}

struct Solver {
    child: Child,
    write: BufWriter<ChildStdin>,
    read: BufReader<ChildStdout>,
    sent: Mark,
}

fn tail<T>(v: &[T], start: usize, from: usize) -> &[T] {
    &v[from.saturating_sub(start).min(v.len())..]
}

impl Solver {
    fn start(exe: &str, trace: Option<&str>) -> Self {
        let mut cmd = Command::new(exe);
        cmd.arg("solve");

        if let Some(t) = trace {
            cmd.env("SAT_TRACE", binary::trace(t));
        } else {
            cmd.env_remove("SAT_TRACE");
        }
        let mut child =
            cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("spawn solver");
        let write = BufWriter::new(child.stdin.take().unwrap());
        let read = BufReader::new(child.stdout.take().unwrap());
        Solver { child, write, read, sent: Mark::default() }
    }

    fn send(&mut self, f: &Formula, p: &Priority) {
        if f.mark == self.sent {
            return;
        }
        let s = self.sent;
        let w = &mut self.write;
        w.i32(1);
        w.i32((f.mark.vars - s.vars).try_into().unwrap());
        let mut i = s.vars as Lit;
        for b in f.blocks() {
            for v in tail(&b.vars, b.start.vars, s.vars) {
                i += 1;
                let priority = p.var.get(&i).or_else(|| p.sym.get(&v.app.id));
                w.i32(v.global as i32);
                w.i32(priority.copied().unwrap_or(-1));
            }
        }
        w.i32((f.mark.goals - s.goals).try_into().unwrap());
        for b in f.blocks() {
            for &[a, g] in tail(&b.goals, b.start.goals, s.goals) {
                w.i32(a);
                w.i32(g);
            }
        }
        w.i32((f.mark.words - s.words).try_into().unwrap());
        for b in f.blocks() {
            for &l in tail(&b.cnf, b.start.words, s.words) {
                w.i32(l);
            }
        }
        self.sent = f.mark;
    }

    fn solve(&mut self, a: &[Lit], opts: &[i32]) -> (u32, Vec<u8>) {
        let w = &mut self.write;
        w.i32(2);
        for v in [a, opts] {
            w.i32(v.len().try_into().unwrap());
            for &x in v {
                w.i32(x);
            }
        }
        w.sync();
        let status = self.read.u32();
        let n = self.read.us();
        (status, self.read.raw(n))
    }

    fn finish(mut self) -> Mark {
        self.write.i32(0);
        self.write.sync();
        drop(self.write);
        assert!(self.child.wait().unwrap().success(), "solver failed");
        self.sent
    }
}

pub struct Session {
    pub f: Formula,
    trace: Option<String>,
    priority: Priority,
    solver: Option<Solver>,
}

impl Session {
    pub fn open(f: Formula, trace: Option<String>) -> Self {
        Session { f, trace, priority: Priority::default(), solver: None }
    }

    pub fn priority(&mut self) -> &mut Priority {
        assert!(self.solver.is_none(), "priority update after first query");
        &mut self.priority
    }

    pub fn branch(&mut self, trace: Option<String>) -> Self {
        Session { f: self.f.branch(), trace, priority: self.priority.clone(), solver: None }
    }

    pub fn ask(&mut self, exe: &str, a: &[Lit], opts: &[i32]) -> (u32, Vec<u8>) {
        for &l in a {
            assert!(self.f.info(l).global, "non-global assumption: {l}");
        }
        assert!(self.trace.is_none() || !self.f.raw, "raw clauses in traced session");
        let solver = self.solver.get_or_insert_with(|| Solver::start(exe, self.trace.as_deref()));
        solver.send(&self.f, &self.priority);
        solver.solve(a, opts)
    }

    pub fn finish(self) {
        if let Some(solver) = self.solver {
            let sent = solver.finish();
            if let Some(path) = self.trace {
                metadata::write(&path, &self.f, sent);
            }
        }
    }
}
