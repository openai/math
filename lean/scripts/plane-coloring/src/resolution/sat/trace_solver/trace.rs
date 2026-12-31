use super::*;

// Internal tape logs the full proof, omitting hints for root units.
// We trim backwards then materialize an explicit ordinary RUP proof.
fn id(i: usize) -> Id {
    Id::try_from(i).unwrap()
}
#[derive(Default)]
pub struct Log {
    dead: Vec<Id>,
    tape: Vec<u32>,
    starts: Vec<usize>,
    next_input: Id,
    outputs: Vec<Id>,
    n_read: u64,
    n_learn: u64,
    n_use: u64,
}
const INPUT: u32 = 0;
const CONF: u32 = 1;
const BOTH: u32 = 2;
const GOAL: u32 = 3;
// Backwards trim. Keep tape for either materialization or replaying only
// the antecedent input clauses and requested outputs in a fresh search.
pub struct Core {
    log: Log,
    renamed: Vec<Id>,
    n: Id,
    used: Id,
    pub msg: String,
    pub score: u64,
}

impl Log {
    pub fn seek_input(&mut self, i: Id) {
        self.next_input = i;
    }
    fn push(&mut self, c: &[L], tag: u32, val: u32) -> Id {
        let a = id(self.starts.len());
        self.starts.push(self.tape.len());
        self.tape.extend([id(c.len()), tag, val]);
        self.tape.extend_from_slice(c);
        a
    }
    pub fn var(&mut self) {
        self.dead.extend([NONE, NONE]);
    }
    pub fn input(&mut self, c: &[L]) -> Id {
        self.n_read += c.len() as u64;
        self.next_input += 1;
        self.push(c, INPUT, self.next_input - 1)
    }
    pub fn unit(&mut self, a: Id, p: L) {
        let i = (p ^ 1) as usize;
        if self.dead[i] == NONE {
            self.dead[i] = self.push(&[p], CONF, a)
        }
    }
    pub fn prove(&mut self, c: &[L], steps: &[(Id, L)], end: End, index: impl Fn(Id) -> Id) -> Id {
        self.n_learn += 1;
        self.n_use += steps.len() as u64;
        let (tag, val) = match end {
            End::Conflict(i) => (CONF, index(i)),
            End::Both(p) => (BOTH, p),
            End::Goal(j) => (GOAL, id(j)),
        };
        let a = self.push(c, tag, val);
        self.tape.reserve(2 * steps.len());
        for &(i, p) in steps.iter().rev() {
            self.tape.extend([index(i), p]);
        }
        a
    }
    pub fn output(&mut self, a: Id, c: &[L]) {
        let b = self.push(c, CONF, a);
        self.outputs.push(b);
    }
    pub fn no_output(&mut self) {
        self.outputs.push(NONE);
    }
    fn get(&self, a: Id) -> (&[L], u32, u32, &[u32]) {
        let t = &self.tape[self.starts[a as usize]..self.starts[a as usize + 1]];
        let (c, steps) = t[3..].split_at(t[0] as usize);
        (c, t[1], t[2], steps)
    }
    fn replay(&self, a: Id, marks: &mut [Id], goals: &[(L, L)], mut hint: impl FnMut(Id, L)) {
        let (c, tag, val, steps) = self.get(a);
        if tag == INPUT {
            return;
        }
        for &l in c {
            marks[l as usize] = a;
        }
        fn require(g: &Log, l: L, a: Id, marks: &mut [Id], hint: &mut impl FnMut(Id, L)) {
            let i = l as usize;
            if marks[i] != a {
                let b = g.dead[i];
                assert!(b < a);
                hint(b, l ^ 1);
                marks[i] = a;
            }
        }
        for pair in steps.chunks_exact(2) {
            let (b, p) = (pair[0], pair[1]);
            for &l in self.get(b).0 {
                if l != p {
                    require(self, l, a, marks, &mut hint)
                }
            }
            hint(b, p);
            marks[(p ^ 1) as usize] = a;
        }
        let mut need = |l| require(self, l, a, marks, &mut hint);
        match tag {
            CONF => {
                for &l in self.get(val).0 {
                    need(l)
                }
            }
            BOTH => {
                need(val);
                need(val ^ 1)
            }
            GOAL => {
                let (h, w) = goals[val as usize];
                need(h ^ 1);
                need(w)
            }
            _ => unreachable!(),
        }
    }
    pub fn trim(mut self, globals: &[bool], goals: &[(L, L)]) -> Core {
        let n = id(self.starts.len());
        self.starts.push(self.tape.len());
        let mut renamed = vec![NONE; n as usize];
        let mut marks = vec![NONE; 2 * globals.len()];
        let mut used = 0;
        let mut queries = 0u64;
        let (mut inputs, mut learnt, mut hints, mut lits) = (0u64, 0u64, 0u64, 0u64);
        for &a in &self.outputs {
            if a != NONE {
                queries += 1;
                renamed[a as usize] = 0;
            }
        }
        for a in (0..n).rev() {
            if renamed[a as usize] != NONE {
                renamed[a as usize] = used;
                used += 1;
                let (c, tag, val, _) = self.get(a);
                let mut dep = |b| {
                    renamed[b as usize] = 0;
                    hints += 1;
                    lits += self.get(b).0.len() as u64;
                };
                if tag == INPUT {
                    inputs += c.len() as u64
                } else {
                    learnt += c.len() as u64
                }
                if tag == CONF {
                    dep(val)
                }
                self.replay(a, &mut marks, goals, |b, _| dep(b));
            }
        }
        let msg = format!(
            "{} {} {} {} {} {} {} {} {}",
            self.n_read, self.n_learn, self.n_use, queries, used, inputs, learnt, hints, lits
        );
        Core { log: self, renamed, n, used, msg, score: 4 * inputs + 2 * learnt + lits }
    }
}

impl Core {
    pub fn inputs(&self) -> impl Iterator<Item = (Id, &[L])> {
        (0..self.n).filter_map(|a| {
            if self.renamed[a as usize] == NONE {
                return None;
            }
            let (c, t, i, _) = self.log.get(a);
            (t == INPUT).then_some((i, c))
        })
    }
    pub fn outputs(&self) -> impl Iterator<Item = Option<&[L]>> {
        self.log.outputs.iter().map(|&a| (a != NONE).then(|| self.log.get(a).0))
    }
    pub fn save(self, globals: &[bool], goals: &[(L, L)]) {
        let Self { log, renamed, n, used, msg, .. } = self;
        let msg = format!("trace: {}\n", msg);
        io::stderr().write_all(msg.as_bytes()).unwrap();
        let Some(path) = std::env::var_os("SAT_TRACE") else { return };
        let file = std::fs::File::create_new(path).unwrap();
        let mut w = io::BufWriter::new(file);
        let mut put = |x: u32| w.write_all(&x.to_le_bytes()).unwrap();
        put(id(globals.len()));
        for &x in globals {
            put(x as u32);
        }
        put(id(goals.len()));
        for &(h, l) in goals {
            put(h);
            put(l);
        }
        put(used);
        let hide = |a: Id| used - 1 - renamed[a as usize];
        let mut tmp = vec![];
        let mut marks = vec![NONE; 2 * globals.len()];
        for a in 0..n {
            if renamed[a as usize] == NONE {
                continue;
            }
            let (c, tag, val, _) = log.get(a);
            put(id(c.len()));
            for &l in c {
                put(l)
            }
            put(tag);
            put(if tag == CONF { hide(val) } else { val });
            tmp.clear();
            log.replay(a, &mut marks, goals, |b, p| tmp.push((hide(b), p)));
            put(id(tmp.len()));
            for &(b, p) in &tmp {
                put(b);
                put(p);
            }
        }
        put(id(log.outputs.len()));
        for &a in &log.outputs {
            put(if a == NONE { a } else { hide(a) })
        }
        w.flush().unwrap();
    }
}
