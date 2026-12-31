//! DAG representation and input (optimized proof) reader.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, Read};

pub type Id = u32;
pub type Lit = u32;

pub fn word(n: usize) -> u32 {
    n.try_into().unwrap()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Input,
    Goal,
    Taut,
    Learned,
    Output, // learned by a trivial RUP copy for the interface query row
}

impl Kind {
    pub fn input(self) -> bool {
        matches!(self, Self::Input | Self::Goal)
    }
}

#[derive(Clone, Copy)]
pub struct Clause {
    pub lo: u32,
    pub hi: u32,
    pub kind: Kind,
    pub user: u32, // input or output user ID
    l0: u32,
    l1: u32,
    r0: u32,
    r1: u32,
}

/// Last reason is conflict (literal ignored). Other reasons are hints,
/// literal is pivot (the one proven true).
pub type Reason = (Id, Lit);

/// Clauses in topological order. Nonempty RUP proofs exactly on Learned
/// and Output clauses. Outputs at end in increasing user ID order.
#[derive(Default)]
pub struct Proof {
    clauses: Vec<Clause>,
    literals: Vec<Lit>,
    reasons: Vec<Reason>,
}

impl Proof {
    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    pub fn ids(&self) -> std::ops::Range<Id> {
        0..word(self.len())
    }

    pub fn clause(&self, i: Id) -> &Clause {
        &self.clauses[i as usize]
    }

    pub fn kind(&self, i: Id) -> Kind {
        self.clause(i).kind
    }

    pub fn lits(&self, i: Id) -> &[Lit] {
        let cl = self.clause(i);
        &self.literals[cl.l0 as usize..cl.l1 as usize]
    }

    pub fn reasons(&self, i: Id) -> &[Reason] {
        let cl = self.clause(i);
        &self.reasons[cl.r0 as usize..cl.r1 as usize]
    }

    pub fn rows(&self, i: Id) -> usize {
        let cl = self.clause(i);
        (cl.l1 - cl.l0).max(1) as usize
    }

    pub fn cells(&self, i: Id) -> usize {
        let mut n = self.rows(i);
        for &(j, _) in self.reasons(i) {
            n += self.rows(j);
        }
        n
    }

    fn push(
        &mut self,
        kind: Kind,
        user: u32,
        lo: u32,
        hi: u32,
        lits: &[Lit],
        reasons: &[Reason],
    ) -> Id {
        let i = word(self.len());
        let l0 = word(self.literals.len());
        self.literals.extend_from_slice(lits);
        let l1 = word(self.literals.len());
        let r0 = word(self.reasons.len());
        self.reasons.extend_from_slice(reasons);
        let r1 = word(self.reasons.len());
        self.clauses.push(Clause { lo, hi, kind, user, l0, l1, r0, r1 });
        i
    }

    fn learn(&mut self, kind: Kind, user: u32, lits: &[Lit], reasons: &[Reason]) -> Id {
        let mut lo = 0;
        let mut hi = u32::MAX;
        for &(j, _) in reasons {
            let cl = self.clause(j);
            lo = lo.max(cl.lo);
            hi = hi.min(cl.hi);
        }
        assert!(lo <= hi);
        self.push(kind, user, lo, hi, lits, reasons)
    }
}

struct Reader(BufReader<File>);

impl Reader {
    fn nat(&mut self) -> u32 {
        let mut buf = [0; 4];
        self.0.read_exact(&mut buf).unwrap();
        u32::from_le_bytes(buf)
    }

    fn end(mut self) {
        assert_eq!(self.0.read(&mut [0]).unwrap(), 0, "expected EOF");
    }
}

fn normalize(lits: &mut Vec<Lit>) {
    lits.sort_unstable();
    lits.dedup();
}

/// May combine inputs of multiple optimized files in one schedule.
/// Drop redundant inputs with same goal bit, key interval, and
/// literals (normalized for ordinary inputs); interface keeps first one's user ID and
/// literal order including duplicates. For ordinary inputs with
/// duplicates, add a deduction of the normalized clause, since
/// the certificate expects a pivot literal to be a unique position.
/// Goal clauses are never used for pivots.
type Inputs = HashMap<(bool, u32, u32, Box<[Lit]>), Id>;

fn append(p: &mut Proof, reader: &mut Reader, inputs: &mut Inputs, queries: &mut Vec<(u32, Id)>) {
    let mut lits = vec![];
    let mut key = vec![];
    let mut reasons = vec![];
    let mut map = vec![];
    for _ in 0..reader.nat() {
        lits.clear();
        for _ in 0..reader.nat() {
            lits.push(reader.nat());
        }
        let tag = reader.nat();
        let i = match tag {
            0 | 1 => {
                let goal = tag == 1;
                let user = reader.nat();
                let lo = reader.nat();
                let hi = reader.nat();
                key.clone_from(&lits);
                if !goal {
                    normalize(&mut key);
                }
                let k = (goal, lo, hi, key.as_slice().into());
                *inputs.entry(k).or_insert_with(|| {
                    let kind = if goal { Kind::Goal } else { Kind::Input };
                    let i = p.push(kind, user, lo, hi, &lits, &[]);
                    if !goal && key.len() < lits.len() {
                        p.learn(Kind::Learned, 0, &key, &[(i, 0)])
                    } else {
                        i
                    }
                })
            }
            2 => {
                assert!(lits.len() == 2 && lits[0] ^ 1 == lits[1]);
                p.push(Kind::Taut, 0, 0, u32::MAX, &lits, &[])
            }
            3 => {
                reasons.clear();
                for _ in 0..reader.nat() {
                    let j = map[reader.nat() as usize];
                    reasons.push((j, reader.nat()));
                }
                reasons.push((map[reader.nat() as usize], 0));
                normalize(&mut lits);
                p.learn(Kind::Learned, 0, &lits, &reasons)
            }
            _ => panic!("invalid tag {tag}"),
        };
        map.push(i);
    }
    for _ in 0..reader.nat() {
        queries.push((reader.nat(), map[reader.nat() as usize]));
    }
}

pub fn load(paths: &[String]) -> Proof {
    let mut p = Proof::default();
    let mut inputs = Inputs::new();
    let mut queries = vec![];
    for path in paths {
        let mut r = Reader(BufReader::new(File::open(path).unwrap()));
        append(&mut p, &mut r, &mut inputs, &mut queries);
        r.end();
    }
    drop(inputs);
    queries.sort_unstable();
    assert!(queries.windows(2).all(|w| w[0].0 != w[1].0), "duplicate query ID");
    let mut lits = vec![];
    for (user, i) in queries {
        assert!(p.kind(i) != Kind::Goal);
        lits.clear();
        lits.extend_from_slice(p.lits(i));
        p.learn(Kind::Output, user, &lits, &[(i, 0)]);
    }
    p
}
