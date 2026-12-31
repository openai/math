//! Traverse the sixfold case-split tree.

use crate::sixfold::{Mark, Raw};
use std::collections::BTreeMap;

pub type Edge = (Raw, Raw);
pub type Script = Vec<(Mark, Plan)>;

pub struct Plan {
    pub reg: Vec<Raw>,
    pub action: Action,
}

pub enum Action {
    Dead,
    Split(Mark, Box<Plan>, Box<Plan>),
    Solve(Case),
}

pub enum Cut {
    Block(Vec<Raw>),
    Zone(Vec<Raw>),
}

pub struct Case {
    pub cuts: Vec<Cut>,
    pub jump: Option<Jump>,
}

pub struct Jump {
    pub edges: Vec<Edge>,
    pub wins: Vec<(Edge, Tail)>,
}

pub struct Tail {
    pub order: Vec<Raw>,
    pub again: BTreeMap<Edge, Tail>,
}

struct Parser<'a>(Vec<(&'a str, Vec<u64>)>);

pub fn parse(s: &str) -> Script {
    let mut p = Parser(vec![]);
    for line in s.lines().rev() {
        let mut parts = line.split_whitespace();
        if let Some(name) = parts.next() {
            let data = parts.map(|x| u64::from_str_radix(x, 16).unwrap()).collect();
            p.0.push((name, data));
        }
    }

    let mut script = vec![];
    while !p.0.is_empty() {
        let [pos]: [u64; 1] = p.take("graph").try_into().unwrap();
        script.push((pos, p.plan()));
    }
    script
}

impl Parser<'_> {
    fn peek(&self) -> &str {
        self.0.last().unwrap().0
    }

    fn take(&mut self, name: &str) -> Vec<u64> {
        assert_eq!(self.peek(), name);
        self.0.pop().unwrap().1
    }

    fn words(&mut self, name: &str) -> Vec<Raw> {
        self.take(name).into_iter().map(Raw).collect()
    }

    fn eat(&mut self, name: &str) {
        assert!(self.take(name).is_empty());
    }

    fn plan(&mut self) -> Plan {
        let reg = self.words("reg");
        let action = match self.peek() {
            "dead" => {
                self.eat("dead");
                Action::Dead
            }
            "split" => {
                let [m]: [u64; 1] = self.take("split").try_into().unwrap();
                Action::Split(m, Box::new(self.plan()), Box::new(self.plan()))
            }
            _ => Action::Solve(self.case()),
        };
        Plan { reg, action }
    }

    fn case(&mut self) -> Case {
        self.eat("cuts");
        let mut cuts = vec![];
        loop {
            match self.peek() {
                "block" => cuts.push(Cut::Block(self.words("block"))),
                "zone" => cuts.push(Cut::Zone(self.words("zone"))),
                _ => break,
            }
        }
        let jump = (self.peek() == "jump").then(|| self.jump());
        self.eat("done");
        Case { cuts, jump }
    }

    fn jump(&mut self) -> Jump {
        self.eat("jump");
        let mut edges = vec![];
        while self.peek() == "row" {
            let row = self.words("row");
            for &q in &row[1..] {
                edges.push((row[0], q));
            }
        }
        let mut wins = vec![];
        while self.peek() == "win" {
            let [x, y]: [Raw; 2] = self.words("win").try_into().unwrap();
            wins.push(((x, y), self.tail()));
        }
        Jump { edges, wins }
    }

    fn tail(&mut self) -> Tail {
        let order = self.words("tail");
        let mut again = BTreeMap::new();
        while self.peek() == "again" {
            let [x, y]: [Raw; 2] = self.words("again").try_into().unwrap();
            again.insert((x, y), self.tail());
        }
        self.eat("end");
        Tail { order, again }
    }
}
