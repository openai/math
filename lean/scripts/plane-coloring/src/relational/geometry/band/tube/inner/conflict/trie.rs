//! Subcube index. Follow literal-sorted trie; root id zero.

use super::*;

#[derive(Clone, Copy)]
struct Node {
    end: Id,
    edges: Scope, // possible next fields
}

const EMPTY: Node = Node { end: NONE, edges: 0 };

pub struct Trie {
    nodes: Vec<Node>,
    child: HashMap<u64, Id>,
}

impl Trie {
    pub fn new() -> Self {
        Self { nodes: vec![EMPTY], child: HashMap::new() }
    }

    pub fn entry(&mut self, cube: Cube, s: Scope) -> &mut Id {
        let mut at = 0;
        for i in bits(s as u64) {
            self.nodes[at as I].edges |= 1 << i;
            at = *self.child.entry(key(at, i, cube.field(i))).or_insert_with(|| {
                let n = id(self.nodes.len());
                self.nodes.push(EMPTY);
                n
            });
        }
        &mut self.nodes[at as I].end
    }

    pub fn visit(&self, at: Id, k: &Cube, s: Scope, f: &mut impl FnMut(I)) {
        let node = self.nodes[at as I];
        if node.end != NONE {
            f(node.end as I);
        }
        for i in bits((s & node.edges) as u64) {
            if let Some(&t) = self.child.get(&key(at, i, k.field(i))) {
                self.visit(t, k, s, f);
            }
        }
    }
}

fn key(at: Id, i: I, v: u32) -> u64 {
    (at as u64) << 32 | (v as u64) << 4 | i as u64
}
