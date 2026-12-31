//! Same lap test as joint_reachability, optimized for reuse with varying columns
//! and subsets but fixed adjacency (up to restricting rows). Still only
//! for this solver / these finite instances, and untrusted.
//!
//! The Grid factors each group’s bipartite adjacency guard into
//! rectangles, sharing subexpressions. After pruning the circuit at a
//! lane subset, bitsets evaluate all edge guards for a batch of anchors
//! at once, as in Graph. For phase-compatible inputs the off-seam flood
//! can be done by carrying a forward reach set through cells in slot
//! order; no backward search necessary.

use super::*;

/// OR gate with end cursor (inputs in bank-input arena).
/// Bank rows: singleton inputs first, then gate outputs.
#[derive(Default)]
struct Bank {
    inputs: Vec<usize>,
    gates: Vec<usize>,
}

/// One rectangle guarding an edge (bank signals x and y).
/// dst: doubled destination for EQ/POST. Clear low bit for PRE.
#[derive(Clone, Copy)]
struct Gate {
    x: usize,
    y: usize,
    dst: usize,
}

#[derive(Default)]
struct Batch {
    arcs: Vec<Gate>,
    sources: Vec<(usize, usize)>, // end cursor, source
}

impl Batch {
    fn add(&mut self, src: usize, g: Gate) {
        self.arcs.push(g);
        if let Some((end, last)) = self.sources.last_mut() {
            if *last == src {
                *end = self.arcs.len();
                return;
            }
        }
        self.sources.push((self.arcs.len(), src));
    }
}

/// Factored grid circuit, indexing bank rows in rectangles.
#[derive(Default)]
struct Circuit {
    bank: Bank,
    batches: [Batch; 6], // indexed by slot
    states: usize,
}

pub struct Grid {
    circuit: Circuit,
    slots: Vec<usize>,
}

impl Grid {
    /// Lane indexing.
    pub fn new(t: [usize; 2], y: &[Ray], rel: &Relation) -> Self {
        let Graph { ids, mut groups, slot } = Graph::new(t, y, rel);
        groups.sort_by_key(|g| (g.slot, g.way.a));

        let mut c = Circuit { states: ids.len(), ..Circuit::default() };
        let mut index: HashMap<Vec<usize>, usize> = HashMap::new();

        let mut signal = |xs: Vec<usize>| {
            if xs.len() == 1 {
                return xs[0];
            }
            if let Some(&row) = index.get(&xs) {
                return row;
            }
            let i = y.len() + c.bank.gates.len();
            c.bank.inputs.extend_from_slice(&xs);
            c.bank.gates.push(c.bank.inputs.len());
            index.insert(xs, i);
            i
        };

        for mut g in groups {
            // Within a group, left vertices with the same neighborhood
            // make a rectangle. Intern neighborhoods directly so that
            // sharing extends across groups too.
            g.ys.sort_unstable();
            let mut classes = BTreeMap::new();
            for chunk in g.ys.chunk_by(|x, y| x[0] == y[0]) {
                let r = signal(chunk.iter().map(|x| x[1]).collect());
                classes.entry(r).or_insert_with(Vec::new).push(chunk[0][0]);
            }
            for (y, xs) in classes {
                let edge = Gate { x: signal(xs), y, dst: g.way.dst(EQ) };
                c.batches[g.slot].add(g.way.a, edge);
            }
        }
        Self { circuit: c, slots: slot }
    }

    /// Restrict to the live rows of ix. Inputs correspond to all ix,
    /// but dead and missing rays are hardwired to false.
    fn restrict(&self, ix: &[usize], live: &[bool]) -> Circuit {
        let n = self.slots.len();
        let dead = usize::MAX;
        let mut wires = vec![dead; n];
        for (i, &r) in ix.iter().enumerate() {
            if live[i] {
                wires[r] = i;
            }
        }

        let c = &self.circuit;
        wires.reserve(c.bank.gates.len());
        let mut bank = Bank::default();
        let mut a = 0;
        for &z in &c.bank.gates {
            let old = bank.inputs.len();
            for &v in &c.bank.inputs[a..z] {
                if wires[v] != dead {
                    bank.inputs.push(wires[v]);
                }
            }

            let i = match bank.inputs.len() - old {
                0 => dead,
                1 => bank.inputs.pop().unwrap(),
                _ => {
                    let i = ix.len() + bank.gates.len();
                    bank.gates.push(bank.inputs.len());
                    i
                }
            };
            wires.push(i);
            a = z;
        }

        let batches = c.batches.each_ref().map(|b| {
            let mut out = Batch::default();
            let mut a = 0;
            for &(z, src) in &b.sources {
                for &Gate { x, y, dst } in &b.arcs[a..z] {
                    let (x, y) = (wires[x], wires[y]);
                    if x != dead && y != dead {
                        out.add(src, Gate { x, y, dst });
                    }
                }
                a = z;
            }
            out
        });
        Circuit { bank, batches, states: c.states }
    }

    /// Local row indexing (ix: local -> lane ray); live selects a
    /// subset both for adjacency and for the returned failure indices.
    /// columns: local indexing; (x,y,k) permission for row x vs
    /// anchor y in comparison k. We expect permissions to respect
    /// phase feasibility (whether x,y each is at end or not).
    pub fn losses(&self, ix: &[usize], columns: &Relation, live: &[bool]) -> Vec<usize> {
        let c = self.restrict(ix, live);
        let mut job = Engine::new(&c);
        let mut result = vec![];
        for (j, chunk) in ix.chunks(B).enumerate() {
            let mut seam = [Set::ZERO; 6];
            for (i, &x) in chunk.iter().enumerate() {
                if live[j * B + i] {
                    seam[self.slots[x]].add(i);
                }
            }
            let ok = job.run(&c, &columns.batch[j], seam);
            for i in 0..chunk.len() {
                if live[j * B + i] && !ok.get(i) {
                    result.push(j * B + i);
                }
            }
        }
        result
    }
}

struct Engine {
    signals: Vec<Block>,
    reach: Vec<Set>,
    sent: Vec<Set>,
    target: Vec<Set>,
}

impl Engine {
    fn new(c: &Circuit) -> Self {
        Self {
            signals: vec![],
            reach: vec![Set::ZERO; c.states * 2],
            sent: vec![Set::ZERO; c.states * 2],
            target: vec![Set::ZERO; c.states],
        }
    }

    fn run(&mut self, c: &Circuit, inputs: &[Block], seam: [Set; 6]) -> Set {
        if seam.iter().all(|x| !x.any()) {
            return Set::ZERO;
        }

        let Self { signals, reach, sent, target } = self;
        signals.clear();
        signals.extend_from_slice(inputs);
        let mut a = 0;
        for &z in &c.bank.gates {
            let mut v = Block::default();
            for &x in &c.bank.inputs[a..z] {
                for k in 0..3 {
                    v[k] = v[k] | signals[x][k];
                }
            }
            signals.push(v);
            a = z;
        }

        reach.fill(Set::ZERO);
        sent.fill(Set::ZERO);
        target.fill(Set::ZERO);

        // Seam arcs seed forward reachability, and are themselves
        // targets. No need to delete seam arcs for reach closure:
        // already seeded at the destinations.
        for (b, w) in c.batches.iter().zip(seam) {
            if !w.any() {
                continue;
            }
            let mut a = 0;
            for &(z, src) in &b.sources {
                for &Gate { x, y, dst } in &b.arcs[a..z] {
                    let seed = w & signals[x][EQ] & signals[y][EQ];
                    reach[dst] = reach[dst] | seed;
                    target[src] = target[src] | seed;
                }
                a = z;
            }
        }

        // Each source belongs to at most one slot batch. Close at
        // each slot, with pending updates tracked by sent. Bit 0
        // sources (before) send PRE/EQ; bit 1 (after) sends POST.
        loop {
            let mut again = false;
            for b in &c.batches {
                again |= send::<false>(b, reach, sent, signals);
                again |= send::<true>(b, reach, sent, signals);
            }
            if !again {
                break;
            }
        }

        let mut ok = Set::ZERO;
        for (src, t) in target.iter().enumerate() {
            ok = ok | (reach[2 * src] & *t);
        }
        ok
    }
}

fn send<const AFTER: bool>(
    b: &Batch,
    reach: &mut [Set],
    sent: &mut [Set],
    signals: &[Block],
) -> bool {
    let mut any = false;
    loop {
        let mut change = false;
        let mut a = 0;
        for &(z, src) in &b.sources {
            let i = 2 * src + AFTER as usize;
            let w = reach[i];
            if (sent[i] ^ w).any() {
                sent[i] = w;
                change = true;
                for &Gate { x, y, dst } in &b.arcs[a..z] {
                    let u = &signals[x];
                    let v = &signals[y];
                    if AFTER {
                        reach[dst] = reach[dst] | (w & u[POST] & v[POST]);
                    } else {
                        let d = dst & !1;
                        reach[d] = reach[d] | (w & u[PRE] & v[PRE]);
                        reach[dst] = reach[dst] | (w & u[EQ] & v[EQ]);
                    }
                }
            }
            a = z;
        }
        if !change {
            return any;
        }
        any = true;
    }
}
