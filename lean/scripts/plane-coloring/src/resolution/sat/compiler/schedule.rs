//! Assign derivations to batches and lay out their clauses.

use crate::sat::compiler::{plan::*, proof::*};

#[derive(Clone, Copy)]
struct Size {
    batch: usize,
    block: usize,
    link: usize,
}

/// Greedy partition by weight; an oversize item always allowed
/// as singleton.
pub fn partition<T>(items: &[T], limit: usize, weight: impl Fn(&T) -> usize) -> Vec<&[T]> {
    let mut parts = vec![];
    let mut start = 0;
    let mut total = 0;
    for (k, item) in items.iter().enumerate() {
        let w = weight(item);
        if total + w > limit && start < k {
            parts.push(&items[start..k]);
            start = k;
            total = 0;
        }
        total += w;
    }
    if start < items.len() {
        parts.push(&items[start..]);
    }
    parts
}

fn blocks(p: &Proof, plan: &mut Plan, ids: &[Id], limit: usize) -> Bundle {
    partition(ids, limit, |&i| p.rows(i)).into_iter().map(|part| plan.block(p, part)).collect()
}

fn links(plan: &Plan, blocks: &[Bid], limit: usize) -> Vec<Link> {
    let mut result = vec![];
    let mut offset = 0;
    for part in partition(blocks, limit, |&b| plan.blocks[b].rows + 1000) {
        result.push(Link { id: result.len(), blocks: part.to_vec(), offset });
        offset += word(plan.rows(part));
    }
    if result.is_empty() {
        result.push(Link { id: 0, blocks: vec![], offset });
    }
    result
}

struct Order {
    input: Vec<Id>,
    taut: Vec<Id>,
    learned: Vec<Id>,
    output: Vec<Id>,
}

/// Keep reachable clauses. Compute topological order of learned
/// clauses by depth-first traversal from output roots, or keep
/// optimizer order.
fn order(p: &Proof) -> Order {
    let output: Vec<_> = p.ids().filter(|&i| p.kind(i) == Kind::Output).collect();
    let mut roots: Vec<_> = output.iter().map(|&i| p.reasons(i)[0].0).collect();
    roots.sort_unstable();

    let mut seen = vec![false; p.len()];
    let mut stack = vec![];
    let mut learned = vec![];
    for root in roots {
        if seen[root as usize] {
            continue;
        }
        stack.push((root, 0));
        while let Some((i, k)) = stack.pop() {
            let reasons = p.reasons(i);
            if k < reasons.len() {
                stack.push((i, k + 1));
                let j = reasons[k].0;
                if !seen[j as usize] {
                    stack.push((j, 0));
                }
            } else {
                seen[i as usize] = true;
                if p.kind(i) == Kind::Learned {
                    learned.push(i);
                }
            }
        }
    }
    let mut input = vec![];
    let mut taut = vec![];
    for i in p.ids().filter(|&i| seen[i as usize]) {
        match p.kind(i) {
            Kind::Input | Kind::Goal => input.push(i),
            Kind::Taut => taut.push(i),
            Kind::Learned => {}
            Kind::Output => unreachable!(),
        }
    }
    Order { input, taut, learned, output }
}

/// For each derivation batch, arrange fixed target block(s) and
/// collect exact external clause needs. Only routing remains.
struct Batch {
    cells: usize,
    targets: Bundle,
    need: Vec<Id>,
}

/// Initial blocks and batches.
fn layout(p: &Proof, plan: &mut Plan, keys: &[u32], size: Size) -> (Bundle, Vec<Batch>) {
    let Order { mut input, mut taut, learned, output } = order(p);

    let mut batches = vec![];
    let mut out_blocks = vec![];
    // last-use plus one, including deriving batch
    let mut last = vec![0u32; p.len()];
    let mut first = vec![u32::MAX; p.len()];
    let mut external = 0usize;
    let mut max_cells = 0usize;
    for (items, is_output) in [(&learned, false), (&output, true)] {
        for part in partition(items, size.batch, |&i| p.cells(i)) {
            let stamp = word(batches.len()) + 1;
            let mut need = vec![];
            let mut cells = 0;
            for &i in part {
                last[i as usize] = stamp;
                cells += p.rows(i);
                for &(j, _) in p.reasons(i) {
                    cells += p.rows(j);
                    if last[j as usize] != stamp {
                        last[j as usize] = stamp;
                        first[j as usize] = first[j as usize].min(stamp);
                        need.push(j);
                        external += p.rows(j);
                    }
                }
            }
            need.sort_unstable();
            let targets = if is_output {
                let b = blocks(p, plan, part, size.link);
                out_blocks.extend_from_slice(&b);
                b
            } else {
                blocks(p, plan, part, size.block)
            };
            batches.push(Batch { cells, targets, need });
            max_cells = max_cells.max(cells);
        }
    }
    eprintln!("derive: {} batches, {external} external rows needed (summed)", batches.len());
    if max_cells > size.batch {
        eprintln!("WARNING individual proof oversized: {max_cells} cells");
    }

    // Cluster initial sources by use interval.
    let lifetime = |i: Id| {
        let lo = first[i as usize];
        let hi = last[i as usize];
        (bits(lo ^ hi), lo, hi)
    };
    taut.sort_by_cached_key(|&i| lifetime(i));
    input.sort_by_cached_key(|&i| {
        let key = keys[p.clause(i).user as usize];
        (key, lifetime(i))
    });
    let mut initial = blocks(p, plan, &input, size.block);
    plan.input = links(plan, &initial, size.link);
    plan.output = links(plan, &out_blocks, size.link);
    let t = blocks(p, plan, &taut, size.block);
    for part in partition(&t, size.link, |&b| plan.blocks[b].rows + 1000) {
        plan.step(vec![], part.to_vec(), None, Rule::Taut);
    }
    initial.extend(t);
    (initial, batches)
}

const NONE: Bid = usize::MAX;

/// Scratch for one recursive subproblem.
#[derive(Default, Clone)]
struct Demand {
    needed: usize, // rows
    left: bool,
    right: bool,
}

struct Router<'a> {
    p: &'a Proof,
    plan: &'a mut Plan,
    size: Size,
    /// Current unique active block containing each available clause
    current: Vec<Bid>,
    /// Clause needs marked for current subproblem
    stamp: Vec<usize>,
    now: usize,
    demand: Vec<Demand>,
}

impl Router<'_> {
    fn activate(&mut self, blocks: &[Bid]) {
        for &b in blocks {
            for &i in &self.plan.blocks[b].clauses {
                self.current[i as usize] = b;
            }
        }
    }

    fn deactivate(&mut self, blocks: &[Bid]) {
        for i in self.plan.concat(blocks) {
            self.current[i as usize] = NONE;
        }
    }

    /// For selected sources, copy the needed clauses to new blocks.
    /// Copy jobs packed only up to size limit.
    fn pack(&mut self, selected: &[Bid], block: usize) -> Bundle {
        let mut new = vec![];
        let limit = self.size.link * 2;
        for part in partition(selected, limit, |&b| self.plan.blocks[b].rows + 3000) {
            let mut clauses = vec![];
            let filter = self.filter(part, |i| clauses.push(i));
            let targets = blocks(self.p, self.plan, &clauses, block);
            new.extend_from_slice(&targets);
            self.plan.step(part.to_vec(), targets, filter, Rule::Copy);
        }
        new
    }

    fn filter(&self, blocks: &[Bid], mut use_id: impl FnMut(Id)) -> Option<Bits> {
        let mut mask = Bits::new(self.plan.size(blocks));
        let mut filtered = false;
        for (pos, i) in self.plan.concat(blocks).enumerate() {
            if self.stamp[i as usize] == self.now {
                mask.set(pos, true);
                use_id(i);
            } else {
                filtered = true;
            }
        }
        filtered.then_some(mask)
    }

    fn derive(&mut self, batch: &Batch, sources: Bundle) {
        let (sources, filter) =
            if self.plan.rows(&sources) + 3000 * sources.len() > self.size.link * 2 {
                let packed = self.pack(&sources, self.size.link);
                (packed, None)
            } else {
                let filter = self.filter(&sources, |_| {});
                (sources, filter)
            };
        self.plan.step(sources, batch.targets.clone(), filter, Rule::Derive { cells: batch.cells });
        self.activate(&batch.targets);
    }

    /// Verify these consecutive batches in order. At entry, active
    /// blocks are disjoint and cover all needs except those produced
    /// within the interval itself. May filter (pack) useful subsets
    /// for the recursive calls. At exit restore and leave newly
    /// proven target blocks active.
    fn route(&mut self, batches: &[Batch]) {
        let mid = batches.len() / 2;
        self.now += 1;
        self.demand.resize(self.plan.blocks.len(), Demand::default());
        let mut used = vec![];
        for (k, batch) in batches.iter().enumerate() {
            for &i in &batch.need {
                let idx = i as usize;
                let b = self.current[idx];
                if b == NONE {
                    continue;
                }
                let d = &mut self.demand[b];
                if k < mid {
                    d.left = true;
                } else {
                    d.right = true;
                }
                if self.stamp[idx] != self.now {
                    self.stamp[idx] = self.now;
                    if d.needed == 0 {
                        used.push(b);
                    }
                    d.needed += self.p.rows(i);
                }
            }
        }

        if batches.len() == 1 {
            for &b in &used {
                self.demand[b] = Demand::default();
            }
            self.derive(&batches[0], used);
            return;
        }

        // If imported in both halves but only sparsely used,
        // filtering once here may pay.
        let mut selected: Vec<_> = used
            .into_iter()
            .filter(|&b| {
                let d = std::mem::take(&mut self.demand[b]);
                d.left && d.right && d.needed * 2 <= self.plan.blocks[b].rows
            })
            .collect();
        if batches.len() <= 4 && self.plan.rows(&selected) < 30_000 {
            selected.clear();
        }
        let packed = self.pack(&selected, self.size.block);
        self.deactivate(&selected);
        self.activate(&packed);

        self.route(&batches[..mid]);
        self.route(&batches[mid..]);

        // All clauses in packed blocks came from selected blocks,
        // so this restores even their mappings.
        self.activate(&selected);
    }
}

pub fn schedule(p: &Proof, keys: &[u32]) -> Plan {
    let mut plan = Plan::new(Format::new(p));
    let d = plan.format.repetitions.len();
    let w = plan.format.literal_bits;
    // Scale the batch by the literal and endpoint widths to limit peak checker memory.
    let batch = 125_000 * 50 / (30 + w / 2 + d);
    let link = batch.clamp(100_000, 350_000);
    let size = Size { batch, block: 8000, link };
    eprintln!(
        "format: literal bits {w}, endpoint bits {d}, batch {batch}, block {}, link {link}",
        size.block
    );
    let (initial, batches) = layout(p, &mut plan, keys, size);
    if !batches.is_empty() {
        let mut router = Router {
            p,
            plan: &mut plan,
            size,
            current: vec![NONE; p.len()],
            stamp: vec![0; p.len()],
            now: 0,
            demand: vec![],
        };
        router.activate(&initial);
        router.route(&batches);
    }
    plan
}
