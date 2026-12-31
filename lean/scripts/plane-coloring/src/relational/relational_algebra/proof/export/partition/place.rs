//! Greedy job construction.
//!
//! Visit tasks in reverse topological order, placing each into one or
//! more jobs. Jobs have integer levels: if one job requires output from
//! a different job, the latter has strictly higher level. Jobs of equal
//! level can be merged without breaking this invariant.
//!
//! When placing a task, all of its uses have already been placed;
//! we know which jobs need its result. Choices:
//!
//! * Duplicate into every consumer job.
//! * Merge the highest-level consumer(s) into one job, placing into it.
//!   Spill if there are also lower-level consumers.
//! * Place in a higher-level job, spilling if there are consumers.
//!
//! Besides spill costs and task costs, there are fees (shared costs,
//! e.g. processing the same table for many lookups), charged once per
//! job needing them. We'll consider co-locating tasks to share a fee.
//!
//! The choices are scored for cost and job sizes. Job size includes
//! a heuristic "reserve" for future dependencies through the frontier,
//! to encourage cutting at cheaper places.
use super::*;

pub(super) fn solve(tasks: &[Task], fees: Vec<Weight>, cap: Weight) -> (usize, Vec<Vec<usize>>) {
    let work = tasks.iter().map(|t| t.work).sum::<Weight>() + fees.iter().sum::<Weight>();
    if !tasks.is_empty() && work <= cap {
        return (1, vec![vec![0]; tasks.len()]);
    }

    let price = pricing(tasks, &fees, cap);
    let mut slots = vec![vec![]; tasks.len()];
    let mut state = State { cap, recent: HashMap::new(), fees, jobs: vec![] };

    // slots[i] = consumer job IDs for uses of an unplaced task;
    // producer job IDs once placed.
    for (i, t) in tasks.iter().enumerate().rev() {
        let uses = std::mem::take(&mut slots[i]);
        let producers = state.place(t, price[i], uses);
        for &d in &t.deps {
            slots[d].extend_from_slice(&producers);
        }
        slots[i] = producers;
    }
    drop(price);

    let (n, map) = state.pack();
    for producers in &mut slots {
        for i in producers.iter_mut() {
            *i = map[*i];
        }
        producers.sort_unstable();
        producers.dedup();
    }
    (n, slots)
}

#[derive(Clone, Copy)]
struct Price {
    /// Size contribution: executing the task and reserving for dependencies (excl fees).
    add: Weight,
    /// Size reserved for this task per use.
    reserve: Weight,
    /// Estimated cost of duplication.
    remat: Weight,
}

fn pricing(tasks: &[Task], fees: &[Weight], cap: Weight) -> Vec<Price> {
    let mut calls = vec![0usize; tasks.len()];
    for t in tasks {
        for &d in &t.deps {
            calls[d] += 1;
        }
    }

    let mut price = Vec::<Price>::with_capacity(tasks.len());
    for (i, t) in tasks.iter().enumerate() {
        let mut add = t.work;
        let mut remat = t.work;
        for &d in &t.deps {
            add += price[d].reserve;
            remat += price[d].remat.min(tasks[d].save + tasks[d].load);
        }

        // If spilling would be costly, try to leave room for inlining.
        // Share this reserve over uses; ignore possible duplication.
        // Also bound the reserve as a fraction of job target; e.g.,
        // we still want progress along an expensive chain.
        let full = add + t.fees.iter().map(|&r| fees[r]).sum::<Weight>();
        let reserve = full.min(cap / 5).min(16 * (t.save + t.load)) / calls[i].max(1) as Weight;
        price.push(Price { add, remat, reserve });
    }
    price
}

type Id = usize;

struct State {
    cap: Weight,
    fees: Vec<Weight>,
    /// Latest producer job per (non-small fee, level).
    recent: HashMap<(usize, usize), Id>,
    jobs: Vec<Slot>,
}

struct Slot {
    level: usize,
    parent: Id,
    size: Size,
    paid: HashSet<usize>,
}

#[derive(Clone, Copy, Default)]
struct Size {
    gross: Weight,
    /// Maximum task cost (including fees).
    indivisible: Weight,
}

impl Size {
    /// Discount oversize caused by one huge task. Otherwise it gets a
    /// job to itself even if we could cheaply co-locate and share fees.
    fn penalty(self, cap: Weight) -> Weight {
        let net = self.gross - (self.indivisible - cap / 2).max(0);
        let past = |pct: Weight| (net - cap * pct / 100).max(0);
        past(50) / 32
            + past(80) / 8
            + past(100)
            + 8 * past(115)
            + 1024 * past(130)
            + 1000000 * past(150)
    }

    fn merge(&mut self, other: Size) {
        self.gross += other.gross;
        self.indivisible = self.indivisible.max(other.indivisible);
    }
}

enum Decision {
    Duplicate,
    /// Merge highest consumers (and optionally one peer).
    Merge(Option<Id>),
    /// Spill from fresh or existing higher job.
    Higher(Option<Id>),
}

impl State {
    fn find(&mut self, mut i: Id) -> Id {
        loop {
            let p = self.jobs[i].parent;
            if p == i {
                return i;
            }
            let g = self.jobs[p].parent;
            self.jobs[i].parent = g;
            i = g;
        }
    }

    fn create(&mut self, level: usize) -> Id {
        let id = self.jobs.len();
        self.jobs.push(Slot { level, parent: id, size: Size::default(), paid: HashSet::new() });
        id
    }

    fn merge(&mut self, dst: Id, src: Id) {
        self.jobs[src].parent = dst;
        let size = self.jobs[src].size;
        let mut paid = std::mem::take(&mut self.jobs[src].paid);
        let job = &mut self.jobs[dst];
        job.size.merge(size);
        if paid.len() > job.paid.len() {
            std::mem::swap(&mut paid, &mut job.paid);
        }
        for r in paid {
            if !job.paid.insert(r) {
                job.size.gross -= self.fees[r];
            }
        }
    }

    fn size(&self, t: &Task, p: Price) -> Size {
        Size {
            gross: p.add,
            indivisible: t.work + t.fees.iter().map(|&r| self.fees[r]).sum::<Weight>(),
        }
    }

    fn run(&mut self, t: &Task, p: Price, i: Id) {
        let size = self.size(t, p);
        let job = &mut self.jobs[i];
        job.size.merge(size);
        for &r in &t.fees {
            if job.paid.insert(r) {
                job.size.gross += self.fees[r];
            }
            if self.fees[r] >= self.cap / 100 {
                self.recent.insert((r, job.level), i);
            }
        }
    }

    fn place(&mut self, t: &Task, p: Price, mut uses: Vec<Id>) -> Vec<Id> {
        // Spend the reserves. Sizes and reserves can be overcounted
        // after merging jobs that both contained some task; this is OK.
        for i in &mut uses {
            *i = self.find(*i);
            self.jobs[*i].size.gross -= p.reserve;
        }

        uses.sort_unstable_by_key(|&i| (self.jobs[i].level, i));
        uses.dedup();
        let above = uses.last().map_or(0, |&i| self.jobs[i].level + 1);
        let k = uses.partition_point(|&i| self.jobs[i].level + 1 < above);
        let (low, high) = uses.split_at(k);

        let choice = self.choose(t, p, low, high, above);

        let (dst, loads) = match choice {
            Decision::Duplicate => {
                for &i in &uses {
                    self.run(t, p, i);
                }
                uses.shrink_to_fit();
                return uses;
            }
            Decision::Merge(extra) => {
                let dst = high[0];
                for i in high[1..].iter().copied().chain(extra) {
                    self.merge(dst, i);
                }
                (dst, low)
            }
            Decision::Higher(peer) => (peer.unwrap_or_else(|| self.create(above)), &uses[..]),
        };
        for &i in loads {
            self.jobs[i].size.gross += t.load;
        }
        if !loads.is_empty() {
            self.jobs[dst].size.gross += t.save;
        }
        self.run(t, p, dst);
        vec![dst]
    }

    /// Score extra execution/spills plus change in shared fees and penalties.
    fn choose(&mut self, t: &Task, p: Price, low: &[Id], high: &[Id], above: usize) -> Decision {
        let import = |i: &Id| {
            let mut size = self.jobs[*i].size;
            let base = size.penalty(self.cap);
            size.gross += t.load;
            t.load + size.penalty(self.cap) - base
        };
        let low_load = low.iter().map(import).sum::<Weight>();
        let all_load = low_load + high.iter().map(import).sum::<Weight>();

        let mut best = Decision::Higher(None);
        let mut cost = all_load + self.pool(t, p, &[], None, above > 0) + self.cap / 1000;
        let mut try_plan = |plan, c| {
            if c < cost {
                best = plan;
                cost = c;
            }
        };

        if !high.is_empty() {
            let c = self.pool(t, p, high, None, !low.is_empty());
            try_plan(Decision::Merge(None), low_load + c);
        }

        // Consider co-locating with a task using one of the same fees.
        // Keep level increases to one step; jumping further could
        // accidentally serialize otherwise independent pipelines.
        for &r in &t.fees {
            if let Some(&i) = self.recent.get(&(r, above)) {
                let i = self.find(i);
                let c = self.pool(t, p, &[], Some(i), above > 0);
                try_plan(Decision::Higher(Some(i)), all_load + c);
            }
            if above > 0
                && let Some(&i) = self.recent.get(&(r, above - 1))
            {
                let i = self.find(i);
                if high.binary_search(&i).is_ok() {
                    continue;
                }
                let c = self.pool(t, p, high, Some(i), !low.is_empty());
                try_plan(Decision::Merge(Some(i)), low_load + c);
            }
        }

        let n = low.len() + high.len();
        if (2..=512).contains(&n) {
            let mut c = (n - 1) as Weight * p.remat;
            for &i in low.iter().chain(high) {
                c += self.pool(t, p, &[], Some(i), false);
            }
            try_plan(Decision::Duplicate, c);
        }
        best
    }

    /// Expense and penalty change for running (and maybe spilling) here,
    /// merging slots if necessary; excludes task work and consumers' loads.
    fn pool(&self, t: &Task, p: Price, group: &[Id], extra: Option<Id>, spill: bool) -> Weight {
        let mut size = self.size(t, p);
        let mut before = 0;
        let ids = group.iter().copied().chain(extra);
        for i in ids.clone() {
            let other = self.jobs[i].size;
            size.merge(other);
            before += other.penalty(self.cap);
        }

        let delta = self.fee_change(ids, &t.fees) + if spill { t.save } else { 0 };
        size.gross += delta;
        delta + size.penalty(self.cap) - before
    }

    /// New fees paid minus duplicated fees saved.
    fn fee_change(&self, ids: impl Iterator<Item = Id> + Clone, due: &[usize]) -> Weight {
        let mut delta = 0;
        for &r in due {
            if !ids.clone().any(|i| self.jobs[i].paid.contains(&r)) {
                delta += self.fees[r];
            }
        }
        if let Some(big) = ids.clone().max_by_key(|&i| self.jobs[i].paid.len()) {
            let mut seen = HashSet::new();
            for i in ids {
                // For speed, ignore overlap savings with large sets after
                // the first. Avoid quadratic set unions when not selected.
                if i == big || self.jobs[i].paid.len() > 256 {
                    continue;
                }
                for &r in &self.jobs[i].paid {
                    if self.jobs[big].paid.contains(&r) || !seen.insert(r) {
                        delta -= self.fees[r];
                    }
                }
            }
        }
        delta
    }

    /// Pack small jobs within levels and assign final IDs (earlier
    /// for higher levels).
    fn pack(mut self) -> (usize, Vec<usize>) {
        let mut order =
            (0..self.jobs.len()).filter(|&i| self.jobs[i].parent == i).collect::<Vec<_>>();
        order.sort_unstable_by_key(|&i| (std::cmp::Reverse(self.jobs[i].level), i));

        let mut map = vec![usize::MAX; self.jobs.len()];
        let mut n = 0;
        let mut left = &order[..];
        while let Some(&first) = left.first() {
            let level = self.jobs[first].level;
            let k = left.partition_point(|&i| self.jobs[i].level == level);
            let pack = &left[..k];
            left = &left[k..];
            let total = pack.iter().map(|&i| self.jobs[i].size.gross).sum::<Weight>();
            let target = (total / 6).clamp(self.cap / 4, self.cap);

            let mut prev: Option<usize> = None;
            for &i in pack {
                let size = self.jobs[i].size.gross;
                if let Some(j) = prev
                    && self.jobs[j].size.gross + size <= target
                {
                    self.merge(j, i);
                    continue;
                }
                if size < target {
                    prev = Some(i);
                }
                map[i] = n;
                n += 1;
            }
        }
        for i in 0..map.len() {
            map[i] = map[self.find(i)];
        }
        (n, map)
    }
}
