//! Splitting the computational assertions and column DAG into jobs.
//!
//! Each job becomes one Lean module. We aim for workable module sizes,
//! parallelism in the build, and low overhead in CPU time and disk space.
//! Dependencies between modules carry whole certified columns on disk
//! ("spills"). Alternatively, columns can be recomputed in multiple jobs.
//!
//! This is at a different granularity than scheduling within the SIMD
//! backend. Even one high-level operation here might require splitting
//! into many lemmas at the kernel level.
//!
//! The planner here is a heuristic. It can be replaced to tune the build.
use super::*;
mod place;

pub struct Partition {
    pub jobs: Vec<Job>,
}

/// Column subgraph, assertion goals and cross-job spills.
/// Columns marked `Load` are inputs; all others have arguments
/// among the preceding columns.
pub struct Job {
    pub columns: Vec<(Col, Mode)>,
    pub goals: Vec<Goal>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    /// Load a spill; index of producer job (strictly smaller).
    Load(usize),
    Run,
    /// Compute and spill.
    Save,
}

impl Compiled {
    /// Plan the SIMD jobs.
    pub fn partition(&self, cfg: &BackendConfig) -> Partition {
        Partition::new(&self.backend, cfg)
    }
}

/// Cost proxy combining time, disk, and data volume (for memory risk).
type Weight = i128;

fn weight(cost: Cost) -> Weight {
    cost.cpu_us.max(cost.disk_bytes) as Weight
}

fn volume(c: Col) -> Weight {
    charges::bytes(c) as Weight / 100
}

/// Unit of placement. Bundle `Rank` with the `Lookup` that can piggyback
/// on it, if any. All other operations have their own task.
#[derive(Default)]
struct Task {
    deps: Vec<usize>,
    fees: Vec<usize>,
    work: Weight,
    save: Weight,
    load: Weight,
}

fn tasks(goals: &[Goal], cfg: &BackendConfig) -> (HashMap<Col, usize>, Vec<Task>, Vec<Weight>) {
    let cols = Col::postorder(goals.iter().map(|g| g.col()));
    let mut shared = HashMap::new();
    let mut fees = vec![];
    let mut charge = |task: &mut Task, cs: &[Col], gs: &[Goal]| {
        use charges::Charge;
        charges::charges(cs, gs, cfg, |c| match c {
            Charge::Here(v) => task.work += weight(v),
            Charge::Share(k, v) => {
                let id = *shared.entry(k).or_insert_with(|| {
                    fees.push(weight(v));
                    fees.len() - 1
                });
                if !task.fees.contains(&id) {
                    task.fees.push(id);
                }
            }
        });
    };
    let mut index = HashMap::with_capacity(cols.len());
    let mut tasks = Vec::<Task>::new();
    for c in cols {
        let i = if let Some(rank) = c.piggy() {
            index[&rank]
        } else {
            let mut deps = vec![];
            for arg in c.op().args() {
                let d = index[&arg];
                if !deps.contains(&d) {
                    deps.push(d);
                }
            }
            tasks.push(Task { deps, ..Task::default() });
            tasks.len() - 1
        };
        index.insert(c, i);
        charge(&mut tasks[i], &[c], &[]);
        tasks[i].work += volume(c);
        tasks[i].save += weight(charges::spill(c, cfg));
        tasks[i].load += weight(charges::load(c, cfg)) + volume(c);
    }
    // For planning, charge goal cost to the task producing the column.
    for &g in goals {
        charge(&mut tasks[index[&g.col()]], &[], &[g]);
    }
    (index, tasks, fees)
}

impl Partition {
    pub fn new(goals: &[Goal], cfg: &BackendConfig) -> Self {
        let (index, tasks, fees) = tasks(goals, cfg);
        let (n, places) = place::solve(&tasks, fees, cfg.job_target as Weight);
        drop(tasks);
        let producers = |c: Col| -> &[usize] { &places[index[&c]] };

        let mut jobs: Vec<_> = (0..n).map(|_| Job { columns: vec![], goals: vec![] }).collect();
        for &g in goals {
            jobs[producers(g.col())[0]].goals.push(g);
        }

        // Trace dependencies of each job content. Along the way,
        // require previous jobs to spill any imported columns.
        let mut required = vec![BTreeSet::<Col>::new(); n];
        for i in (0..n).rev() {
            let job = &mut jobs[i];
            let save = std::mem::take(&mut required[i]);
            let roots = job.goals.iter().map(|g| g.col()).chain(save.iter().copied());
            let mut seen = HashSet::new();
            let mut stack = vec![];
            for c in roots {
                stack.push((c, None));
                while let Some((c, done)) = stack.pop() {
                    if let Some(m) = done {
                        job.columns.push((c, m));
                    } else if seen.insert(c) {
                        let ps = producers(c);
                        if ps.binary_search(&i).is_ok() {
                            let mode = if save.contains(&c) { Mode::Save } else { Mode::Run };
                            stack.push((c, Some(mode)));
                            for a in c.op().args().into_iter().rev() {
                                stack.push((a, None));
                            }
                        } else {
                            assert!(ps.len() == 1 && ps[0] < i && !save.contains(&c));
                            required[ps[0]].insert(c);
                            job.columns.push((c, Mode::Load(ps[0])));
                        }
                    }
                }
            }
            assert!(!job.columns.is_empty());
        }
        Self { jobs }
    }
}
