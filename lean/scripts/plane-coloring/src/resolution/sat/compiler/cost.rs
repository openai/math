//! Rough checker resource prediction and job enumeration for emission.

use crate::sat::compiler::plan::*;

#[derive(Clone, Copy)]
pub enum Job<'a> {
    Step(&'a Step),
    Link(bool, &'a Link),
}

pub fn jobs(plan: &Plan) -> Vec<Job<'_>> {
    let mut jobs = vec![];
    jobs.extend(plan.input.iter().map(|l| Job::Link(false, l)));
    jobs.extend(plan.steps.iter().map(Job::Step));
    jobs.extend(plan.output.iter().map(|l| Job::Link(true, l)));
    jobs
}

/// Approx clock cost in units 1/(1.5e9) cpu-sec.
/// Dominated by kernel word-byte allocation.
pub fn cost(plan: &Plan, job: Job<'_>) -> usize {
    let d = plan.format.repetitions.len();
    let concat = |blocks: &[Bid]| {
        let merges = blocks.len().saturating_sub(1);
        let depth = (usize::BITS - merges.leading_zeros()) as usize;
        4_500_000 * merges + 300 * depth * plan.rows(blocks)
    };
    match job {
        Job::Link(_, l) => 100_000_000 + 2000 * plan.rows(&l.blocks) + concat(&l.blocks),
        Job::Step(s) => {
            let mut c = concat(&s.sources) + concat(&s.targets);
            if s.filter.is_some() {
                c += 120_000_000 + 1200 * plan.rows(&s.sources);
            }
            c + match s.rule {
                Rule::Taut => 100_000_000 + 1000 * plan.rows(&s.targets),
                Rule::Copy => 10_000_000,
                Rule::Derive { cells } => 225_000_000 + (7500 + 140 * d) * cells,
            }
        }
    }
}
