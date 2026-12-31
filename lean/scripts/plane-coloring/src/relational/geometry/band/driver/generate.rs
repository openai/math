//! Generate proofs of the support claims reachable from the final obstruction.

use super::{BandData, Dump, Register};
use crate::{
    band_claims::{BackwardPass, Demand},
    joins::Query,
    relational_algebra::{self, ExportConfig, Proof, Roots, Thm},
    relational_rules::{Instance, Spec},
};
use std::{fs, path::Path};

const MAX_ROWS: usize = 100_000_000;

/// Start with the goals and traverse the dependency graph in decreasing rank.
/// Each step collects the claim indices used by the current proof.
fn dependencies(r: &Register<'_>) -> Demand {
    let mut retro = BackwardPass::new(r);
    for goal in &r.goals {
        retro.goal(goal);
    }
    while let Some((id, _)) = retro.peek() {
        let name = id.name.clone();
        retro.step().unwrap_or_else(|e| panic!("{name}: {e}"));
    }
    retro.into_seen()
}

fn obligation(r: &Register<'_>, i: &Instance, name: &str) -> Thm {
    let goal = &i.obligations[name];
    if let Some(prove) = r.obligations.get(name) {
        return prove(goal);
    }
    let mut q = Query { pos: goal.hyps.clone(), ..Default::default() };
    q.cfg.max_rows = MAX_ROWS;
    q.pos.push(goal.concl.not());
    let refutation = q.prove().unwrap().trim_hyps();
    let mut p = Proof::new(&goal.hyps);
    p.disprove::<()>(goal.concl.not(), |p| {
        p.learn(refutation, |t| t);
        Ok(())
    })
    .unwrap();
    p.prove(goal.concl)
}

struct BandProof {
    roots: Roots,
    instance: String,
    claims: Vec<u8>,
}

impl BandProof {
    fn derive(r: &Register<'_>, i: &Instance) -> Self {
        let mut roots = Roots::default();
        let instance = i.emit(&mut roots, |name, _| obligation(r, i, name));
        let claims = crate::band_claims::emit::emit(&mut roots, r.problem(), &r.goals, |name| {
            let mut b = r.build(name);
            let proof = r.close(&mut b).unwrap_or_else(|e| panic!("{name}: {e}"));
            (b, proof.trim_hyps())
        });
        Self { roots, instance, claims }
    }

    fn write(self, out: &Path) {
        relational_algebra::forget_all();

        let mut cfg = ExportConfig::new(out);
        cfg.backend.job_target = 300_000_000;
        cfg.backend.packet_bits = 16 << 20;
        cfg.backend.compress = 500;
        cfg.data_compress = 500;
        fs::create_dir_all(out).unwrap();
        fs::write(out.join("instance"), self.instance).unwrap();
        fs::write(out.join("claims"), self.claims).unwrap();
        self.roots.write(&cfg).unwrap();
    }
}

pub(super) fn run(args: &[String]) {
    let [dir, schema, path, out @ ..] = args else {
        panic!("expected support directory, schema, dependencies and optional output directory")
    };
    assert!(out.len() <= 1);
    // Release the per-claim support tables before compiling the proof.
    let (proof, destination) = {
        let k = BandData::load(Path::new(dir));
        let i = k.instantiate(&Spec::read(schema));
        let demand = out.first().map(|_| Demand::read_dump(path));
        let mut r = k.register(&i, demand.as_ref());
        r.tweak(|claim| claim.config().max_rows = MAX_ROWS);

        let Some(dir) = out.first() else {
            dependencies(&r).write_dump(path);
            return;
        };
        (BandProof::derive(&r, &i), Path::new(dir))
    };
    proof.write(destination);
}
