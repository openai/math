//! Generate proofs of the sixfold cut from the tile table and split tree.

mod bits;
pub use bits::*;

#[macro_use]
mod codec;
pub use codec::*;

mod proof;
pub use proof::*;

mod candidate;
mod tiles;
pub use tiles::Tiles;

mod script;
pub use script::*;

mod matrix;
mod roots;
mod stage;

pub struct Solver {
    p: Proof,
    tiles: Tiles,
}

use std::fs::read_to_string;

fn certificate(
    script: &str,
    tiles: &str,
    schema: &str,
) -> (crate::relational_algebra::Roots, String, String) {
    let solver = Solver { p: Proof::default(), tiles: Tiles::new(&read_to_string(tiles).unwrap()) };
    solver.run(&parse(&read_to_string(script).unwrap()));

    let mut args = crate::relational_rules::Args::default();
    solver.tiles.add_args(&mut args);
    drop(solver.tiles);
    let tape = solver.p.export(&mut args);
    for (name, t) in &args.tables {
        eprintln!("{name} {}×{}", t.n(), t.w());
    }

    let instance = crate::relational_rules::Spec::read(schema).instantiate(&args);
    let mut log = crate::relational_rules::dlog::Log::new(&instance);
    tape.replay(&mut log);
    eprintln!("Datalog: {} steps", log.steps());

    let mut roots = crate::relational_algebra::Roots::default();
    let metadata = instance.emit(&mut roots, |_, _| unreachable!());
    let forward = log.finish("Goal", &mut roots);
    (roots, metadata, forward)
}

pub(crate) fn run() {
    let args: Vec<_> = crate::arguments().collect();
    let [_, script, tiles, schema, out] = &args[..] else {
        panic!("expected split tree, tile table, rule schema and output path")
    };
    let (roots, metadata, forward) = certificate(script, tiles, schema);

    let dir = std::path::Path::new(out);
    let export = crate::relational_algebra::ExportConfig::new(dir);

    eprintln!("Compiling");
    let compiled = roots.compile(Some(&crate::relational_algebra::col::optim::Config {
        // Don't push slices through Boolean ops. Important here because
        // of the repeated switches (bitslice permutation networks).
        slice_logic: false,
        ..Default::default()
    }));
    compiled.write(&export).unwrap();
    std::fs::write(dir.join("instance"), metadata).unwrap();
    std::fs::write(dir.join("forward"), forward).unwrap();
}
