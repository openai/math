//! Ground finite rule systems and construct witnesses for their resolution proofs.
//!
//! For fixed finite checks in the Hadwiger–Nelson proof. This is untrusted
//! support code: the exclusions must be justified in Lean.

mod binary;
mod bridge;
mod connect;
mod emit;
mod formula;
mod index;
mod interface;
mod ipc;
mod justify;
mod metadata;
mod num;
mod rekey;
mod schema;
mod solver;
mod witness;

pub(crate) fn run() {
    let args: Vec<_> = crate::arguments().skip(1).collect();
    match args.as_slice() {
        [op, path, exe] if op == "ipc" => ipc::run(&schema::Schema::read(path), exe),
        [op, schema, stems, outdir] if op == "match" => connect::run(schema, stems, outdir),
        [op, path, chunks, out] if op == "tables" => interface::tables(path, chunks, out),
        [op, schema, bridge, dir, proofs @ ..] if op == "rekey" => {
            rekey::run(schema, bridge, dir, proofs);
        }
        [op, schema, bridge, dir, interface, count, certs] if op == "witness" => {
            witness::run(schema, bridge, dir, interface, count, certs);
        }
        _ => panic!("expected ipc, match, rekey, tables, or witness"),
    }
}
