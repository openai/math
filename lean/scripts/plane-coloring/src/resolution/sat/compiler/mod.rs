//! Compile a resolution proof into clause tables and batches of checks.

mod benes;
mod cost;
mod emit;
mod plan;
mod proof;
mod schedule;
mod witness;

pub(crate) fn run() {
    let args: Vec<_> = crate::arguments().skip(1).collect();
    let [interface, chunks, certs, order, proofs @ ..] = &args[..] else {
        panic!("usage: compile INTERFACE CHUNKS DIRECTORY ORDER PROOFS...");
    };
    assert!(!proofs.is_empty(), "expected at least one resolution proof");
    let keys: Vec<_> = std::fs::read(order)
        .unwrap()
        .chunks(4)
        .map(|w| u32::from_le_bytes(w.try_into().unwrap()))
        .collect();
    let proof = proof::load(proofs);
    let plan = schedule::schedule(&proof, &keys);
    let files = emit::Options {
        interface: interface.clone(),
        chunks: chunks.clone(),
        certs: certs.clone(),
    };
    emit::emit(&proof, &plan, &files);
}
