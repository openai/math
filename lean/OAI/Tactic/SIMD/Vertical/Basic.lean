module

public import OAI.Tactic.SIMD.Vertical.Index
public import OAI.Tactic.SIMD.Vertical.Resize
public import OAI.Tactic.SIMD.Vertical.Compare
public import OAI.Tactic.SIMD.Vertical.Add

/-!
# Vertical SIMD API

`lane n w x i` interprets `x : Nat` as a vector of `n` lanes, each `w` bits,
in bit-vertical (bit-major) layout. See `SIMD.Lane`. The operations in namespace
`OAI.Tactic.SIMD.Vertical` implement lanewise bit-vector operations by raw Nat
operations, for reduction on concrete data in the kernel. E.g.
`Vertical.add n w x y`, with specification theorem `Vertical.lane_add` for any lane `i < n`.
Specifications have no hypotheses or guarantees about high (unused) bits.

Imports here:
* `Core`: `mask`, `cut`, `not`, `append`, `extract`, properties of bitwise operations
* `Splat`: `splat`, `mux`
* `Resize`: `resize`, `broadcast` (constant)
* `Index`: `iota`
* `Zero`: `nonzero`, `eq`
* `Compare`: `ult`
* `Add`: `add`, `sub`
-/
