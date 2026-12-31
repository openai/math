module

public import OAI.NumberTheory.Langlands.RankLimit
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Passing degrees through rank limits

A specification of an attained relaxation.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
    [Lattice M] [BoundedOrder M] [Ranked M]
    (T : RankLimit U L c M)

/-- Relaxed degree on a rank limit (or extended by ⊥ to an ambient lattice),
with attaining representatives at least on the effective domain. -/
structure Relaxes (d : ∀ i, L i → EReal) (e : M → EReal) : Prop where
  upper (x : ∀ i, L i) : ∃ t ≤ e (T x),
    Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 t)
  attain (y) : e y ≠ ⊥ → ∃ x, T x = y ∧
    Tendsto (fun i => ↑(c i) * d i (x i)) U.f (𝓝 (e y))

end OAI.NumberTheory.Langlands.RankLimit
