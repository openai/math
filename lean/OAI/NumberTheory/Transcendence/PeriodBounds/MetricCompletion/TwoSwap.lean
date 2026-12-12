module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

/-!
# Quantitative two-copy swap test, assembly premise

In D1 this applies at the level after spectator stabilization.
Cf. the exact version of PeriodRelations, `Saturated.split_of_cross`.
Here swapping the second pair rather than the first; linked
by total swap. Fresh test (instead of two-copy) is `Saturated`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

class TwoSwap : Prop where
  split {R : Type 1} [GateSystem R] [Coherent R]
    {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X]
    [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)] [Saturated X]
    {A B : R} [Nonempty (X A)] [Nonempty (X B)]
    (x : X (A ◇ B)) :
    ∃ u : X A, ∃ v : X B,
      dist x (u ⊠ v) ≤ dist (run crossG (x ⊠ x)) (x ⊠ x)

end OAI.NumberTheory.Transcendence.PeriodBounds
