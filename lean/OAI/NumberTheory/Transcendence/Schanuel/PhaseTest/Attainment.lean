module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.PhaseCost
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle

/-!
# Simultaneous phase and length bounds

One state controls the phase cost, length and squared distance from the
origin. Its finite tensor powers also control phases approximated by a
weighted sum of the original phases and a separated correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open StateSpace Circuit

def PhaseAttainment : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
  ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C)
    {X : Type} [Alphabet X] (p : X → ℂ),
    (∀ i, ‖p i‖ ≤ 8) →
    ∃ x : A X, Lower 0 x ∧
      dist x (A.anchor X 0) ^ 2 ≤ Real.log k + K ∧
      A.length x ≤ Real.log k + K ∧
      T.pay x p ≤ K ∧
      ∀ {ι : Type} [Fintype ι] (a : ι → ℂ), (∑ i, ‖a i‖ ^ 2) ≤ 1 →
        ∀ q : (ι → X) → ℂ, (∀ y, ‖q y‖ ≤ 8) →
        ∀ d : (ι → X) → ℂ, (∀ y z, d y ≠ d z → 1/2 ≤ dist (d y) (d z)) →
          (∀ y, ‖q y - (∑ i, a i * p (y i)) - d y‖ ≤ Real.exp (-4*k)) →
          T.pay (packPi (fun _ : ι => x)) q ≤ K

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
