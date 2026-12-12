module

public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.LatticeCode
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.PhaseCost
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Laws

/-!
# Phase estimate at the center of lattice readings

The conclusion bounds both the displacement from the comparison state
and the cost of a nearby phase vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open Real EllipticTwist DiskExit StateSpace
open scoped UpperHalfPlane

def CenterEstimate : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
  ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C)
    {X Y S L : Type} [Alphabet Y] {τ : ℍ} {x : X → ℂ}
    {α : ℂ} {i : Y → X} {read : (X → IntRow) → Y → S} {step : Y → L}
    {q₀ : Y → ℂ} {D : ℝ},
    LatticeCode τ x α i read step q₀ D →
    ∀ {r B ε : ℝ} (P : SimultaneousExit X τ r x B ε),
    ‖α‖ * 2 * r ≤ exp (-4*k) →
    ∀ q : Y → ℂ, (∀ y, ‖q y‖ ≤ 8) → (∀ y, ‖q y - q₀ y‖ ≤ exp (-4*k)) →
    Lower 0 (readCenter A P read) ∧
    dist (readCenter A P read) (A.read step 1) ≤
      √D + K * √(1 + ‖α‖^2 * B + width Y * ε) ∧
    T.pay (readCenter A P read) q ≤ K * √(1 + ‖α‖^2 * B + width Y * ε)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
