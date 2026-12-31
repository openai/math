module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine
public import OAI.NumberTheory.Langlands.Price.Distance

/-!
# Deformations as witnesses for a spark

`Ignited`: real charge of an actual price deformation as in `pair:rank`,
with compatible floor probe.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Calibration

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] {C : TriCat.{0}}
  (S : ActionA C.ac A) (P : Price C)

/-- Real part of deformed charge. -/
def Ignited (χ : C → ℝ) : Prop :=
  ∃ Q, P.Disp Q (1 / 100) ∧ (∀ X, Q.mass X ≤ 2 * P.mass X ∧ P.mass X ≤ 2 * Q.mass X) ∧
    Probe S (Q.r (0 - 1 / 2)) ∧ ∀ X, (Q.Z X).re = χ X

/-- Also requiring smallness of the change of charge. -/
def IgnitedPlus (χ : C → ℝ) : Prop :=
  ∃ Q : Price C, P.Error Q.Z (1 / 100) ∧ P.Disp Q (1 / 100) ∧
    (∀ X, Q.mass X ≤ 2 * P.mass X ∧ P.mass X ≤ 2 * Q.mass X) ∧
    Probe S (Q.r (0 - 1 / 2)) ∧ ∀ X, (Q.Z X).re = χ X

theorem IgnitedPlus.broad {χ} {S : ActionA C.ac A} {P : Price C} (h : IgnitedPlus S P χ) :
    Ignited S P χ := by
  obtain ⟨Q, _, w⟩ := h
  exact ⟨Q, w⟩

/-- Ignition for small charge perturbations in a given direction space. -/
def Rekindling (V : Submodule ℝ (C → ℝ)) : Prop :=
  ∀ χ ∈ V, Bound P χ (1 / 100) → IgnitedPlus S P (fun X => (P.Z X).re + χ X)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
