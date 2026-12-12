module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Orbit
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PointwiseComparison

/-!
# Actual orbit estimate with weaker comparison input

Variant of `ArithmeticOrbits.Orbit` allowing comparison without standard
profiles and for just one free ultrafilter. Two variants:

* `WeakOrbitBound`: require comparison at all arithmetic scales
  along that filter.
* `FullOrbitBound`: only require along strictly increasing scales
  and with literal pointwise packet conditions
  (`SchwarzBounds.FullAt`).

Adapted from ArithmeticOrbits.Orbit; same credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter MarkedSystems SchwarzBounds _root_.Topology

attribute [local instance] binary

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]

structure WeakComparisonData [Arena.Facts] (Y : Screen H I) : Prop where
  continuous : Continuous Y.ρ
  fits : ∀ᶠ N in atTop, Y.Fits N
  effective : ∀ᶠ x in 𝓝 H.zero, Y.F x 0 = ⊤ ∧ Y.G x = Y.F x
  compares : ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
    ∃ η, ∀ᶠ N in atTop, WeakAt u False η (fun _ : Unit => Y) N

def WeakOrbitBound : Prop :=
  ∀ [Arena.Facts] {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (Y : Screen H I), WeakComparisonData Y →
    ∀ (s : ℕ → Slip H) (k : ℕ → ℝ), SlowCostSequence s k →
      LinkedOrbitBounds k (fun n => arithmetic Y.ρ (s n).pass)

structure FullComparisonData [Arena.Facts] (Y : Screen H I) : Prop where
  continuous : Continuous Y.ρ
  fits : ∀ᶠ N in atTop, Y.Fits N
  effective : ∀ᶠ x in 𝓝 H.zero, Y.F x 0 = ⊤ ∧ Y.G x = Y.F x
  compares : ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
    ∃ η, ∀ᶠ N in atTop, FullAt u False η (fun _ : Unit => Y) N

def FullOrbitBound : Prop :=
  ∀ [Arena.Facts] {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (Y : Screen H I), FullComparisonData Y →
    ∀ (s : ℕ → Slip H) (k : ℕ → ℝ), SlowCostSequence s k →
      LinkedOrbitBounds k (fun n => arithmetic Y.ρ (s n).pass)

theorem WeakComparisonData.toFullComparison [Arena.Facts] {Y : Screen H I} (h : WeakComparisonData Y)
    (m : LevelReduction) : FullComparisonData Y where
  continuous := h.continuous
  fits := h.fits
  effective := h.effective
  compares := by
    obtain ⟨u,hu,η,c⟩ := h.compares
    exact ⟨u,hu,η,c.mono fun _ h => h.full m hu⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
