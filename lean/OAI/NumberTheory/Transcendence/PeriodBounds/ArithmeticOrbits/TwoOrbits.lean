module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.WeakOrbit
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SimpleTests

/-!
# Actual orbit estimate: requiring little

Variant: require comparison in even a single exponent
window, for a short pp language, for two packets, on literal
pointwise schedules, charging overhead. Allow different
ultrafilters per sequence of scales. Need arbitrarily large
ranges (see backing for even choosing the range later).

Adapted from ArithmeticOrbits.WeakOrbitBound, same credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter MarkedSystems SchwarzBounds _root_.Topology

attribute [local instance] binary

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]

structure TwoSidedComparisonData [Arena.Facts] (Y : Screen H I) : Prop where
  continuous : Continuous Y.ρ
  fits : ∀ᶠ N in atTop, Y.Fits N
  effective : ∀ᶠ x in 𝓝 H.zero, Y.F x 0 = ⊤ ∧ Y.G x = Y.F x
  compares : ∃ᶠ N in atTop, ∃ α lo hi, Window α lo hi ∧
    ∃ η, DoubleComparisonAt η (fun _ : Unit => Y) N Bool α lo hi

def TwoSidedOrbitBound : Prop :=
  ∀ [Arena.Facts] {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (Y : Screen H I), TwoSidedComparisonData Y →
    ∀ (s : ℕ → Slip H) (k : ℕ → ℝ), SlowCostSequence s k →
      LinkedOrbitBounds k (fun n => arithmetic Y.ρ (s n).pass)

theorem FullComparisonData.toTwoSidedComparison [Arena.Facts] {Y : Screen H I} (h : FullComparisonData Y)
    (comp : DoubleTestCriterion) : TwoSidedComparisonData Y where
  continuous := h.continuous
  fits := h.fits
  effective := h.effective
  compares := by
    have w : Window (3/4) (9/10) (19/20) := by constructor <;> norm_num
    obtain ⟨u,hu,η,c⟩ := h.compares
    exact c.frequently.mono fun _ m => ⟨_,_,_,w,η,m.duo comp hu w⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
