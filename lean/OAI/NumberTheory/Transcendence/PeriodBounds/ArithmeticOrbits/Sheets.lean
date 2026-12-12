module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.SmallHeight
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ArithmeticReturns

/-!
# A sheet and its arithmetic group

For *Arithmetic estimates* §§6–7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter _root_.Topology Matrix MarkedSystems ReturnBounds

/-- One marked sheet. -/
structure Slip (H : Hall) where
  Z : Hall
  pass : Pass Z H
  σ : Type
  [finite : Fintype σ]
  port : Port Z σ

attribute [instance] Slip.finite

variable {H : Hall} {I : Type} [DecidableEq I] [Fintype I]

/-- Mark on base. -/
def Slip.mark (s : Slip H) (z : s.σ → ℂ) : H.Mark :=
  s.pass.lift (s.port.mark z)

/-- Arithmetic image on a component, in dyadic coordinates. -/
def Gamma (X : ArithmeticSystem 2 H I) {Z : Hall} (f : Pass Z H) : Subgroup (GL I ℚ_[2]) :=
  (X.pull f).onAnchor.range

def Closing (s : ℕ → Slip H) : Prop :=
  ∀ V ∈ 𝓝 H.zero, ∀ᶠ n in atTop, Set.MapsTo (s n).mark (s n).port.disk V

/-- Sheet closing to the anchor and offering coarse returns. -/
structure SlowCostSequence (s : ℕ → Slip H) (k : ℕ → ℝ) : Prop where
  growth : Tendsto k atTop atTop
  closing : Closing s
  coarse : ∃ (τ : Type) (_ : Fintype τ) (g : τ → H.A),
    Algebra.adjoin H.E (Set.range g) = ⊤ ∧
    ∃ L : ℕ → ℝ, Quiet atTop k L ∧
      ∀ᶠ n in atTop, (s n).port.Offers (s n).pass g (CoarseCost (L n))

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
