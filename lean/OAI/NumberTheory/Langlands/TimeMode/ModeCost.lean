module

public import OAI.NumberTheory.Langlands.TimeMode.Mode
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The mixed degree coefficient of an orbit (P2 §44). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TimeMode

open MeasureTheory
open scoped Real Classical

variable {G : Type*} [Group G] [TopologicalSpace G] (p : TimeMode G)

/-- Fixed by the dual involution; defined via reality of the character. -/
def SelfDual : Prop := ∀ z, (p.char z).im = 0

/-- Orbit size (one or two). -/
def orbitCard : ℕ := if p.SelfDual then 1 else 2

theorem orbitCard_pos : 0 < p.orbitCard := by
  unfold orbitCard
  split <;> decide

/-- Predicted multiplicity, with `M` in the normalization of Paper 1 mode measures. -/
def predicted (M : UDual G → Measure ℝ) : ℝ :=
  (p.dim : ℝ) / (2 * π) * (M p.1).real {p.2}

/-- Cost coefficient `a`. -/
def cost (M : UDual G → Measure ℝ) : ℝ :=
  p.orbitCard * (p.dim : ℝ) / 2 * p.predicted M

variable (M : UDual G → Measure ℝ)

theorem predicted_nonneg : 0 ≤ p.predicted M :=
  mul_nonneg (by positivity) measureReal_nonneg

theorem cost_nonneg : 0 ≤ p.cost M :=
  mul_nonneg (by positivity) (p.predicted_nonneg _)

end OAI.NumberTheory.Langlands.TimeMode
