module

public import OAI.NumberTheory.Langlands.BandDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential

/-!
# Total mass and cost of a band/profile

Counting measure on labels (not probability),
so divide by `Nat.card G` when comparing normalized conventions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*}

/-- Total integral, counting labels. Use with finite labels. -/
def StepProfile.mass (x : StepProfile G) : ℝ :=
  ∑' g, ∫ s, x s g

/-- Total first exponential moment, counting labels. -/
def StepProfile.cost (x : StepProfile G) : ℝ :=
  ∑' g, ∫ s, x s g * Real.exp s

def Band.mass (J : Band G) : ℝ := (J.profile 1).mass

def Band.cost (J : Band G) : ℝ := (J.profile 1).cost

end OAI.NumberTheory.Langlands
