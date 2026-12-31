module

public import OAI.MeasureTheory.Langlands.BindOrZero
public import OAI.NumberTheory.Langlands.UpperRam
public import OAI.NumberTheory.Langlands.SU2.Poisson
public import OAI.MeasureTheory.Langlands.CompactSubgroupHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-place contact kernel
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W]

/-- Haar probability on a degree slice. -/
def WeilDegree.degHaar (n : ℤ) : Measure W :=
  (subHaar (inertia W)).map (frob W ^ n * ·)

/-- Density part of a nonnegative time slice of the contact kernel
(without the log q multiplier). -/
def WeilDegree.regSlice (m : ℕ) : Measure (W × SU2) :=
  (degHaar W m).prod (SU2.poissonMeasure (Real.exp (-(m * Real.log (q W)) / 2)))

variable [UpperRam W]

/-- The integral of upper ramification Haar probabilities. Here the measure
is kept even at the identity; one usually wants to omit that point. -/
def UpperRam.wildMeasure : Measure W :=
  bindOrZero (volume.restrict (Set.Ioi 0)) fun r => subHaar (ram r)

/-- A nonnegative time slice of the contact kernel
(without the log q multiplier). Used off the identity. -/
def WeilDegree.kernelSlice (m : ℕ) : Measure (W × SU2) :=
  regSlice W m + if m = 0 then (UpperRam.wildMeasure W).map (fun w => (w, 1)) else 0

end OAI.NumberTheory.Langlands
