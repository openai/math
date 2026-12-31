module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ambient data for the two local contact laws

We isolate from P2's contact experiment the data of the measured stabilizer D.
The laws will be proved from abstract hypotheses about joint slit tests on D,
then applied to the experiments actually constructed in P2.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-- Group equipped with Haar and contact measure. The period convention is
`period = 0` at infinity and `period = log p` at finite places. -/
class Setup (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] where
  isTopologicalGroup : IsTopologicalGroup D
  borelSpace : BorelSpace D
  t2Space : T2Space D
  locallyCompactSpace : LocallyCompactSpace D
  secondCountableTopology : SecondCountableTopology D
  time : D → ℝ
  period : ℝ
  vol : Measure D
  lam : Measure D
  time_mul (x y : D) : time (x * y) = time x + time y
  continuous_time : Continuous time
  isProperMap_time : IsProperMap time
  period_nonneg : 0 ≤ period
  isHaar_vol : vol.IsHaarMeasure
  locallyFiniteOff_lam (s : Set D) : IsCompact s → 1 ∉ s → lam s < ∞

export Setup (time period vol lam time_mul continuous_time isProperMap_time
  period_nonneg locallyFiniteOff_lam)

attribute [scoped instance] Setup.isTopologicalGroup Setup.borelSpace Setup.t2Space
  Setup.locallyCompactSpace Setup.secondCountableTopology Setup.isHaar_vol

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

@[simp] lemma time_one : time (1 : D) = 0 := by
  simpa using time_mul (1 : D) 1

@[simp] lemma time_inv (x : D) : time x⁻¹ = -time x := by
  exact eq_neg_of_add_eq_zero_left (by rw [← time_mul, inv_mul_cancel, time_one])

/-- Scale factor. -/
def scale (x : D) := Real.exp (time x)

@[simp] lemma scale_one : scale (1 : D) = 1 := by simp [scale]

@[simp] lemma scale_inv (x : D) : scale x⁻¹ = (scale x)⁻¹ := by simp [scale, Real.exp_neg]

lemma scale_mul (x y : D) : scale (x * y) = scale x * scale y := by
  simp [scale, time_mul, Real.exp_add]

lemma continuous_scale : Continuous (scale : D → ℝ) :=
  Real.continuous_exp.comp continuous_time

lemma scale_pos (x : D) : 0 < scale x := Real.exp_pos _

variable (D) in
/-- Compact kernel of time. -/
def kerTime : Subgroup D where
  carrier := {x | time x = 0}
  one_mem' := time_one
  mul_mem' := by simp +contextual [time_mul]
  inv_mem' := by simp

lemma mem_kerTime (x : D) : x ∈ kerTime D ↔ time x = 0 := Iff.rfl

scoped instance : CompactSpace (kerTime D) :=
  isCompact_iff_compactSpace.mp
    (isProperMap_time.isCompact_preimage isCompact_singleton)

/-- Test function supported in a specified set. -/
structure TestOn {X : Type} [TopologicalSpace X] (U : Set X) (f : X → ℝ) : Prop where
  continuous : Continuous f
  hasCompactSupport : HasCompactSupport f
  support : tsupport f ⊆ U

end

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
