module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Haar mean

Use canonical borel so the interface doesn't need measurable spaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

def probMean (μ : Measure X) [IsProbabilityMeasure μ] : Mean X where
  onC f := ∫ x, f x ∂μ
  addC f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  smulC a f := integral_const_mul a f
  constC a := by simp
  nonnegC f hf := integral_nonneg hf

lemma expect_probMean (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (cf : Continuous f) :
    (probMean μ).expect f = ∫ x, f x ∂μ :=
  (probMean μ).expect_coe ⟨f, cf⟩

end
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
def Haar : Mean G :=
  letI := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  probMean (haarProb G)

lemma haar_integral [m : MeasurableSpace G] [BorelSpace G]
    {f : G → ℝ} (cf : Continuous f) :
    (Haar G).expect f = ∫ x, f x ∂haarProb G := by
  cases BorelSpace.measurable_eq (α := G)
  borelize G
  exact expect_probMean _ cf

variable {f : G → ℝ}

lemma full_haar (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : (Haar G).Full := by
  borelize G
  rintro f cf nf ⟨x, hx⟩
  rw [haar_integral cf]
  exact cf.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) nf hx.ne'

lemma haar_left (a : G) (cf : Continuous f) :
    (Haar G).expect (fun x => f (a * x)) = (Haar G).expect f := by
  borelize G
  rw [haar_integral (by fun_prop), haar_integral cf, integral_mul_left_eq_self]

lemma haar_right (a : G) (cf : Continuous f) :
    (Haar G).expect (fun x => f (x * a)) = (Haar G).expect f := by
  borelize G
  rw [haar_integral (by fun_prop), haar_integral cf, integral_mul_right_eq_self]

lemma haar_inv (cf : Continuous f) :
    (Haar G).expect (fun x => f x⁻¹) = (Haar G).expect f := by
  borelize G
  rw [haar_integral (by fun_prop), haar_integral cf, integral_inv_eq_self]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
