module

public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Smooth
import OAI.NumberTheory.Langlands.Deduction
public import OAI.NumberTheory.Langlands.Proportion
import OAI.NumberTheory.Langlands.MotionIndex

/-!
# Contributions by place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  (u : C_c(PlacePt K, ℂ))
open _root_.NumberField

def piece (v : Place F) : C_c(PlacePt K, ℂ) where
  toFun := (placeFiber K ι v).indicator u
  continuous_toFun := by
    have hc : IsClopen (placeFiber K ι v) :=
      ⟨(isCompact_placeFiber ..).isClosed, isOpen_placeFiber ..⟩
    exact hc.continuous_indicator u.continuous
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_placeFiber K ι v) (Set.support_indicator_subset ..)

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
lemma piece_eq (v) : ⇑(piece ι u v) = (placeFiber K ι v).indicator u := rfl

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
lemma piece_finite : (Function.support (piece ι u)).Finite := by
  apply (finite_place_image u.hasCompactSupport ι).subset
  intro v hv
  by_contra hn
  apply hv
  ext1 x
  rw [piece_eq]
  by_cases hx : x ∈ placeFiber K ι v
  · rw [Set.indicator_of_mem hx]
    by_contra h
    exact hn ⟨x, subset_tsupport u h, hx⟩
  · exact Set.indicator_of_notMem hx _

lemma piece_deg (v) :
    deg K (piece ι u v) = ∫ x in placeFiber K ι v, u x ∂placeMeasure K := by
  rw [deg_eq, piece_eq, integral_indicator (measurableSet_placeFiber ..)]

lemma piece_deg_rational (v) :
    deg K (piece (.id ℚ) u v) = ∫ x, u x ∂placeProb K v := by
  rw [piece_deg, restrict_placeMeasure]

lemma piece_deg_hasSum :
    HasSum (fun v => deg K (piece ι u v)) (deg K u) := by
  simp_rw [piece_deg]
  have hi := u.continuous.integrable_of_hasCompactSupport
    (μ := placeMeasure K) u.hasCompactSupport
  rw [deg_eq]
  have h := hasSum_integral_measure (show Integrable u (Measure.sum
      (fun v => (placeMeasure K).restrict (placeFiber K ι v))) by
        rwa [sum_restrict_placeFiber])
  rwa [sum_restrict_placeFiber] at h

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
lemma piece_invariant
    (he : ∀ a y, u (ZF.subtype K ι a • y) = u y) (v a y) :
    piece ι u v (ZF.subtype K ι a • y) = piece ι u v y := by
  classical
  simp [piece_eq, Set.indicator, PlacePt.place_smul, he]

lemma piece_place
    (he : ∀ a y, u (ZF.subtype K ι a • y) = u y)
    (v) (x : PlacePt K) (hx : x.place ι = v) :
    (KF K ι).index * deg K (piece ι u v) = absDegree v.Comp * u x := by
  have hc (y) (hy : y ∈ placeFiber K ι v) : u y = u x := by
    obtain ⟨a,rfl⟩ := (PlacePt.place_eq_place ι x y).mp (hx.trans (Eq.symm hy))
    exact he ..
  rw [piece_deg, setIntegral_congr_fun (measurableSet_placeFiber K ι v)
      (show Set.EqOn _ (fun _ => u x) _ from fun y hy => hc y hy),
    setIntegral_const, measureReal_def, placeMeasure_placeFiber, KF.index]
  simp [Complex.real_smul]
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
