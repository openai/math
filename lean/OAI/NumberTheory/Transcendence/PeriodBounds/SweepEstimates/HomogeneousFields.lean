module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.ComplexTensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Monodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlowProperties
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.BarycentricAverages
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RealMatrixAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds

/-!
# Homogeneous fields

*Arithmetic estimates* §F9/14. Heat preserves homogeneity; uniformity; homogeneous field
through the marker has uniform Lipschitz bound.

 Including SurfaceMetric & KeelAxis, StateSpace Beta and StateSpace laws.
Span uses SweepEstimates.ThermalInput (after Kettle), Vector.Till.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat StateSpace Filter
open scoped Topology NNReal UpperHalfPlane MatrixGroups

variable [Digit] {A : Arena} {I : Type} [Finite I] {t : Therm}

namespace Press

variable {f h : ℍ → ComplexState A t I}

section
variable [A.FlagInterpolation] [A.Fold] [StateLaws]

/-- Action bundled as an isometric equivalence. -/
def iso {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hm : M.det ≠ 0) :
    StateSpace A t ι ≃ᵢ StateSpace A t ι where
  toFun := act M
  invFun := act M⁻¹
  left_inv x := by
    rw [← act_mul (by simpa [Matrix.det_nonsing_inv]) hm, M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hm),
      act_one]
  right_inv x := by
    rw [← act_mul hm (by simpa [Matrix.det_nonsing_inv]), M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hm),
      act_one]
  isometry_toFun := isometry_act hm

lemma uniform (hf : Balanced f) : IsUniform (k := .hyp) f := by
  classical
  cases nonempty_fintype I
  intro x y
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2,ℝ) (α := ℍ) x y
  have hm := (det_scene I g).trans_ne one_ne_zero
  exact ⟨IsometryEquiv.constSMul (X := ℍ) g, iso hm, Axis.smul_hol g, wMap_act hm, hf g, hg⟩

lemma fixed (hf : Balanced f) (hh : Balanced h) (x y : ℍ) :
    dist (f x) (h x) = dist (f y) (h y) := by
  classical
  cases nonempty_fintype I
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq SL(2,ℝ) y x
  rw [hf, hh, (isometry_act ((det_scene I g).trans_ne one_ne_zero)).dist_eq]

end

omit [Digit] in
lemma span [Keel] (R : LevelThreeModel)
    {X : Type*} [MetricSpace X] [OAI.NumberTheory.Transcendence.Schanuel.CAT.WSpace X]
    {F : ℍ → X} (u : IsUniform (k := .hyp) F) (lip : LocallyLipschitz F) :
    ∃ r : Depth R.Y, r.Span R.g R.p F := by
  obtain ⟨L,s,hs,lip⟩ := lip UpperHalfPlane.I
  obtain ⟨r,hr⟩ := Depth.exists_ge R.g L
  refine ⟨r, fun x => (ConformalMetric.pitch_tension
    (((Keel.mile R.fleet.toModel R.fits).local_eq x).mono fun _ => Eq.symm)).mp ?_⟩
  obtain ⟨a,b,_,_,eqv,ax⟩ := u x UpperHalfPlane.I
  have at_x : a ⁻¹' s ∈ 𝓝 x := a.continuous.continuousAt (ax.symm ▸ hs)
  suffices LipschitzOnWith L F (a ⁻¹' s) from
    (pitch_of_lipschitzOnWith this at_x).mono (hr _)
  intro y hy z hz
  erw [← b.edist_eq, ← eqv, ← eqv, ← a.edist_eq y z]
  exact lip hy hz

lemma heated [A.FlagInterpolation] [A.Fold] [A.Spry] [StateLaws] [StateCosts] [HeatPricing] [Keel]
    (hf : Balanced f) (lip : LocallyLipschitz f) (R : LevelThreeModel) : AdmissibleBalancedField R f := by
  have u := uniform hf
  have g : House R.g (R.mon I) f := by
    refine ⟨R.mon_rep I, fun d z => ?_, span R u lip⟩
    obtain ⟨γ,rfl⟩ := R.gamma.surjective d
    rw [R.gamma_apply, LevelThreeModel.mon, MulEquiv.symm_apply_apply]
    have e : (scene I γ.val).map (Int.cast : ℤ → ℝ) = _ := map_scene I (Int.castRingHom ℝ) γ.val
    rw [e]
    exact hf (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ.val) z
  exact ⟨hf, lip, u, g, g.admissible, HeatPricing.pad A t R.fleet R.fits g.mono⟩

omit [Digit] in
theorem homogeneousFields_holds
    [StateLaws] [StateCosts] [HeatPricing] [Keel] [Stove.{1}] [DiskWalkLaws.{1}] :
    CuspComparison.MonodromyFlowLaws where
  uniform := uniform
  fixed := fixed
  heated := heated
  simmers {_ A _ _ _ t I _ f R} h {s} hs := by
    classical
    cases nonempty_fintype I
    have a := Stove.ready h.ready h.admissible
    refine heated (fun g => ?_) (a.flow_lip hs) R
    exact (DiskWalkLaws.facts .hyp _).flow_eqv a.toLit (IsometryEquiv.constSMul (X := ℍ) g)
      (Axis.smul_hol g) (wMap_act ((det_scene I g).trans_ne one_ne_zero)) (h.balanced g) hs

private def z (s : ℝ) (i : Bool) := if i then -(s/2) else s/2

private def eye (s : ℝ) (i : Bool) : Matrix Unit Unit ℝ := Real.exp (z s i) • 1

omit [Digit] in
private lemma rises (s : ℝ) :
    scene Unit (Axis.up s).toSL2R = Matrix.blockDiagonal (eye s) := by
  have re : (Axis.up s).re = 0 := rfl
  have im : (Axis.up s).im = Real.exp (s/2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]; rfl
  ext ⟨_,i⟩ ⟨_,j⟩
  rw [Matrix.blockDiagonal_apply, scene_apply]
  cases i <;> cases j <;> simp [UpperHalfPlane.toSL2R_apply, re, im, Real.sqrt_sq (Real.exp_pos _).le, eye, z, Real.exp_neg] <;>
    erw [motion_apply, reverseSign_apply] <;> simp [finTwoEquiv]

variable [A.FlagInterpolation] [A.Fold] [StateLaws]

lemma lightBound {F : ℍ → ComplexState A .unit Unit} (h : Balanced F)
    (start : F UpperHalfPlane.I = lantern A .unit) : LipschitzWith 16 F := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  obtain ⟨g,gx,gy⟩ := Axis.axialUp x y
  rw [← (isometry_act ((det_scene Unit g).trans_ne one_ne_zero)).dist_eq,
    ← h, ← h, gx, gy, ← UpperHalfPlane.toSL2R_smul_I (Axis.up _), h, start]
  let s := dist x y
  let e := Equiv.prodComm Bool Unit
  let B := (Matrix.blockDiagonal (eye s)).submatrix Prod.swap Prod.swap
  have sc : scene Unit (Axis.up s).toSL2R = (Matrix.reindex e e) B := rises s
  have nd : B.det ≠ 0 := by
    rw [← Matrix.det_reindex_self e B, ← sc]
    simp
  have ey (i) : (eye s i).det ≠ 0 := by simp [eye]
  rw [lantern,toComplex,StateSpace.power, sc, act_reindex nd, (isometry_reindex _).dist_eq, act_pile ey]
  push_cast
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_pile]
  refine (Finset.sum_le_card_nsmul _ _ ((8*s)^2) ?_).trans ?_
  · intro i _
    rw [eye, act_positive_scalar]
    gcongr
    refine (RMaxwell.dist_dial rmaxwell_marker localized_marker _).trans ?_
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) ?_).trans ?_
    · simp
    · cases i <;> simp [z, abs_of_nonneg (show 0 ≤ s/2 by positivity)] <;> linarith only
  · simp
    linarith only [sq_nonneg s]

/-- The constant family map. -/
def echo (I : Type) [Finite I] (x : ComplexState A t Unit) : ComplexState A t I :=
  cfamily fun _ => x

lemma echo_lip : LipschitzWith (Nat.card I + 1) (echo (A := A) (t := t) I) := by
  cases nonempty_fintype I
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => le_of_sq_le_sq ?_ (by positivity)
  simp [echo, cfamily, (isometry_creindex _).dist_eq, sq_cpile, mul_pow, Nat.card_eq_fintype_card]
  gcongr
  nlinarith only [show (0 : ℝ) ≤ Fintype.card I by positivity]

lemma echo_balanced {F : ℍ → ComplexState A t Unit} (h : Balanced F) : Balanced (echo I ∘ F) := by
  intro g x
  rw [Function.comp_apply,h,Function.comp_apply,echo,echo, scene_cfamily]

end Press
end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
