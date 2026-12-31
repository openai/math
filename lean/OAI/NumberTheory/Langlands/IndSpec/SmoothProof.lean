module

public import OAI.NumberTheory.Langlands.ArchIndRegular
public import OAI.LieTheory.Langlands.FiniteDM
import OAI.LieTheory.Langlands.DMVector
import OAI.Analysis.Langlands.ClosedGraph
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.LieTheory.Langlands.IBP
import OAI.LieTheory.Langlands.Itr
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth realization theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.IndSpec

open Analysis.Langlands LieTheory.Langlands MeasureTheory.Langlands

open LieAlg _root_.MeasureTheory

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie P] [IsMatrixLie M]

section Encode

variable {s : IndSpec G P M} {τ : HilbRep M}

omit [TopologicalSpace P] [IsMatrixLie P] [IsMatrixLie M] [IsMatrixLie G] in
private lemma leftDeriv_transforms {f : G → τ} (h : Smooth f) (ht : s.Transforms τ f)
    (X : LieAlg G) : s.Transforms τ (leftDeriv X f) := by
  intro p g
  let A : τ →L[ℂ] τ := (s.half p : ℂ) • τ.ρ (s.proj p)
  refine ((h.isCAt _).hasDerivAt (by simp) X).unique ?_
  simp only [mul_assoc, ht p]
  exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    ((h.isCAt g).hasDerivAt (by simp) X)

variable [s.CompactSound] (d : s.Geometry)
include d

omit [IsMatrixLie P] in
private lemma encode_deriv (f f' : s.sections τ) (h : Smooth f.val) (X : LieAlg G)
    (hX : leftDeriv X f.val = f'.val) :
    HasDerivAt (fun t : ℝ => (s.ind τ).ρ (exp (t • X)) (s.encode τ f))
      (s.encode τ f') 0 := by
  let := d.compact
  let := d.complete_onK τ
  let A (f : s.sections τ) (t : ℝ) := s.restrEquiv τ (s.shift τ (exp (t • X)) f)
  have c : Continuous (A f') :=
    (s.continuous_restr_shift τ f').comp
      (continuous_exp.comp (continuous_id.smul continuous_const))
  have e (t : ℝ) : A f t = (∫ u in (0:ℝ)..t, A f' u) + A f 0 := by
    rw [← sub_eq_iff_eq_add]
    symm
    apply Subtype.ext
    ext k
    rw [← kEval_apply, ← kEval_apply]
    rw [map_sub, ← (s.kEval τ k).intervalIntegral_comp_comm (c.intervalIntegrable ..)]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => s.kEval τ k (A f t))
      _ (((s.kEval τ k).continuous.comp c).intervalIntegrable ..)
    intro u _
    have d := h.hasDerivAt_exp (by simp) X k u
    rw [hX] at d
    exact d
  have hd : HasDerivAt (A f) (A f' 0) 0 := by
    rw [funext e]
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
      (c.stronglyMeasurableAtFilter ..) c.continuousAt).add_const _
  have hs : HasDerivAt (fun t => s.encodeK τ (A f t)) (s.encodeK τ (A f' 0)) 0 :=
    ((s.encodeK τ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd
  simpa only [A, encodeK_restrEquiv, encode_shift, zero_smul, exp_zero, map_one] using! hs

omit [IsMatrixLie P] in
private lemma smooth_encode (f : s.sections τ) (h : Smooth f.val) :
    ∃ v : (s.ind τ).Smooth, v.val = s.encode τ f := by
  have c (xs : List (LieAlg G)) : Smooth (leftItr xs f.val) := h.smooth_leftItr xs
  have t (xs) : s.Transforms τ (leftItr xs f.val) := by
    induction xs with
    | nil => exact f.property.2
    | cons X xs ih => exact leftDeriv_transforms (c xs) ih X
  let F (xs) : s.sections τ := ⟨_, (c xs).continuous, t xs⟩
  let a (xs) := s.encode τ (F xs)
  obtain ⟨v, hv⟩ := (s.ind τ).exists_jetTable_of_tower a
    (by
      intro xs X Y
      have e : F ((X+Y)::xs) = F (X::xs) + F (Y::xs) := by
        ext x
        exact map_add (leftD (leftItr xs f.val) x) X Y
      exact (congrArg (s.encode τ) e).trans (map_add ..))
    (by
      intro xs c X
      have e : F ((c • X)::xs) = (c : ℂ) • F (X::xs) := by
        ext x
        exact map_smul (leftD (leftItr xs f.val) x) c X
      exact (congrArg (s.encode τ) e).trans (map_smul ..))
    (fun xs X => encode_deriv d _ _ (c xs) X rfl)
  exact ⟨v, hv []⟩

end Encode

section Eval

variable {s : IndSpec G P M} [s.CompactSound]
  (d : s.Geometry) (τ : HilbRep M)

include d

omit [IsMatrixLie P] in
private lemma preEval [FiniteDM.{0}] :
    ∃ E : (s.ind τ).Smooth →L[ℂ] τ,
      ∀ v, ∃ f : s.sections τ, s.encode τ f = v.val ∧ f.val 1 = E v := by
  let := d.compact
  have : IsClosed (s.K : Set G) := d.isCompact.isClosed
  let := borel s.K
  let : BorelSpace s.K := ⟨rfl⟩
  let := d.complete_onK τ
  let j : s.K →ₜ* G := ⟨s.K.subtype, continuous_subtype_val⟩
  let π : HilbRep s.K := (s.ind τ).comp s.K.subtype continuous_subtype_val
  obtain ⟨r, k, xs, hk, e⟩ :=
    FiniteDM.expand_smooth (haarProb s.K) π 0 Filter.univ_mem
  choose T eT using fun i => conv_lift (s := s) τ (hk i).1.continuous
  have lift (v : (s.ind τ).Smooth) : ∃ F, s.encodeK τ F = v.val := by
    let w : π.Smooth := ⟨v.val, v.property.comp_hom j⟩
    let w' (i) : s.ind τ := (π.dρs (xs i) w).val
    refine ⟨∑ i, T i (w' i), ?_⟩
    simp only [map_sum, eT]
    exact (e w).symm
  obtain ⟨S, hS⟩ := closedGraph_factor (s.encodeK τ) (s.encodeK_injective τ)
    (s.ind τ).sVal lift
  refine ⟨(s.kEval τ 1).comp S, fun v => ⟨(s.restrEquiv τ).symm (S v), hS v, ?_⟩⟩
  exact s.restrEquiv_symm_apply τ _ 1

end Eval

variable {s : IndSpec G P M} [s.CompactSound]
  (d : s.Regular) (τ : HilbRep M)

section Main

include d

private lemma eval_lift (E : (s.ind τ).Smooth →L[ℂ] τ)
    (h : ∀ v, ∃ f : s.sections τ, s.encode τ f = v.val ∧ f.val 1 = E v)
    (v : (s.ind τ).Smooth) : ∃ w, τ.sVal w = E v := by
  obtain ⟨f, hf, hf1⟩ := h v
  have t (p) : E ((s.ind τ).sρ (s.emb p) v) =
      (s.half p : ℂ) • τ.ρ (s.proj p) (E v) := by
    obtain ⟨f', hf', hf1'⟩ := h ((s.ind τ).sρ (s.emb p) v)
    have e : s.shift τ (s.emb p) f = f' := by
      apply s.encode_injective
      rw [encode_shift, hf, hf', HilbRep.val_sρ]
    rw [← hf1', ← e, shift_apply, one_mul, ← hf1]
    simpa only [mul_one] using f.property.2 p 1
  obtain ⟨j, hj⟩ := d.split
  let emb : P →ₜ* G := ⟨s.emb, d.emb.continuous⟩
  have smooth : Smooth (fun p =>
      (s.half p⁻¹ : ℂ) • E ((s.ind τ).sρ (s.emb p) v)) :=
    d.toGeometry.smooth_half.comp_inv.smul (((s.ind τ).orbit_clm_smooth E v).comp_hom emb)
  simp only [t, smul_smul, ← Complex.ofReal_mul, ← map_mul, inv_mul_cancel, map_one,
    Complex.ofReal_one, one_smul] at smooth
  have sm : Smooth (fun m => τ.ρ (s.proj (j m)) (E v)) := smooth.comp_hom j
  simp only [hj] at sm
  exact ⟨⟨E v, sm⟩, rfl⟩

private lemma eval_good [FiniteDM.{0}] : s.IsEval τ (s.eval τ) := by
  obtain ⟨E, h⟩ := preEval d.toGeometry τ
  obtain ⟨L, hL⟩ := closedGraph_factor τ.sVal (fun _ _ => HilbRep.Smooth.ext) E
    (eval_lift d τ E h)
  have hex : ∃ A, s.IsEval τ A :=
    ⟨L, fun v => by
      obtain ⟨f, hf, hf'⟩ := h v
      exact ⟨f, hf, hf'.trans (hL v).symm⟩⟩
  rw [eval, dite_eq_left hex]
  exact hex.choose_spec

private lemma ex_sect [FiniteDM.{0}] (f : G → τ) (h : Smooth f)
    (ht : s.Transforms τ f) : ∃ v, s.sect τ v = f := by
  obtain ⟨v, hv⟩ := smooth_encode d.toGeometry ⟨_, h.continuous, ht⟩ h
  exact ⟨v, s.sect_of_encode_of_isEval τ (eval_good d τ) _ v hv.symm⟩

end Main

include d
variable [FiniteDM.{0}]

/-- Smooth induction for regular compact models. -/
public theorem sound_of_regular : s.Sound where
  isEval τ := eval_good d τ
  smooth_sect τ v := (s.ind τ).orbit_clm_smooth (τ.sVal.comp (s.eval τ)) v
  sect_dρs τ xs v := ((s.ind τ).leftItr_orbit_clm (τ.sVal.comp (s.eval τ)) v xs).symm
  exists_sect τ := ex_sect d τ
  frobenius τ σ T ht := by
    have hi : Function.Injective (s.sect τ) := by
      intro v w h
      obtain ⟨hv, ev⟩ := s.encode_sect_of_isEval τ (eval_good d τ) v
      obtain ⟨hw, ew⟩ := s.encode_sect_of_isEval τ (eval_good d τ) w
      apply HilbRep.Smooth.ext
      rw [← ev, ← ew]
      exact congrArg (s.encode τ) (Subtype.ext h)
    let F := ContinuousLinearMap.pi (fun g => T.comp (σ.sρ g))
    have hf (v) : ∃ w, s.sect τ w = F v := by
      apply ex_sect d τ _ (σ.orbit_clm_smooth T v)
      intro p g
      dsimp only
      rw [map_mul]
      exact ht p (σ.sρ g v)
    obtain ⟨L, hL⟩ := closedGraph_factor (ContinuousLinearMap.pi (s.sectAt τ)) hi F hf
    have e (v g) : s.sect τ (L v) g = T (σ.sρ g v) := congrFun (hL v) g
    refine ⟨L, fun g v => hi ?_, fun v => ?_⟩
    · funext x
      rw [e, sect_sρ, e, map_mul]
      rfl
    · rw [← sect_one, e, map_one]
      rfl

end OAI.NumberTheory.Langlands.IndSpec
