module
public import OAI.Yamabe.Monopole.MaximumControl
public import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Monopole.GaugeCoercive
import OAI.Yamabe.Monopole.SpinPositive
import OAI.Yamabe.Manifolds.Bundle.MixedCurvature
import OAI.Yamabe.Manifolds.Lie.Bracket
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Manifolds.Alternating.Isometry
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.Bundle.FamilyCurvature
import OAI.Yamabe.Monopole.SpinFull
import Mathlib.Tactic.Module

namespace OAI

/-!
The moment inequality gives quartic coercivity. The positive-spin projection of the curvature
controls interpolation and yields uniform estimates over compact parameter spaces.
-/

public section
noncomputable section
open Yamabe.Manifolds
open Filter
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Equation X} {x : X} {C : ℝ}

private theorem momentBound_spec :
    1 ≤ momentBound ∧ ∀ v : Spinor,
      ‖v‖^4 ≤ momentBound * ‖Spinor.moment v‖^2 ∧
      ‖Spinor.moment v‖ ≤ momentBound * ‖v‖^2 := by
  obtain ⟨C, hc, h⟩ := Spinor.moment_bounds
  have hc' : C ≤ C^2 := le_self_pow₀ hc (by decide)
  unfold momentBound
  apply Classical.epsilon_spec (p := fun D : ℝ =>
    1 ≤ D ∧ ∀ v : Spinor,
      ‖v‖^4 ≤ D * ‖Spinor.moment v‖^2 ∧ ‖Spinor.moment v‖ ≤ D * ‖v‖^2)
  refine ⟨C^2, hc.trans hc', fun v => ⟨?_, ?_⟩⟩
  · rw [show 4=2*2 from rfl, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (h v).1 _
  · exact (h v).2.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))

theorem one_le_momentBound : 1 ≤ momentBound := momentBound_spec.1

theorem coercive_moment (h : q.prescription x = Spinor.moment) :
    q.Coercive momentBound x := by
  intro v
  rw [h, real_inner_self_eq_norm_sq]
  exact ((momentBound_spec.2 v).1).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem growth_moment (h : q.prescription x = Spinor.moment) :
    q.Growth momentBound x := by
  intro v
  rw [h]
  exact ((momentBound_spec.2 v).2).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans one_le_momentBound))

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {P : Bundle X SO4} {θ : Solder X E4} {α α₀ α₁ : Connection X SO4}

theorem SpinControl.congr (h : SpinControl P θ α₀ C x)
    (ha : α =ᶠ[𝓝 x] α₀) : SpinControl P θ α C x := by
  constructor
  · unfold spinDifference
    rw [ha.eq_of_nhds]
    exact h.diff
  · have hc : P.curvature α x = P.curvature α₀ x :=
      Bundle.curvatureWithin_congr (Set.mem_univ x) (by rwa [nhdsWithin_univ])
    unfold spinCurvature
    rw [hc]
    exact h.scalar

private theorem pos_ad (a b : Lie SO4) :
    SO4.posProj (Lie.ad SO4 a b) = Lie.ad Sp1 (SO4.posProj a) (SO4.posProj b) := by
  have h := Spin4.rot.dLie_ad a b
  simp only [Spin4.dLie_rot_apply] at h
  rw [← h]
  have h' := (SmoothGroupHom.fst Sp1 Sp1).dLie_ad a b
  rw [SmoothGroupHom.dLie_fst] at h'
  exact h'

private theorem norm_ad (a b : ImaginaryQuaternion) : ‖Lie.ad Sp1 a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  rw [← ImaginaryQuaternion.norm_quat, Sp1.quat_lie_ad]
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_mul, ImaginaryQuaternion.norm_quat, ImaginaryQuaternion.norm_quat]
  exact le_of_eq (by ring)

private theorem bound_delta {d : E4 →L[ℝ] ImaginaryQuaternion} {f : E4 →L[ℝ] ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hC : 1 ≤ C) (hd : ‖d‖ ≤ 2*C) (hf : ‖f‖ ≤ C)
    (a b : E4) :
    ‖f a • d b - f b • d a + (t * (t-1)) • Lie.ad Sp1 (d a) (d b)‖ ≤
      12 * C^2 * (‖a‖ * ‖b‖) := by
  have d_le (x : E4) : ‖d x‖ ≤ 2*C * ‖x‖ := d.le_of_opNorm_le hd x
  have f_le (x : E4) : ‖f x‖ ≤ C * ‖x‖ := f.le_of_opNorm_le hf x
  have t_le : ‖t * (t-1)‖ ≤ 1 := by
    rw [norm_mul, Real.norm_of_nonneg ht.1, Real.norm_of_nonpos (sub_nonpos.mpr ht.2)]
    nlinarith [sq_nonneg (t - 1/2)]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  rw [norm_smul, norm_smul, norm_smul]
  grw [f_le a, f_le b, t_le, norm_ad, d_le a, d_le b]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ E] in
private theorem spinCurvature_delta
    (hC : 1 ≤ C) (h₀ : ‖spinDifference P θ α₀ x‖ ≤ C) (h₁ : ‖spinDifference P θ α₁ x‖ ≤ C)
    (hP : P.RegularAt ⊤ x)
    (ha₀ : P.SmoothConnectionAt 1 α₀ x) (ha₁ : P.SmoothConnectionAt 1 α₁ x)
    {t : X → ℝ} (ht : SmoothAt 1 t x) (ht' : t x ∈ Set.Icc (0:ℝ) 1)
    (hd : ‖Manifolds.diff t x ∘L (θ x).inverse‖ ≤ C) :
    ‖spinCurvature P θ (fun y => α₀ y + t y • (α₁ y - α₀ y)) x -
      ((1-t x) • spinCurvature P θ α₀ x + t x • spinCurvature P θ α₁ x)‖ ≤ 12*C^2 := by
  let d := SO4.posProj ∘L (α₁ x - α₀ x) ∘L (θ x).inverse
  have hδ : ‖d‖ ≤ 2*C := by
    have : d = spinDifference P θ α₁ x - spinDifference P θ α₀ x := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [d, spinDifference, SO4.posProj, ContinuousLinearMap.comp_apply,
        sub_apply, ← map_sub]
      congr 1
      abel
    rw [this, two_mul]
    exact (norm_sub_le ..).trans (add_le_add h₁ h₀)
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Fin.prod_univ_two]
  apply le_of_eq_of_le _ (bound_delta ht' hC hδ hd (v 0) (v 1))
  congr 1
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, spinCurvature, Alternating.map_apply, Alternating.pull_apply, Bundle.curvature]
  rw [Bundle.curvatureWithin_mix_apply (Set.mem_univ x) uniqueDiffOnLeaves_univ (hP.of_le le_top) ha₀ ha₁ ht]
  rw [← SO4.posProj]
  simp only [map_add, map_sub, map_smul, d, diff, ContinuousLinearMap.comp_apply]
  rw [pos_ad]
  abel

private theorem conv_norm {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : V} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(1-t) • a + t • b‖ ≤ C := by
  have htp := ht.1
  have htm := sub_nonneg.mpr ht.2
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg htm, Real.norm_of_nonneg htp]
  linear_combination (1-t)*ha + t*hb

/-- Spin control along an interpolation with controlled cutoff derivative. -/
theorem SpinControl.mix (h₀ : SpinControl P θ α₀ C x) (h₁ : SpinControl P θ α₁ C x)
    (hC : 1 ≤ C)
    (hP : P.RegularAt ⊤ x)
    (ha₀ : P.SmoothConnectionAt 1 α₀ x) (ha₁ : P.SmoothConnectionAt 1 α₁ x)
    {t : X → ℝ} (ht : SmoothAt 1 t x) (ht' : t x ∈ Set.Icc (0:ℝ) 1)
    (hd : ‖Manifolds.diff t x ∘L (θ x).inverse‖ ≤ C)
    (ha : α =ᶠ[𝓝 x] fun y => α₀ y + t y • (α₁ y - α₀ y)) :
    SpinControl P θ α (13*C^2) x := by
  refine SpinControl.congr ?_ ha
  have hCc : C ≤ C^2 := le_self_pow₀ hC (by decide)
  have hCd : C ≤ 13*C^2 := by linear_combination hCc + 12*sq_nonneg C
  constructor
  · refine le_trans ?_ hCd
    apply le_of_eq_of_le _ (conv_norm h₀.diff h₁.diff ht')
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    simp only [spinDifference, ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, smul_apply, map_add, map_sub, map_smul]
    module
  · obtain ⟨r₀, hr₀, hc₀⟩ := h₀.scalar
    obtain ⟨r₁, hr₁, hc₁⟩ := h₁.scalar
    refine ⟨(1-t x) * r₀ + t x * r₁, ?_, ?_⟩
    · have ht0 := ht'.1
      have ht1 := sub_nonneg.mpr ht'.2
      linear_combination hCd + (1-t x)*hr₀ + t x*hr₁
    · have hc := conv_norm hc₀ hc₁ ht'
      have he := spinCurvature_delta hC h₀.diff h₁.diff hP ha₀ ha₁ ht ht' hd
      have hb := (norm_add_le ..).trans (add_le_add he (hc.trans hCc))
      refine (le_of_eq_of_le ?_ hb).trans (le_of_eq (by ring))
      congr 1
      module

variable {T : Type} [TopologicalSpace T] [Space T]

omit [RegularModel X ⊤] in
private theorem continuous_spin_aux {q : T → Equation X} (hq : RegularFamily P q)
    (t : T) (x : X)
    (hlc : P.ConnectionFamilyWithin 0 (fun t => (q t).solderForm.leviCivita P) Set.univ t x)
    (hc : ((P.ad.forms 2).pull Prod.snd).SmoothSectionWithin 0
      (fun z => P.curvature (q z.1).rotationConnection z.2) Set.univ (t,x)) :
    ContinuousAt (fun z : T × X =>
      max ‖spinDifference P (q z.1).solderForm (q z.1).rotationConnection z.2‖ ‖spinCurvature P (q z.1).solderForm (q z.1).rotationConnection z.2‖) (t,x) := by
  let TX := (tangentBundle X).pull (Prod.snd (α := T))
  let Q := P.pull (Prod.snd (α := T))
  let V := Q.push (OrthogonalAction.rot SO4 E4)
  let W := Q.push SO4.adPos
  have hV : V.Isometric := Bundle.isometric_push Q (fun g => (SO4.val g).norm_map)
  have hW : W.Isometric := Bundle.isometric_push Q SO4.norm_adPos
  have hi : (V.hom TX).SmoothSectionWithin 0 (fun z => ((q z.1).solderForm z.2).inverse) Set.univ (t,x) := by
    have hs := hq.solder t x (Set.mem_univ x)
    apply Bundle.SmoothSectionWithin.clm_inverse (P := TX) (Q := V) (hs.1.of_le le_top)
    exact hs.2.self_of_nhdsWithin (Set.mem_insert _ _)
  have hp : (Q.ad.hom W).SmoothSectionWithin 0 (fun _ => SO4.posProj) Set.univ (t,x) :=
    Bundle.smoothSectionWithin_intertwiner (fun y => SO4.posProj_Ad (Q.frame (t,x) y))
  apply ContinuousAt.sup
  · have hd := ((hq.alpha t x (Set.mem_univ x)).of_le le_top).sub hlc
    change (TX.hom Q.ad).SmoothSectionWithin _ _ Set.univ _ at hd
    exact Bundle.SmoothSectionAt.continuous_norm (hp.clm_comp (hd.clm_comp hi)) (hV.hom hW)
  · change (TX.alternatingTensors Q.ad 2).SmoothSectionWithin _ _ _ _ at hc
    refine Bundle.SmoothSectionAt.continuous_norm (hp.alternatingTensors_map (hi.alternatingTensors_pull hc)) ?_
    intro a b v
    change ‖Alternating.map (W.frame a b).toContinuousLinearMap
      (Alternating.pull (V.frame a b).symm.toContinuousLinearMap v)‖ = _
    rw [Alternating.norm_map_isometry (W.frame a b).toContinuousLinearMap (hW.norm_frame a b),
      Alternating.norm_pull_isometry (V.frame a b).symm.toContinuousLinearMap
        (V.frame a b).symm.surjective (hV.norm_frame_symm a b)]

/-- Compact families have uniform spin control. -/
theorem RegularFamily.exists_spinControl [CompactSpace X]
    {q : T → Equation X} (hq : RegularFamily P q) (hP : P.Regular ⊤)
    {k : Set T} (hk : IsCompact k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ k, ∀ x, SpinControl P (q t).solderForm (q t).rotationConnection C x := by
  let f (z : T × X) :=
    max ‖spinDifference P (q z.1).solderForm (q z.1).rotationConnection z.2‖ ‖spinCurvature P (q z.1).solderForm (q z.1).rotationConnection z.2‖
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    apply continuous_spin_aux hq t x
    · have hx := Set.mem_univ x
      exact ((hq.solder t x hx).of_le le_top).cFam_leviCivitaWithin 0 SO4.full hx uniqueDiffOnLeaves_univ (hP x)
    · have hx := Set.mem_univ x
      exact ((hq.alpha t x hx).of_le le_top).curvatureWithin 0 hx uniqueDiffOnLeaves_univ (hP x)
  obtain ⟨C, hC⟩ := ((hk.prod isCompact_univ).image hf).bddAbove
  refine ⟨max 1 C, le_max_left .., fun t ht x => ?_⟩
  have h : f (t,x) ≤ max 1 C :=
    (hC ⟨(t,x), ⟨ht, Set.mem_univ x⟩, rfl⟩).trans (le_max_right ..)
  exact SpinControl.of_curv (max_le_iff.mp h).1 (max_le_iff.mp h).2

end Yamabe.Monopole.Equation

end
end
end OAI
