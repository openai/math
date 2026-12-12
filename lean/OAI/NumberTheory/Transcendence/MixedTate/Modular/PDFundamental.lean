module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PDSmooth
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain

/-!
# Integral on a fundamental domain

Manifold integration of a form on a curve can be computed on
a measurable parameter domain taking each point of interest
exactly once. Apply to modular curves.
-/

@[expose] public section
noncomputable section

open Set Topology Module MeasureTheory

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Form

lemma volume_coords : coordMeasure (coords Complex.basisOneI) = volume := by
  have e : (coords Complex.basisOneI).toLinearMap = Complex.basisOneI.equivFun.toLinearMap := by
    refine Complex.basisOneI.ext (fun i => ?_)
    change coords _ _ = Complex.basisOneI.equivFun _
    rw [coords_basis]
    ext j; fin_cases i <;> fin_cases j <;> simp
  have g : ⇑(coords Complex.basisOneI).symm = ⇑Complex.measurableEquivPi.symm := by
    funext t
    apply (coords Complex.basisOneI).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change _ = (coords Complex.basisOneI).toLinearMap _
    rw [e]
    exact (Complex.measurableEquivPi.apply_symm_apply t).symm
  rw [coordMeasure,g]
  exact Complex.volume_preserving_equiv_pi.symm.map_eq

lemma pairedOneI : Paired Complex.basisOneI := by
  intro i j hi hj
  have e : i = 0 := by omega
  have d : j = 1 := by omega
  simp [e,d,J_apply]

section

variable {X : Type} [TopologicalSpace X] [Plots X]
    [CManifold X] [T2Space X] [CompactSpace X]
  (dim : PureDim X 1)
  {W : Set ℂ} (mw : MeasurableSet W)
  {p : ℂ → X} (hp : ∀ t ∈ W, HolAt p t) (hi : InjOn p W)
  {α : Form X}

include dim mw hp hi

private lemma chart_piece (s : α.SupportedIn (p '' W)) {n m : ℕ} {K : Set X}
    (e : Chart X (Cn n)) {b : Basis (Fin m) ℝ (Cn n)} (hb : Paired b)
    (ck : IsCompact K) (sub : K ⊆ e.source) (h : α.SupportedIn K) :
    manifoldIntegral α = localIntegral Complex.basisOneI W (α.eval p) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · have z : α = 0 := Form.ext_of_eqAt fun y _ => h y (notMem_empty _)
    simp [z,localIntegral]
  have hm : m = 2 := by
    have r := finrank_eq_card_basis b
    have := pure_n dim e (e.map_source (sub hx))
    rw [real_dim, cn_dim,Fintype.card_fin] at r
    omega
  subst m
  let U := W ∩ p ⁻¹' e.source
  have mu : MeasurableSet U := by
    have hU : U = W ∩ interior (p ⁻¹' e.source) := by
      refine Subset.antisymm (fun t ht => ⟨ht.1, ?_⟩) (inter_subset_inter_right _ interior_subset)
      exact mem_interior_iff_mem_nhds.mpr
        ((hp t ht.1).continuousAt (e.open_source.mem_nhds ht.2))
    rw [hU]
    exact mw.inter isOpen_interior.measurableSet
  let f := e ∘ p
  have hf (t) (ht : t ∈ U) : HolAt f t := (e.regAt ht.2).comp (hp t ht.1)
  have fi : InjOn f U := fun _ ht _ hr he => hi ht.1 hr.1 (e.injOn ht.2 hr.2 he)
  have hd t (ht : t ∈ U) := (hf t ht).analyticAt.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [manifoldIntegral_chart e hb ck sub h, chartIntegral_eq_target b ck sub h]
  calc
    _ = localIntegral b (f '' U) (α.eval e.symm) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet
        (image_subset_iff.mpr (fun _ ht => e.map_source ht.2)) (fun y hy => ?_)
      rw [ZeroAt.eval_eq_zero (s _ ?_),map_zero]
      rintro ⟨t,ht,he⟩
      exact hy.2 ⟨t,⟨ht,mem_preimage.mpr (he.symm ▸ e.map_target hy.1)⟩,
        (congrArg e he).trans (e.right_inv hy.1)⟩
    _ = localIntegral Complex.basisOneI U (α.eval p) := by
      rw [localIntegral_change pairedOneI hb mu
        (fun t ht => (hd t ht).hasFDerivWithinAt) _ fi]
      · refine setIntegral_congr_fun mu fun t ht => ?_
        dsimp only
        have test : Tests ⊤ e.symm (f t) := Tests.top (e.symm.smoothAt (e.map_source ht.2))
        have ev : e.symm ∘ f =ᶠ[nhds t] p :=
          (hp _ ht.1).continuousAt.eventually (e.eventually_left_inv ht.2)
        rw [← (hd t ht).fderiv,
          ← α.eval_comp test (hf _ ht).smoothAt, α.eval_congr ev]
      · intro t ht v
        rw [J_apply,J_apply]
        exact map_smul (fderiv ℂ f t) _ _
    _ = _ := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mw inter_subset_left
        (fun t ht => ?_)).symm
      rw [ZeroAt.eval_eq_zero (h _ (fun hh => ht.2 ⟨ht.1,sub hh⟩)),map_zero]

theorem manifoldIntegral_param (s : α.SupportedIn (p '' W))
    (hint : IntegrableOn (fun t => Ext.eval Complex.basisOneI (α.eval p t)) W) :
    manifoldIntegral α = ∫ t in W, Ext.eval Complex.basisOneI (α.eval p t) := by
  obtain ⟨I,inst,P,h⟩ := exists_patches X
  rw [← Patch.sum_cut P h α,map_sum]
  simp only [eval_sum,map_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [chart_piece dim mw hp hi ((P i).cut_supported s)
      (P i).e (P i).paired (P i).compact (P i).sub ((P i).supported_cut α),
      localIntegral,volume_coords]
  · intro i _
    refine hint.norm.mono' (ContinuousOn.aestronglyMeasurable ?_ mw) ?_
    · intro t ht
      exact ((Ext.eval _).continuous_of_finiteDimensional.continuousAt.comp
        (((P i).cut α).smoothAt_eval (Tests.top (hp _ ht).smoothAt)).continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem mw] with t ht
      rw [(P i).eval_cut _ (hp t ht).smoothAt,map_smul,norm_smul,Complex.norm_real,
        Real.norm_of_nonneg ((P i).nonneg_q _)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((Finset.single_le_sum
        (f := fun j => (P j).q (p t)) (fun j _ => (P j).nonneg_q _)
        (Finset.mem_univ i)).trans_eq (h _))

end
end OAI.NumberTheory.Transcendence.Analytic.Kahler

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
open Analytic Kahler Form Rankin UpperHalfPlane CongruenceSubgroup

variable {M : ℕ} (S : CurveModel M) (F : SiegelDomain (Gamma1 M))

lemma injOn_ub : InjOn S.ub F.carrier := by
  intro x hx y hy e
  obtain ⟨g,hg,h⟩ := S.ub_eq_iff.mp e
  have he : (⟨g,hg⟩ : Gamma1 M) = 1 :=
    (F.unique x).unique (h.symm ▸ hy) (by simpa)
  have : g = 1 := congrArg Subtype.val he
  rwa [this, one_smul] at h

lemma image_ub : S.ub '' F.carrier = Set.range S.inc.pt := by
  rw [← S.range_ub]
  refine Subset.antisymm (image_subset_range ..) ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,hg,_⟩ := F.unique x
  exact ⟨_,hg,S.ub_gamma g.property x⟩

/-- Hyperbolic density associated to a differential form. -/
def density (α : Form (S.Y.pt Qc)) (z : ℍ) : ℂ :=
  z.im ^ 2 • Ext.eval Complex.basisOneI (α.eval (S.u ∘ ofComplex) z)

lemma tests_u (z : ℍ) : Tests ⊤ (S.u ∘ ofComplex) (z : ℂ) :=
  Tests.top (((S.chart_u_upper _).iso.comp (chart_ofComplex z.im_pos).iso).holAt.smoothAt)

lemma eval_onOpen (κ : Form (S.X.pt Qc)) (z : ℍ) :
    (S.onOpen κ).eval (S.u ∘ ofComplex) z = κ.eval S.ubC z :=
  eval_pullGlobal (S.tests_u _).smoothAt

lemma density_continuous (α : Form (S.Y.pt Qc)) : Continuous (S.density α) :=
  (continuous_im.pow 2).smul ((Ext.eval _).continuous_of_finiteDimensional.comp
    (continuous_iff_continuousAt.mpr fun _ =>
      (α.smoothAt_eval (S.tests_u _)).continuousAt.comp continuous_coe.continuousAt))

lemma manifoldIntegral_density {κ : Form (S.X.pt Qc)} (ha : S.Away κ)
    (hint : IntegrableOn (S.density (S.onOpen κ)) F.carrier) :
    manifoldIntegral κ = ∫ z in F.carrier, S.density (S.onOpen κ) z := by
  let f (t : ℂ) := Ext.eval Complex.basisOneI (κ.eval S.ubC t)
  have e : S.density (S.onOpen κ) = fun z : ℍ => z.im ^ 2 • f z :=
    funext fun z => by rw [density,eval_onOpen]
  rw [e, Rankin.coe_setIntegral F.measurableSet f]
  rw [e, Rankin.coe_integrableOn_iff F.measurableSet f] at hint
  refine manifoldIntegral_param S.pureDim_X
    (measurableEmbedding_coe.measurableSet_image' F.measurableSet) ?_ ?_ ?_ hint
  · rintro _ ⟨z,-,rfl⟩
    exact (S.ubIso z).holAt
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ h
    rw [ubC_coe,ubC_coe] at h
    exact congrArg _ (S.injOn_ub F hz hw h)
  · rw [← image_comp, show S.ubC ∘ _ = S.ub from funext (S.ubC_coe), image_ub]
    intro x hx
    obtain ⟨i,rfl⟩ := S.range_bd.symm.subset hx
    exact (ha.van i).self_of_nhds

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
