module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Kahler.ManifoldIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Measure

/-!
# Normalization on compact complex manifolds

Compare top cohomology by integration with its rational structure.
Core lemma: a rational chain integrates *some* unit-integral bump form
(with support near a regular value) to a rational number. This route only
requires the rank in top cohomology and absolute integration facts;
it doesn't require already knowing an explicit singular fundamental class.

Details:
* In matching real dimension, if a smooth map on a compact set
  has only nonsingular, interior points over p, then near p integration
  of pullbacks is given by an integer local degree. This follows
  by cutting off one branch at a time and using change of variables.
* For a smooth singular simplex this applies a.e., by Sard and
  nullity of the image of the boundary. For a whole chain,
  intersect these conull sets and take a bump form with integral 1
  supported near a good point (see `Normalization.chain_bump`).
* By detection of exactness and Stokes, manifold integration
  factors through cohomology; using rank one and existence of a unit
  integral, it characterizes the class. Since evaluating on any fixed
  cycle we could choose the particular bump above for the volume-one
  class, that class pairs rationally with all rational cycles.
  The result then follows by ordinary singular homology / cohomology
  duality.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Module
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Analytic
open Betti Form Kahler

/-- Rational normalization: integration on a compact connected complex
manifold agrees with the rational structure in top cohomology ("volume
one" corresponds to a rational vector). Here all forms are allowed; only
the top component matters. -/
def IntegrationNormalized : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Plots X] [CManifold X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : ℕ),
    PureDim X d → ∀ e : cohom ℚ X (2*d), e ≠ 0 →
    ∃ q : ℚ, q ≠ 0 ∧ ∀ α : Form X,
      integralClass (2*d) α = ((q : ℂ) * manifoldIntegral α) •
        (restrictSmooth ℂ X).H (2*d)
          ((Betti.post X (algebraMap ℚ ℂ).toAddMonoidHom).H (2*d) e)

namespace Normalization

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
  [T2Space X] [CompactSpace X] {n m : ℕ}

local notation "T" n:arg => Fin n → ℝ

/-- A smooth coordinate chart which integrates top forms positively. -/
def PositiveChart (e : RegChart .smooth X (T m)) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ e.source → ∀ α : Form X, α.SupportedIn K →
    manifoldIntegral α = ∫ t in e.target, Ext.eval timeVector (α.eval e.symm t)

lemma exists_positiveChart {x : X} (hx : HasDim x n) :
    ∃ e : RegChart .smooth X (T (2*n)), x ∈ e.source ∧ PositiveChart e := by
  obtain ⟨g,hg⟩ := hx
  rw [show 2*n = finrank ℝ (Cn n) by rw [real_dim, cn_dim]]
  obtain ⟨b,hb⟩ := exists_paired (Cn n)
  let l := coords b
  let e := (g.ofLE (Reg.le_hol .smooth)).trans (RegChart.ofHomeomorph l.toHomeomorph
    (fun _ => smoothAt_cle l) (fun _ => smoothAt_cle l.symm))
  have es : e.source = g.source := by
    change g.source ∩ (g ⁻¹' Set.univ) = g.source
    simp
  have et : l ⁻¹' e.target = g.target := by
    ext y
    change l y ∈ Set.univ ∧ l.symm (l y) ∈ g.target ↔ y ∈ g.target
    simp
  refine ⟨e,by rwa [es], fun K hk hs α ha => ?_⟩
  rw [es] at hs
  rw [manifoldIntegral_chart g hb hk hs ha, chartIntegral_eq_target b hk hs ha,
    ← (measurePreserving_coords l).setIntegral_preimage_emb l.toHomeomorph.measurableEmbedding, et]
  refine setIntegral_congr_fun g.open_target.measurableSet fun y hy => ?_
  have h : Tests ⊤ g.symm (l.symm (l y)) := by
    rw [l.symm_apply_apply]
    exact Tests.top (g.symm.smoothAt hy)
  change _ = Ext.eval _ (α.eval (g.symm ∘ l.symm) (l y))
  rw [α.eval_comp h (smoothAt_cle _), l.symm_apply_apply, l.symm.fderiv, Ext.eval_pull]
  exact congrArg (fun v => Ext.eval v _) (funext fun i =>
    l.eq_symm_apply.mpr (coords_basis b i))

lemma eval_time_pull (L : (T m) →L[ℝ] (T m)) (a : Ext (T m)) :
    Ext.eval timeVector (Ext.pull L a) = L.det • Ext.eval timeVector a := by
  let b := Pi.basisFun ℝ (Fin m)
  rw [show timeVector = ⇑b from funext fun i => (Pi.basisFun_apply _ _ i).symm, Ext.eval_pull,
    show (fun i => L (b i)) = L.toLinearMap ∘ b from rfl, eval_in_basis b,
    b.det_comp, b.det_self, mul_one]

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma pull_eval (e : RegChart .smooth X (T m))
    {f : (T m) → X} {x : T m} (hf : SmoothAt f x) (he : f x ∈ e.source) (α : Form X) :
    Ext.eval timeVector (α.eval f x) =
      (fderiv ℝ (e ∘ f) x).det • Ext.eval timeVector (α.eval e.symm (e (f x))) := by
  let g := e ∘ f
  have hg : SmoothAt g x := (e.smoothAt he).comp hf
  have h : e.symm ∘ g =ᶠ[𝓝 x] f := hf.continuousAt.eventually (e.eventually_left_inv he)
  rw [← α.eval_congr h, α.eval_comp (f := g) (t := x)
    (Tests.top (e.symm.smoothAt (e.map_source he))) hg, eval_time_pull]
  rfl

/-- Integration over S of forms pulled back along f is given locally near p
by an integer multiple of integration on X. -/
def DegreeOn (f : (T m) → X) (S : Set (T m)) (p : X) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ j : ℤ, ∀ K ⊆ U, IsCompact K → ∀ α : Form X, α.SupportedIn K →
    (∫ x in S, Ext.eval timeVector (α.eval f x)) = (j : ℂ) * manifoldIntegral α

variable {f : (T m) → X} {p : X} {e : RegChart .smooth X (T m)} {S : Set (T m)}

lemma degreeOn_branch (he : PositiveChart e) (hp : p ∈ e.source)
    (hS : MeasurableSet S) (hf : SmoothOn f S) (hm : MapsTo f S e.source)
    (hi : InjOn (e ∘ f) S) (hop : (e ∘ f) '' S ∈ 𝓝 (e p))
    (j : ℤ) (hsign : ∀ x ∈ S,
      (j : ℝ) * |(fderiv ℝ (e ∘ f) x).det| = (fderiv ℝ (e ∘ f) x).det) :
    DegreeOn f S p := by
  refine ⟨_, inter_mem (e.open_source.mem_nhds hp) ((e.continuousAt hp) hop), j,
    fun K hs hk α ha => ?_⟩
  have hsub : (e ∘ f) '' S ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hm hx)
  rw [he K hk (hs.trans inter_subset_left) α ha,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hsub]
  · rw [integral_image_eq_integral_abs_det_fderiv_smul _ hS
      (fun x hx => ((e.smoothAt (hm hx)).comp (hf hx)).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hi,
      ← integral_const_mul]
    refine setIntegral_congr_fun hS fun x hx => ?_
    rw [pull_eval e (hf hx) (hm hx), ← hsign x hx, mul_smul,
      Int.cast_smul_eq_zsmul, zsmul_eq_mul, hsign x hx]
    rfl
  · intro y hy
    rw [ha.chart e y hy.1 (by rintro ⟨z,hz,rfl⟩; exact hy.2 (hs hz).2), map_zero]

private lemma eventual_sign {x : T m} {d : (T m) → ℝ} (h : ContinuousAt d x)
    (hne : d x ≠ 0) : ∃ j : ℤ, ∀ᶠ y in 𝓝 x, (j : ℝ) * |d y| = d y := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact ⟨-1, (h.eventually (gt_mem_nhds hneg)).mono (fun _ hy => by simp [abs_of_neg hy])⟩
  · exact ⟨1, (h.eventually (lt_mem_nhds hpos)).mono (fun _ hy => by simp [abs_of_pos hy])⟩

lemma isolate_branch (he : PositiveChart e) (hf : SmoothOn f S)
    {x : T m} (hx : x ∈ interior S) (hp : f x ∈ e.source)
    (hd : (fderiv ℝ (e ∘ f) x).det ≠ 0) :
    ∃ V ⊆ S, IsOpen V ∧ x ∈ V ∧ InjOn f (closure V) ∧ DegreeOn f V (f x) := by
  have hg := hf (interior_subset hx)
  let g := e ∘ f
  have hc := ((e.smoothAt hp).comp hg).contDiffAt
  have hstr : HasStrictFDerivAt g
      ((fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hd).toContinuousLinearMap x :=
    hc.hasStrictFDerivAt (by simp)
  let l := hstr.toOpenPartialHomeomorph g
  obtain ⟨j,hj⟩ := eventual_sign
    (ContinuousLinearMap.continuous_det.continuousAt.comp (hc.continuousAt_fderiv (by simp))) hd
  obtain ⟨V,hV,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (mem_interior_iff_mem_nhds.mp hx)
      (inter_mem (hg.continuousAt (e.open_source.mem_nhds hp))
        (inter_mem (l.open_source.mem_nhds hstr.mem_toOpenPartialHomeomorph_source) hj)))
  have hv : interior V ⊆ S := fun _ hy => (hsub (interior_subset hy)).1
  have hi : InjOn g V := l.injOn.mono fun _ hy => (hsub hy).2.2.1
  have hi' : InjOn f V := fun _ hu _ hw h => hi hu hw (congrArg e h)
  refine ⟨_, hv, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV,
    hi'.mono (closure_minimal interior_subset hcl), ?_⟩
  have hop : g '' interior V ∈ 𝓝 (g x) := by
    rw [← hstr.map_nhds_eq_of_equiv]
    exact image_mem_map (interior_mem_nhds.mpr hV)
  exact degreeOn_branch he hp isOpen_interior.measurableSet (hf.mono hv)
    (fun _ hy => (hsub (interior_subset hy)).2.1)
    (hi.mono interior_subset) hop j (fun _ hy => (hsub (interior_subset hy)).2.2.2)

lemma degreeOn_of_not_mem (hS : IsCompact S) (hf : SmoothOn f S) (hp : p ∉ f '' S) :
    DegreeOn f S p := by
  have hopen := (hS.image_of_continuousOn hf.continuousOn).isClosed.isOpen_compl
  refine ⟨_, hopen.mem_nhds hp, 0, fun K hs _ α ha => ?_⟩
  rw [Int.cast_zero, zero_mul]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have h := ha (f x) (fun h => (hs h) ⟨x,hx,rfl⟩)
  rw [h.eval, eval_zero, map_zero]

lemma degreeOn_of_regular (he : PositiveChart e) (hp : p ∈ e.source)
    (hS : IsCompact S) (hf : SmoothOn f S)
    (hr : ∀ x ∈ S, f x = p → x ∈ interior S ∧ (fderiv ℝ (e ∘ f) x).det ≠ 0) :
    DegreeOn f S p := by
  induction hn : (S ∩ f ⁻¹' {p}).ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : p ∈ f '' S
    swap; · exact degreeOn_of_not_mem hS hf h
    have hiso (x : T m) (hx : x ∈ S) (ex : f x = p) :
        ∃ V ⊆ S, IsOpen V ∧ x ∈ V ∧ InjOn f (closure V) ∧ DegreeOn f V p := by
      obtain ⟨hx',hd⟩ := hr x hx ex
      rw [← ex]
      exact isolate_branch he hf hx' (by rwa [ex]) hd
    have hfin : (S ∩ f ⁻¹' {p}).Finite := by
      apply (hS.of_isClosed_subset (hf.continuousOn.preimage_isClosed_of_isClosed
        hS.isClosed isClosed_singleton) inter_subset_left).finite
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      rintro y ⟨hy,ey⟩
      obtain ⟨V,_,ho,hv,hi,_⟩ := hiso y hy ey
      refine ⟨_,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hv,hy,ey⟩)⟩
      rintro z ⟨hz,_,ez⟩
      exact hi (subset_closure hz) (subset_closure hv) (Eq.trans ez (Eq.symm ey))
    obtain ⟨x,hx,ex⟩ := h
    obtain ⟨V,hv,ho,hxv,hi,hvdeg⟩ := hiso x hx ex
    have hlt : ((S \ V) ∩ f ⁻¹' {p}).ncard < n := by
      rw [← hn]
      exact ncard_lt_ncard ⟨inter_subset_inter_left _ sdiff_subset,
        fun h => (h (show x ∈ S ∩ _ from ⟨hx,ex⟩)).1.2 hxv⟩ hfin
    have hrest : DegreeOn f (S \ V) p := by
      refine ih _ hlt (hS.inter_right ho.isClosed_compl) (hf.mono sdiff_subset) ?_ rfl
      rintro y ⟨hy,hy'⟩ ey
      obtain ⟨hy,hd⟩ := hr _ hy ey
      have : y ∈ interior Vᶜ := by
        rw [interior_compl]
        intro hc
        exact hy' (hi hc (subset_closure hxv) (ey.trans ex.symm) ▸ hxv)
      refine ⟨?_,hd⟩
      rw [sdiff_eq, interior_inter]
      exact ⟨hy,this⟩
    obtain ⟨_,hu,k,hk⟩ := hrest
    obtain ⟨_,hw,j,hj⟩ := hvdeg
    refine ⟨_,inter_mem hu hw,k+j,fun K hsub hK α ha => ?_⟩
    rw [Int.cast_add, add_mul, ← hk _ (hsub.trans inter_subset_left) hK α ha,
      ← hj _ (hsub.trans inter_subset_right) hK α ha, setIntegral_sdiff ho.measurableSet _ hv,
      sub_add_cancel]
    exact ContinuousOn.integrableOn_compact hS
      ((Ext.eval _).continuous_of_finiteDimensional.comp_continuousOn
        (fun _ hy => (α.contDiffAt_eval (Tests.top (hf hy))).continuousAt.continuousWithinAt))

/-- Almost every point satisfies the regularity hypothesis. -/
lemma ae_degreeOn (he : PositiveChart e) (hf : SmoothOn f (ordered m)) :
    ∀ᵐ y ∂volume, y ∈ e.target → DegreeOn f (ordered m) (e.symm y) := by
  let g := e ∘ f
  let S := ordered m ∩ f ⁻¹' e.source
  have hd : ∀ x ∈ S, DifferentiableAt ℝ g x :=
    fun x hx => ((e.smoothAt hx.2).comp (hf hx.1)).differentiableAt
  have hfro : volume (g '' (S ∩ frontier (ordered m))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (fun x hx => (hd x hx.1).differentiableWithinAt)
      (measure_mono_null inter_subset_right ((convex_ordered m).addHaar_frontier volume))
  have hcrit : volume (g '' {x ∈ S | (fderiv ℝ g x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun x hx => (hd x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  filter_upwards [compl_mem_ae_iff.mpr hfro, compl_mem_ae_iff.mpr hcrit] with y h₁ h₂ hy
  apply degreeOn_of_regular he (e.map_target hy) (isCompact_ordered _) hf
  intro x hx ex
  have hs : x ∈ S := ⟨hx, show f x ∈ _ from ex.symm ▸ e.map_target hy⟩
  have ey : g x = y := (congrArg e ex).trans (e.right_inv hy)
  exact ⟨by_contra fun h => h₁ ⟨x,⟨hs,subset_closure hx,h⟩,ey⟩,
    fun h => h₂ ⟨x,⟨hs,h⟩,ey⟩⟩

lemma ae_chain (he : PositiveChart e)
    (c : (SS.frame (smoothSing X)).gen m →₀ ℚ) :
    ∀ᵐ y ∂volume, y ∈ e.target → ∃ U ∈ 𝓝 (e.symm y), ∃ q : ℚ,
      ∀ K ⊆ U, IsCompact K → ∀ α : Form X, α.SupportedIn K →
        (SS.frame (smoothSing X)).evalL ℚ (integralCochain m α) c =
          (q : ℂ) * manifoldIntegral α := by
  induction c using Finsupp.induction_linear with
  | zero =>
    exact .of_forall fun _ _ => ⟨_,univ_mem,0,fun _ _ _ _ _ => by simp⟩
  | add a b ha hb =>
    filter_upwards [ha,hb] with y h₁ h₂ hy
    obtain ⟨_,hu,q,hq⟩ := h₁ hy
    obtain ⟨_,hv,r,hr⟩ := h₂ hy
    refine ⟨_,inter_mem hu hv,q+r,fun K hs hk α h => ?_⟩
    rw [map_add, hq K (hs.trans inter_subset_left) hk α h, hr K (hs.trans inter_subset_right) hk α h,
      Rat.cast_add, add_mul]
  | single s a =>
    filter_upwards [ae_degreeOn he (smoothSing_smoothSimplex s).smoothOn_extension] with y h hy
    obtain ⟨_,hu,j,hj⟩ := h hy
    refine ⟨_,hu,a * j,fun K hs hk α h => ?_⟩
    rw [Frame.evalL_single]
    change a • integrate (n := m) s α = _
    erw [integrate_def, orderedIntegral, hj K hs hk α h, Rat.smul_def,
      Rat.cast_mul, Rat.cast_intCast, mul_assoc]

variable {i j : ℤ}

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma d_top (hd : PureDim X n) {α : Form X} (h : α.HasDeg (2*n)) : d α = 0 :=
  h.d.eq_zero_of_dim fun x _ => ⟨_,hd x,by omega⟩

/-- Any rational chain gives rational evaluation on some top form of integral one. -/
theorem chain_bump [Nonempty X] (hd : PureDim X n) (hi : i = 2*n)
    (c : (SS.frame (smoothSing X)).gen i →₀ ℚ) :
    ∃ β : Form X, β.HasDeg (2*n) ∧ manifoldIntegral β = 1 ∧
      ∃ q : ℚ, (SS.frame (smoothSing X)).evalL ℚ (integralCochain i β) c = q := by
  obtain rfl : i = ((2*n : ℕ) : ℤ) := by omega
  let x := Classical.arbitrary X
  obtain ⟨e,hx,he⟩ := exists_positiveChart (hd x)
  have : ∃ᵐ y ∂volume, y ∈ e.target := frequently_ae_iff.mpr
    (e.open_target.measure_pos volume ⟨_,e.map_source hx⟩).ne'
  obtain ⟨y,hy,h⟩ := (this.and_eventually (ae_chain he c)).exists
  obtain ⟨_,hu,q,hq⟩ := h hy
  obtain ⟨K,hs,hk,β,hβ,hb,eq⟩ := exists_manifoldIntegral_one hd hu
  exact ⟨β,hβ,eq,q,by rw [hq K hs hk β hb,eq,mul_one]⟩

lemma eval_bump [Nonempty X] (hd : PureDim X n) (h : 2*(n : ℤ) + j = 0)
    (b : ((SS.frame (smoothSing X)).chain ℚ).H j) :
    ∃ β : Form X, β.HasDeg (2*n) ∧ manifoldIntegral β = 1 ∧
      ∃ q : ℚ, (SS.frame (smoothSing X)).evalH ℚ h (integralClass (2*n) β) b = q := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj b
  obtain ⟨β,hβ,eq,q,hq⟩ := chain_bump hd rfl ((SS.frame (smoothSing X)).chainEq _ h c)
  exact ⟨β,hβ,eq,q,(Frame.evalH_cl _ _ h (cycle_integralCochain _ (d_top hd hβ)) hc).trans hq⟩

lemma integral_zero (detect : IntegralClassDetects) (hd : PureDim X n) {α : Form X}
    (h : integralClass (2*n) α = 0) : manifoldIntegral α = 0 := by
  have := CManifold.metrizableSpace_of_lindelof X
  have hp := hasDeg_proj (2*n) α
  obtain ⟨β,eq⟩ := detect X _ _ hp (d_top hd hp) ((integralClass_proj_self _ _).trans h)
  rw [← manifoldIntegral_top hd, ← eq, manifoldIntegral_stokes]

lemma class_eq_integral_smul (detect : IntegralClassDetects) (hd : PureDim X n)
    (hr : finrank ℂ ((smoothCochain ℂ X).H (2*n)) = 1)
    {β : Form X} (hβ : β.HasDeg (2*n)) (hb : manifoldIntegral β = 1)
    (α : Form X) :
    integralClass (2*n) α = manifoldIntegral α • integralClass (2*n) β := by
  have hne : integralClass (2*n) β ≠ 0 :=
    fun hz => one_ne_zero (hb.symm.trans (integral_zero detect hd hz))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hr (integralClass (2*n) α)
  have h : manifoldIntegral (proj (2*n) α - c • β) = 0 := integral_zero detect hd (by
    rw [integralClass_sub _ (d_top hd (hasDeg_proj _ _)) (d_top hd (hβ.smul _)),
      integralClass_proj_self, integralClass_smul _ (d_top hd hβ), hc, sub_self])
  rw [map_sub, manifoldIntegral_top hd, map_smul, hb, smul_eq_mul, mul_one, sub_eq_zero] at h
  rw [h,hc]

/-- Volume-one forms evaluate to rational numbers on every rational cycle. -/
lemma rational_eval [Nonempty X] (detect : IntegralClassDetects) (hd : PureDim X n)
    (hr : finrank ℂ ((smoothCochain ℂ X).H (2*n)) = 1)
    {α : Form X} (ha : manifoldIntegral α = 1)
    (h : 2*(n : ℤ) + j = 0)
    (b : ((SS.frame (smoothSing X)).chain ℚ).H j) :
    ∃ q : ℚ, (SS.frame (smoothSing X)).evalH ℚ h (integralClass (2*n) α) b = q := by
  obtain ⟨β,hβ,hb,q,hq⟩ := eval_bump hd h b
  rw [class_eq_integral_smul detect hd hr hβ hb α, ha, one_smul]
  exact ⟨q,hq⟩

variable {K : SSet.{0}}

lemma evalH_post (h : i + j = 0) (a : (SS.cochain ℚ K).H i)
    (b : ((SS.frame K).chain ℚ).H j) :
    (SS.frame K).evalH ℚ h ((SS.post K (algebraMap ℚ ℂ).toAddMonoidHom).H i a) b =
      ((SS.frame K).evalH ℚ h a b : ℂ) := by
  have hm := (SS.frame K).map_pairH AddMonoidHom.smul.flip AddMonoidHom.smul.flip
    (algebraMap ℚ ℂ).toAddMonoidHom (.id ℚ) (algebraMap ℚ ℂ).toAddMonoidHom (by
      intro x y
      exact map_rat_smul _ _ _) h a b
  rw [Frame.chainPost_id, Cx.Hom.id_H] at hm
  rw [Frame.evalH_def, Frame.evalH_def]
  exact hm.symm

lemma rational_colinear
    (hr : finrank ℂ ((SS.cochain ℂ K).H i) = 1)
    (h : i + j = 0) (hinj : Function.Injective ((SS.frame K).evalH (A := ℚ) ℚ h))
    {a : (SS.cochain ℚ K).H i} (ha : a ≠ 0)
    {b : (SS.cochain ℂ K).H i} (hb : ∀ c, ∃ q : ℚ, (SS.frame K).evalH ℚ h b c = q) :
    ∃ r : ℚ, (r : ℂ) • (SS.post K (algebraMap ℚ ℂ).toAddMonoidHom).H i a = b := by
  obtain ⟨c,hc⟩ : ∃ c, (SS.frame K).evalH ℚ h a c ≠ 0 := by
    by_contra! hh
    apply ha
    apply hinj
    rw [map_zero]
    exact LinearMap.ext hh
  have hc' : ((SS.frame K).evalH ℚ h a c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc
  have hne : (SS.post K (algebraMap ℚ ℂ).toAddMonoidHom).H i a ≠ 0 := fun hz => hc' (by
    rw [← evalH_post, hz, map_zero]; rfl)
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hr b
  obtain ⟨q,hq⟩ := hb c
  refine ⟨q / (SS.frame K).evalH ℚ h a c, ?_⟩
  have hq' : (q : ℂ) = z * ((SS.frame K).evalH ℚ h a c : ℂ) := by
    rw [← hq, ← hz, ← evalH_post, Frame.evalH_def, Frame.evalH_def]
    exact Frame.pairH_smul_left _ _ (fun z x y => smul_comm y z x) _ z _ c
  rw [Rat.cast_div, hq', mul_div_cancel_right₀ _ hc', hz]

end Normalization

open TopologicalSpace

theorem IntegrationNormalized.of_inputs
    (detect : IntegralClassDetects) (rank : ManifoldTopRank)
    (hinj : ∀ (K : SSet.{0}) (i : ℤ),
      Function.Injective ((SS.frame K).evalH (A := ℚ) ℚ (add_neg_cancel i)))
    (hq : ∀ (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] [Plots X]
      [CManifold X] [MetrizableSpace X], (restrictSmooth A X).Qiso) :
    IntegrationNormalized := by
  intro X _ _ _ _ _ _ d hd e he
  have := CManifold.metrizableSpace_of_lindelof X
  have hr : finrank ℂ ((smoothCochain ℂ X).H (2*d)) = 1 := by
    let l := LinearEquiv.ofBijective
      ((restrictSmooth ℂ X).HLinear (restrictSmooth_linear ℂ) (2*d))
      (hq ℂ X _)
    rw [← l.finrank_eq]
    exact rank X d hd ℂ
  have hne : (restrictSmooth ℚ X).H (2*d) e ≠ 0 :=
    fun hz => he ((hq ℚ X _).1 (by rw [map_zero,hz]))
  obtain ⟨_,_,_,β,hβ,_,hb⟩ := exists_manifoldIntegral_one hd
    (univ_mem (f := 𝓝 (Classical.arbitrary X)))
  obtain ⟨q,eq⟩ := Normalization.rational_colinear hr (add_neg_cancel _) (hinj _ _) hne
    (Normalization.rational_eval detect hd hr hb _)
  refine ⟨q,?_,fun α => ?_⟩
  · rintro rfl
    rw [Rat.cast_zero, zero_smul] at eq
    exact one_ne_zero (hb.symm.trans (Normalization.integral_zero detect hd eq.symm))
  · rw [Normalization.class_eq_integral_smul detect hd hr hβ hb α,
      ← eq, mul_comm (q : ℂ), mul_smul, ← AddMonoidHom.comp_apply,
      ← Cx.Hom.comp_H, ← restrictSmooth_post, Cx.Hom.comp_H]
    rfl

end OAI.NumberTheory.Transcendence.Analytic
