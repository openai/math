module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Geo.Analytic.Integral

/-!
# Cube quadrature

Some convenience around integrals over cubes (`quad`).
Including holomorphic parameter dependence. Cf.
`OAI.NumberTheory.Transcendence.Geo.Analytic.Integral` for interval-integral
smooth differentiation (and for the proof here).
-/

public section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume

open MeasureTheory Set Filter Topology

variable {ι κ : Type*}

lemma mem_cube {t : ι → ℝ} :
    t ∈ cube ι ↔ ∀ i, t i ∈ Icc (0 : ℝ) 1 :=
  forall_and.symm

lemma select_cube {t : ι → ℝ} (h : t ∈ cube ι) (g : κ → ι) :
    t ∘ g ∈ cube κ :=
  ⟨fun _ ↦ h.1 _, fun _ ↦ h.2 _⟩

lemma compact_cube (ι : Type*) : IsCompact (cube ι) :=
  isCompact_Icc

lemma cplx_apply (t : ι → ℝ) (i : ι) : cplx t i = (t i : ℂ) :=
  rfl

lemma cplx_ccube {t : ι → ℝ} (ht : t ∈ cube ι) : cplx t ∈ ccube ι :=
  mem_image_of_mem _ ht

lemma select_ccube {t : ι → ℂ} (h : t ∈ ccube ι) (g : κ → ι) :
    t ∘ g ∈ ccube κ := by
  obtain ⟨_, h, rfl⟩ := h
  exact cplx_ccube (select_cube h g)

lemma continuous_cplx : Continuous (cplx (ι := ι)) :=
  continuous_pi fun _ ↦ Complex.continuous_ofReal.comp (continuous_apply _)

lemma compact_ccube (ι : Type*) : IsCompact (ccube ι) :=
  (compact_cube _).image continuous_cplx

lemma mem_ccube {t : ι → ℂ} :
    t ∈ ccube ι ↔ ∀ i, t i ∈ Complex.ofReal '' Icc 0 1 := by
  constructor
  · rintro ⟨_, h, rfl⟩ i
    exact mem_image_of_mem _ (mem_cube.mp h i)
  · intro h
    choose r hr e using h
    exact ⟨_, mem_cube.mpr hr, funext e⟩

variable [fin : Fintype ι] [Fintype κ]

lemma volume_cube (ι : Type*) [Fintype ι] : volume (cube ι) = 1 := by
  rw [Real.volume_Icc_pi]
  simp

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_cube_reindex (f : (ι → ℝ) → E) (e : ι ≃ κ) :
    (∫ t in cube κ, f (t ∘ e)) = ∫ t in cube ι, f t := by
  have h := volume_preserving_arrowCongr' e.symm (.refl ℝ) (.id _)
  have he : (MeasurableEquiv.arrowCongr' e.symm (.refl ℝ)) ⁻¹' cube ι = cube κ := by
    ext t
    rw [mem_preimage, mem_cube, mem_cube]
    exact Equiv.forall_congr_right (q := fun j ↦ t j ∈ Icc 0 1) e
  rw [← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), he]
  rfl

lemma integral_cube_merge (f : (ι → ℝ) × (κ → ℝ) → E) :
    (∫ t in cube (ι ⊕ κ), f (t ∘ Sum.inl, t ∘ Sum.inr)) =
      ∫ u in cube ι ×ˢ cube κ, f u := by
  have h := volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)
  have he : (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)) ⁻¹' (cube ι ×ˢ cube κ) =
      cube (ι ⊕ κ) := by
    ext t
    rw [mem_preimage, mem_prod, mem_cube, mem_cube, mem_cube, Sum.forall]
    rfl
  rw [← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), he]
  rfl

lemma integral_cube_unique [Unique ι] (f : ℝ → E) (i : ι) :
    (∫ t in cube ι, f (t i)) = ∫ t in (0:ℝ)..1, f t := by
  rw [Subsingleton.elim fin Unique.fintype]
  have h := volume_preserving_funUnique ι ℝ
  have he : MeasurableEquiv.funUnique ι ℝ ⁻¹' Icc 0 1 = cube ι := by
    ext t
    rw [mem_preimage, mem_cube, Unique.forall_iff]
    rfl
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), he,
    Unique.eq_default i]
  rfl

end

variable {f g : (ι → ℂ) → ℂ}

lemma integrable_cube (hf : ContinuousOn f (ccube ι)) :
    IntegrableOn (fun t ↦ f (cplx t)) (cube ι) :=
  (hf.comp continuous_cplx.continuousOn (mapsTo_image ..)).integrableOn_compact (compact_cube _)

lemma quad_congr (h : EqOn f g (ccube ι)) : quad f = quad g :=
  setIntegral_congr_fun (compact_cube _).measurableSet
    fun _ ht ↦ h (cplx_ccube ht)

lemma quad_const (c : ℂ) : quad (fun _ : ι → ℂ ↦ c) = c := by
  rw [quad, setIntegral_const, Measure.real, volume_cube, ENNReal.toReal_one, one_smul]

lemma quad_neg (f : (ι → ℂ) → ℂ) :
    quad (fun t ↦ -f t) = -quad f :=
  integral_neg _

lemma quad_add (hf : ContinuousOn f (ccube ι)) (hg : ContinuousOn g (ccube ι)) :
    quad (fun t ↦ f t + g t) = quad f + quad g :=
  integral_add (integrable_cube hf) (integrable_cube hg)

lemma quad_sum {α : Type*} {f : α → (ι → ℂ) → ℂ} (s : Finset α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (ccube ι)) :
    quad (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, quad (f i) :=
  integral_finsetSum _ fun i hi ↦ integrable_cube (hf i hi)

lemma quad_const_mul (c : ℂ) (f : (ι → ℂ) → ℂ) :
    quad (fun t ↦ c * f t) = c * quad f :=
  integral_const_mul ..

lemma quad_reindex (f : (ι → ℂ) → ℂ) (e : ι ≃ κ) :
    quad (fun t ↦ f (t ∘ e)) = quad f :=
  integral_cube_reindex (f ∘ cplx) e

lemma quad_unique [Unique ι] (f : ℂ → ℂ) (i : ι) :
    quad (fun t ↦ f (t i)) = ∫ t in (0 : ℝ)..1, f t :=
  integral_cube_unique (fun t ↦ f t) i

lemma quad_merge_mul (f : (ι → ℂ) → ℂ) (g : (κ → ℂ) → ℂ) :
    quad (fun t ↦ f (t ∘ Sum.inl) * g (t ∘ Sum.inr)) = quad f * quad g :=
  (integral_cube_merge (fun t ↦ f (cplx t.1) * g (cplx t.2))).trans
    (setIntegral_prod_mul (f ∘ cplx) (g ∘ cplx) _ _)

lemma quad_inl (f : (ι → ℂ) → ℂ) :
    quad (fun t : ι ⊕ κ → ℂ ↦ f (t ∘ Sum.inl)) = quad f := by
  simpa only [quad_const, mul_one] using quad_merge_mul f (fun _ : κ → ℂ ↦ 1)

lemma quad_inr (g : (κ → ℂ) → ℂ) :
    quad (fun t : ι ⊕ κ → ℂ ↦ g (t ∘ Sum.inr)) = quad g := by
  simpa only [quad_const, one_mul] using quad_merge_mul (fun _ : ι → ℂ ↦ 1) g

lemma quad_merge {f : (ι → ℂ) × (κ → ℂ) → ℂ}
    (hf : ContinuousOn f (ccube ι ×ˢ ccube κ)) :
    quad (fun t ↦ f (t ∘ Sum.inl, t ∘ Sum.inr)) = quad (fun s ↦ quad (fun t ↦ f (s, t))) := by
  have h : ContinuousOn (fun t ↦ f (cplx t.1, cplx t.2)) (cube ι ×ˢ cube κ) :=
    hf.comp (continuous_cplx.prodMap continuous_cplx).continuousOn
      (MapsTo.prodMap (mapsTo_image ..) (mapsTo_image ..))
  exact (integral_cube_merge _).trans (setIntegral_prod _
    (h.integrableOn_compact ((compact_cube _).prod (compact_cube _))))

/-! ## Differentiating -/

lemma eventually_fiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {s : Set Y} (hs : IsCompact s) {P : X × Y → Prop}
    (h : ∀ y ∈ s, ∀ᶠ z in 𝓝 (x, y), P z) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ s, P (x', y) :=
  Analytic.eventually_on_fiber hs (P := fun z ↦ P z.swap)
    (fun y hy ↦ continuous_swap.continuousAt.eventually (h y hy))

lemma eventually_fiber_set {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {u : Set Y} (hu : IsCompact u) {P : X × Y → Prop}
    (h : ∀ᶠ z in 𝓝ˢ (s ×ˢ u), P z) :
    ∀ᶠ x in 𝓝ˢ s, ∀ y ∈ u, P (x, y) :=
  eventually_nhdsSet_iff_forall.mpr fun _ hx ↦ eventually_fiber hu
    fun _ hy ↦ eventually_nhdsSet_iff_forall.mp h _ ⟨hx,hy⟩

variable {X : Type*} [NormedAddCommGroup X] {x : X}

/-- C¹ integral differentiation (with continuous cube map `i`).
Cf. `Analytic.hasFDerivAt_intervalIntegral`, adapting its proof. -/
lemma integral_cube_diff {𝕜 Z : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {i : (ι → ℝ) → Z} (hi : Continuous i) {F : X × Z → 𝕜}
    (h : ∀ t ∈ cube ι, ContDiffAt 𝕜 1 F (x, i t)) :
    DifferentiableAt 𝕜 (fun x ↦ ∫ t in cube ι, F (x, i t)) x ∧
      ∀ v, fderiv 𝕜 (fun x ↦ ∫ t in cube ι, F (x, i t)) x v =
        ∫ t in cube ι, fderiv 𝕜 F (x, i t) (v, 0) := by
  let D (p : X × Z) := (fderiv 𝕜 F p).comp (ContinuousLinearMap.inl 𝕜 X Z)
  have cD (t) (ht : t ∈ cube ι) : ContinuousAt D (x, i t) :=
    ((h t ht).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have cDx : ContinuousOn (fun t ↦ D (x, i t)) (cube ι) := fun t ht ↦
    ((cD t ht).comp (f := fun t ↦ (x, i t)) (continuous_const.prodMk hi).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (compact_cube _).exists_bound_of_continuousOn cDx
  have ev : ∀ᶠ x in 𝓝 x, ∀ t ∈ cube ι, ContDiffAt 𝕜 1 F (x, i t) ∧ ‖D (x, i t)‖ < C + 1 := by
    refine eventually_fiber (compact_cube _)
      (P := fun p ↦ ContDiffAt 𝕜 1 F (p.1, i p.2) ∧ ‖D (p.1, i p.2)‖ < C + 1) fun t ht ↦ ?_
    exact ((continuous_id.prodMap hi).continuousAt (x := (x,t))).eventually <|
      ((h t ht).eventually (by simp)).and <| (cD t ht).norm.eventually <|
        gt_mem_nhds ((hC t ht).trans_lt (lt_add_one C))
  have iD := cDx.integrableOn_compact (μ := volume) (compact_cube _)
  have iF : ∀ᶠ x in 𝓝 x, IntegrableOn (fun t ↦ F (x, i t)) (cube ι) := by
    filter_upwards [ev] with x hx
    exact ContinuousOn.integrableOn_compact (compact_cube _) (fun t ht ↦
      ((hx t ht).1.continuousAt.comp (f := fun t ↦ (x, i t))
        (continuous_const.prodMk hi).continuousAt).continuousWithinAt)
  have hd : HasFDerivAt (fun x ↦ ∫ t in cube ι, F (x, i t)) (∫ t in cube ι, D (x, i t)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x t ↦ F (x, i t)) (F' := fun x t ↦ D (x, i t))
      (bound := fun _ ↦ C + 1) ev
      (iF.mono fun _ hi ↦ hi.1) iF.self_of_nhds iD.1 ?_
      (continuousOn_const.integrableOn_compact (compact_cube _)) ?_
    · filter_upwards [ae_restrict_mem (compact_cube _).measurableSet] with t ht y hy
      exact (hy t ht).2.le
    · filter_upwards [ae_restrict_mem (compact_cube _).measurableSet] with t ht y hy
      exact ((hy t ht).1.differentiableAt one_ne_zero).hasFDerivAt.comp y
        (f := fun x ↦ (x, i t)) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))
  refine ⟨hd.differentiableAt, fun v ↦ ?_⟩
  rw [hd.fderiv, ContinuousLinearMap.integral_apply iD]
  rfl

lemma quad_fderiv_real [NormedSpace ℝ X] {F : X × (ι → ℝ) → ℝ}
    (h : ∀ t ∈ cube ι, ContDiffAt ℝ 1 F (x, t)) (v : X) :
    fderiv ℝ (fun x ↦ ∫ t in cube ι, F (x, t)) x v =
      ∫ t in cube ι, fderiv ℝ F (x, t) (v, 0) :=
  (integral_cube_diff continuous_id h).2 v

variable [NormedSpace ℂ X] {F : X × (ι → ℂ) → ℂ}

lemma differentiableAt_quad (h : ∀ t ∈ ccube ι, AnalyticAt ℂ F (x, t)) :
    DifferentiableAt ℂ (fun x ↦ quad (fun t ↦ F (x, t))) x :=
  (integral_cube_diff continuous_cplx
    fun _ ht ↦ (h _ (cplx_ccube ht)).contDiffAt).1

lemma quad_fderiv (h : ∀ t ∈ ccube ι, AnalyticAt ℂ F (x, t)) (v : X) :
    fderiv ℂ (fun x ↦ quad (fun t ↦ F (x, t))) x v =
      quad (fun t ↦ fderiv ℂ F (x, t) (v, 0)) :=
  (integral_cube_diff continuous_cplx
    fun _ ht ↦ (h _ (cplx_ccube ht)).contDiffAt).2 v

lemma analyticAt_quad [FiniteDimensional ℂ X]
    (h : ∀ t ∈ ccube ι, AnalyticAt ℂ F (x, t)) :
    AnalyticAt ℂ (fun x ↦ quad (fun t ↦ F (x, t))) x :=
  Analytic.analyticAt_iff.mpr <| (eventually_fiber (compact_ccube _)
    fun t ht ↦ (h t ht).eventually_analyticAt).mono fun _ ↦ differentiableAt_quad

end OAI.NumberTheory.Transcendence.SemialgebraicVolume
