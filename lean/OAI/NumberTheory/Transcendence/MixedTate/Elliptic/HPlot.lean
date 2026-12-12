module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model

/-!
# Local charts and upper half plane plots

Analytic support for the geometry of modular curve models.
-/

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane MatrixGroups OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-! ## `ChartAt` API -/

namespace ChartAt

variable {X Y Z W : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W] {x : X} {z : Z} {f : X → Y}

lemma regAt (h : ChartAt f x) {k : Reg} : RegAt k f x := by
  obtain ⟨e, he, rfl⟩ := h
  exact (e.regAt he).mono k.le_hol

lemma continuousAt (h : ChartAt f x) : ContinuousAt f x :=
  (h.regAt (k := .hol)).continuousAt

lemma map_nhds (h : ChartAt f x) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he, rfl⟩ := h
  exact e.map_nhds_eq he

lemma exists_inverse (h : ChartAt f x) : ∃ g : Y → X, RegAt .hol g (f x) ∧
    (∀ᶠ t in 𝓝 x, g (f t) = t) ∧ (∀ᶠ t in 𝓝 (f x), f (g t) = t) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e.symm, e.symm_regAt (e.map_source he), e.eventually_left_inv he,
    e.eventually_right_inv (e.map_source he)⟩


lemma of_inverse (g : Y → X) (hf : RegAt .hol f x) (hg : RegAt .hol g (f x))
    (hl : ∀ᶠ t in 𝓝 x, g (f t) = t) (hr : ∀ᶠ t in 𝓝 (f x), f (g t) = t) :
    ChartAt f x := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hl.and hf.eventually)
  obtain ⟨V, hV, hv, hy⟩ := mem_nhds_iff.mp (hr.and hg.eventually)
  have hc : ContinuousOn f U := fun _ ht => (hU ht).2.continuousAt.continuousWithinAt
  have hd : ContinuousOn g V := fun _ ht => (hV ht).2.continuousAt.continuousWithinAt
  let e : PartialEquiv X Y := {
    toFun := f, invFun := g, source := U ∩ f ⁻¹' V, target := V ∩ g ⁻¹' U
    map_source' := fun t ht =>
      ⟨ht.2, show g (f t) ∈ U by rw [(hU ht.1).1]; exact ht.1⟩
    map_target' := fun t ht =>
      ⟨ht.2, show f (g t) ∈ V by rw [(hV ht.1).1]; exact ht.1⟩
    left_inv' := fun _ ht => (hU ht.1).1
    right_inv' := fun _ ht => (hV ht.1).1
  }
  exact ⟨RegChart.ofPartialEquiv e (hc.isOpen_inter_preimage ho hv)
    (hd.isOpen_inter_preimage hv ho) (fun _ ht => (hU ht.1).2) (fun _ ht => (hV ht.1).2),
    ⟨hx, hy⟩, rfl⟩


lemma congr (h : ChartAt f x) {f' : X → Y} (he : f =ᶠ[𝓝 x] f') : ChartAt f' x := by
  obtain ⟨g, hg, hl, hr⟩ := h.exists_inverse
  apply of_inverse g (h.regAt.congr he) (he.self_of_nhds ▸ hg)
  · filter_upwards [hl, he] with t ht ht'
    rwa [← ht']
  · rw [← he.self_of_nhds]
    have lt : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa [hl.self_of_nhds] using hg.continuousAt.tendsto
    filter_upwards [hr, lt.eventually he] with t ht ht'
    exact ht'.symm.trans ht

lemma id : ChartAt id x :=
  ⟨RegChart.refl .., Set.mem_univ _, rfl⟩

lemma comp {g : Y → Z} (hg : ChartAt g (f x)) (hf : ChartAt f x) :
    ChartAt (g ∘ f) x := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  refine ⟨e.trans d, ?_, rfl⟩
  rw [RegChart.trans_source]
  exact ⟨he, hd⟩

lemma prod {g : Z → W} (hf : ChartAt f x) (hg : ChartAt g z) :
    ChartAt (Prod.map f g) (x, z) := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  exact ⟨e.prod d, ⟨he, hd⟩, rfl⟩

lemma regAt_comp_iff (h : ChartAt f x) {g : Y → Z} {k : Reg} :
    RegAt k (g ∘ f) x ↔ RegAt k g (f x) := by
  rcases h with ⟨e, he, rfl⟩

  exact e.regAt_comp_iff k.le_hol he

end ChartAt

/-! ## Upper half plane -/

instance : Plots ℍ := Plots.induced (fun z : ℍ => (z : ℂ))

variable {k : Reg} {X : Type*} [TopologicalSpace X] [Plots X]

@[fun_prop] lemma regAt_upper_coe {z : ℍ} : RegAt k (fun w : ℍ => (w : ℂ)) z :=
  regAt_induced _ continuous_coe

lemma regAt_upper_iff {f : X → ℍ} {x : X} :
    RegAt k f x ↔ RegAt k (fun t => (f t : ℂ)) x :=
  regAt_induced_iff _ isEmbedding_coe.isInducing

@[fun_prop] lemma regAt_ofComplex {z : ℂ} (hz : 0 < z.im) : RegAt k ofComplex z :=
  regAt_upper_iff.mpr (regAt_id.congr (eventuallyEq_coe_comp_ofComplex hz).symm)

lemma chart_upper_coe (z : ℍ) : ChartAt (fun w : ℍ => (w : ℂ)) z :=
  .of_inverse ofComplex regAt_upper_coe (regAt_ofComplex z.im_pos)
    (.of_forall ofComplex_apply) (eventuallyEq_coe_comp_ofComplex z.im_pos)

lemma chart_ofComplex {z : ℂ} (hz : 0 < z.im) : ChartAt ofComplex z :=
  .of_inverse (fun w => w) (regAt_ofComplex hz) regAt_upper_coe
    (eventuallyEq_coe_comp_ofComplex hz) (.of_forall ofComplex_apply)

lemma regAt_upper_domain {f : ℍ → X} {z : ℍ} :
    RegAt k f z ↔ RegAt k (f ∘ ofComplex) (z : ℂ) := by
  rw [(chart_ofComplex z.im_pos).regAt_comp_iff, ofComplex_apply]


lemma pureDim_upper : PureDim ℍ 1 := by
  intro z
  obtain ⟨e, he, -⟩ := chart_upper_coe z
  exact (e.hasDim_iff he).mp (pureDim_complex _)

instance : CManifold ℍ := pureDim_upper.cManifold

lemma holAt_upper_iff {f : ℍ → ℂ} {z : ℍ} :
    HolAt f z ↔ AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
  regAt_upper_domain.trans holAt_iff

open scoped Manifold

lemma mdiff_iff_holAt {f : ℍ → ℂ} :
    MDiff f ↔ ∀ z, HolAt f z := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  simp only [holAt_upper_iff]
  exact ⟨fun h z => h.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
    fun h z hz => (h ⟨z, hz⟩).differentiableAt.differentiableWithinAt⟩

lemma regAt_upper {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    RegAt k f z :=
  (mdiff_iff_holAt.mp hf z).mono k.le_hol

@[fun_prop] lemma regAt_denom (g : GL (Fin 2) ℝ) (z : ℍ) :
    RegAt k (fun w : ℍ => denom g w) z :=
  regAt_upper (mdifferentiable_denom g) z

lemma regAt_smul_GL {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (z : ℍ) :
    RegAt k (fun w => g • w) z := by
  rw [regAt_upper_iff]
  exact regAt_upper (mdifferentiable_coe.comp (mdifferentiable_smul hg)) z

@[fun_prop] lemma regAt_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    RegAt k (fun w => γ • w) z :=
  regAt_smul_GL (g := γ) (by
    change 0 < (γ : SL(2, ℝ)).val.det; rw [(γ : SL(2, ℝ)).property]; exact one_pos) z

lemma chart_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    ChartAt (fun w => γ • w) z :=
  .of_inverse (fun w => γ⁻¹ • w) (regAt_smul_SL γ z) (regAt_smul_SL _ _)
    (.of_forall (inv_smul_smul γ)) (.of_forall (smul_inv_smul γ))

/-! ## Uniformization in these coordinates -/

variable {M : ℕ}

lemma CurveModel.chart_u_upper (C : CurveModel M) (z : ℍ) : ChartAt C.u z :=
  ((C.chart_u z).comp (chart_upper_coe z)).congr (.of_forall (fun _ => by simp))

lemma Model.chart_exp_upper (S : Model M) (z : ℍ) (t : ℂ) :
    ChartAt (fun p : ℍ × ℂ => totalPt (S.u p.1) (S.exp p.1 p.2)) (z, t) := by
  refine ((S.chart_total z t).comp (f := Prod.map (fun w : ℍ => (w : ℂ)) id) (x := (z,t))
    ((chart_upper_coe z).prod .id)).congr (.of_forall ?_)
  rintro ⟨a,b⟩
  change totalPt _ (S.exp (ofComplex (a : ℂ)) b) = _
  rw [ofComplex_apply]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
