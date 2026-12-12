module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.TriangleTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocallyFiniteGluing
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Light fields; scalar energy and transfer

Statement pins include Scalar and Weight.
Energy via Dye as in MeshCosts (especially Illume and WashProof;
cf. PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricComparison for the Lip case of scalar fields).
The whole open face admits one conformal tile, so for the second
pin we can do a rather direct change of variables (cf.
PeriodBounds.SurfaceEnergy.MeshCosts.FaceIntegral, for a different setup with charts through the boundary;
and PeriodBounds.SurfaceEnergy.MeshCosts.Spectrum).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology
open SurfaceMetric MetricMesh
open scoped ContDiff

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {u v : S → ℝ}

lemma Light.add (hu : Light u) (hv : Light v) : Light (u + v) :=
  fun c => (hu c).add (hv c) c.open_source

lemma Light.sub (hu : Light u) (hv : Light v) : Light (u - v) :=
  fun c => (hu c).sub (hv c) c.open_source

lemma Light.lip (hu : Lip u) : Light u :=
  fun c => Fine.lip c.open_source (hu c)

variable [IsSurface S]

omit [IsSurface S] in
lemma change_bel (c d : Tile S) : SeamRemoval 1 (c.trans d.symm) (c.trans d.symm).source :=
  .holo (c.trans d.symm).open_source Subset.rfl (.refl ..)
    (fun _ hx => c.analytic_change d hx.1 hx.2)

omit [IsSurface S] in
lemma light_of_local (h : ∀ x : S, ∃ d : Tile S, x ∈ d.target ∧ Fine (u ∘ d) d.source) :
    Light u := by
  intro c
  refine Fine.localize c.open_source fun z hz => ?_
  obtain ⟨d, hx, hd⟩ := h (c z)
  let e := c.trans d.symm
  refine ⟨_, e.open_source.mem_nhds ⟨hz,hx⟩, ?_⟩
  exact ((change_bel c d).fine_comp (hd.mono inter_subset_left)).congr e.open_source
    (fun x hx => congrArg u (d.right_inv hx.2).symm)

omit [IsSurface S] in
lemma Light.ae_dir (hu : Light u) (c : Tile S) :
    dirichlet 1 (u ∘ c) =ᵐ[volume.restrict c.source] fun z => ink (u ∘ c) z / 2 :=
  (hu c).diff.mono fun _ => dirichlet_real_one

section
variable [MeasurableSpace S]

@[expose] def load (u : S → ℝ) : Measure S := paste (dirichlet 1) id u

variable [BorelSpace S]

lemma Light.paste (hu : Light u) :
    HasPaste (dirichlet 1) id u (load u) ∧ IsLocallyFiniteMeasure (load u) := by
  refine MeshCosts.deep_paste (Homeomorph.refl S).isLocalHomeomorph Function.surjective_id
    (fun c => ?_) ?_
  · apply LocallyIntegrableOn.congr (hu.ae_dir c).symm
    exact (locallyIntegrableOn_iff c.open_source.isLocallyClosed).mpr fun _ sub hk =>
      (((hu c).sq.integrableOn_compact_subset sub hk).integrable.div_const 2)
  intro _ _ eq
  refine ⟨1, eq, contMDiff_id, fun c d => ?_⟩
  filter_upwards [ae_restrict_mem (c.trans d.symm).open_source.measurableSet] with z hz
  change ENNReal.ofReal (dirichlet 1 (u ∘ c) z) = ENNReal.ofReal (‖deriv (d.symm ∘ c) z‖ ^ 2)
    * ENNReal.ofReal (dirichlet 1 (u ∘ d) ((d.symm ∘ c) z))
  rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm,
    ← dirichlet_comp_one (c.analytic_change d hz.1 hz.2) (c.deriv_change_ne d hz.1 hz.2)]
  refine congrArg _ (dirichlet_congr rfl ?_)
  filter_upwards [(c.trans d.symm).open_source.mem_nhds hz] with x hx
  exact congrArg u (d.right_inv hx.2).symm

lemma Light.paste_sq (hu : Light u) :
    HasPaste (fun f z => ink f z / 2) id u (load u) := by
  intro c s sub hs hi
  rw [hu.paste.1 c s sub hs hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (hu.ae_dir c)] with z hz
  rw [hz]

omit [IsSurface S] in
lemma total_eq (u : S → ℝ) : total u = (load u).real univ := by
  obtain rfl : ‹MeasurableSpace S› = borel S := BorelSpace.measurable_eq
  rfl

variable [CompactSpace S]

lemma Light.finite (hu : Light u) : IsFiniteMeasure (load u) := by
  have := hu.paste.2
  infer_instance

omit [MeasurableSpace S] [BorelSpace S] in
lemma Light.int (hu : Light u) (c : Tile S) : IntegrableOn (ink (u ∘ c)) c.source := by
  borelize S
  have := hu.finite
  have fin := hu.paste_sq c _ Subset.rfl c.open_source.measurableSet c.injOn
  have h : IntegrableOn (fun z => ink (u ∘ c) z / 2) c.source :=
    ⟨((hu c).sq.aestronglyMeasurable.aemeasurable.div_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => div_nonneg (sq_nonneg _) (by norm_num))).mpr
        (fin ▸ measure_lt_top _ _)⟩
  simpa [IntegrableOn] using h.integrable.mul_const 2

lemma Light.image (hu : Light u) (c : Tile S) {s : Set ℂ} (hs : MeasurableSet s)
    (sub : s ⊆ c.source) :
    (load u).real (c '' s) = ∫ z in s, ink (u ∘ c) z / 2 := by
  rw [measureReal_def, ← Function.id_comp (f := ⇑c), hu.paste_sq c s sub hs (c.injOn.mono sub)]
  exact (integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ => div_nonneg (sq_nonneg _) (by norm_num))
    (((hu.int c).mono_set sub).integrable.div_const 2).aestronglyMeasurable).symm

omit [CompactSpace S] in
lemma Light.null_disk (hu : Light u) {p : SurfaceEnergy.Port S} (hp : p.sound) {a : ℝ}
    (h : EqOn u (fun _ => a) p.disk) : load u p.disk = 0 := by
  refine (hu.paste_sq p.tile _ hp measurableSet_closedBall (p.tile.injOn.mono hp)).trans ?_
  apply setLIntegral_eq_zero measurableSet_closedBall
  intro z hz
  have eq : fderiv ℝ (u ∘ p.tile) z = 0 := by
    by_cases d : DifferentiableAt ℝ (u ∘ p.tile) z
    · apply (uniqueDiffOn_convex (convex_closedBall ..) _ z hz).eq d.hasFDerivAt.hasFDerivWithinAt
      · exact (hasFDerivWithinAt_const (c := a) ..).congr
          (fun _ hw => h (mem_image_of_mem _ hw)) (h (mem_image_of_mem _ hz))
      · have pos : 0 < p.radius := Real.exp_pos _
        rw [interior_closedBall _ pos.ne']
        exact ⟨0, Metric.mem_ball_self pos⟩
    exact fderiv_zero_of_not_differentiableAt d
  simp [ink, eq]

end

lemma Light.mass [CompactSpace S] (hu : Light u) (c : Tile S) :
    IntegrableOn (fun z => ‖fderiv ℝ (u ∘ c) z‖ ^ 2) c.source ∧
    (∫ z in c.source, ‖fderiv ℝ (u ∘ c) z‖ ^ 2) ≤ 2 * total u := by
  borelize S
  have := hu.finite
  refine ⟨hu.int c, ?_⟩
  change (∫ z in c.source, ink (u ∘ c) z) ≤ _
  rw [← div_le_iff₀' zero_lt_two, total_eq, ← integral_div, ← hu.image c
    c.open_source.measurableSet Subset.rfl]
  exact measureReal_mono (subset_univ _)

theorem Scalar.of_prerequisites : Scalar where
  fine hs _ := Fine.lip hs
  weak hs _ hu := ⟨(hu.continuous.abs.pow 2).locallyIntegrableOn hs.measurableSet,
    hu.rough.loc hs, fun v _ a b c => hu.rough.pair hs ⟨a,b,c⟩ v⟩
  light := Light.lip
  paste_spec hu := by
    have := hu.finite
    exact ⟨hu.paste_sq, (measure_lt_top (load _) _).ne, total_eq _⟩
  filled := by
    intro S _ _ _ _ _ _ ι _ P hp a u hu h
    rw [total_eq, measureReal_def]
    have eq : ocean P =ᵐ[load u] univ :=
      ae_eq_univ.mpr (by
        rw [ocean, compl_compl]
        exact measure_iUnion_null fun i => hu.null_disk (hp.sound i) (h i))
    rw [← measure_congr eq]
    rfl

/-! ## Triangle realization -/

variable [Finite ι] {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}

local notation "IP" => interior patch

lemma face_light [ReferenceCharts] (hp : M.Realizes g p)
    {L} (hu : FaceLip L (fun i => u ∘ p i)) : Light u := by
  apply light_of_local
  intro x
  obtain ⟨J,hJ,e,φ,he,hx,hφ⟩ := through hp.toPresents hp.closed hp.smooth x
  refine ⟨⟨flat e φ, hφ.shiny.maximal hp⟩, hx, ?_⟩
  change Fine ((u ∘ e) ∘ φ.symm) (flat e φ).source
  rw [flat_source]
  refine (hφ.transfers.scalar e.open_source Subset.rfl (.inl ?_)).2.1
  -- metric trick as in BandLemmas
  let := hp.metric zero_lt_one
  have := hp.compact
  obtain ⟨K, h⟩ := (exists_faceLip_iff zero_lt_one rfl).mp ⟨_,hu⟩
  have g : LipschitzOnWith ⟨J,by linarith⟩ e e.source := .of_dist_le_mul he.upper
  exact fun _ _ => ⟨_, _, self_mem_nhdsWithin, h.comp_lipschitzOnWith g⟩

lemma face_ae [ReferenceCharts] (hp : M.Realizes g p) (c : Tile S) :
    ∀ᵐ z ∂volume.restrict c.source, ∃ i, c z ∈ p i '' IP := by
  refine ae_patches fun z hz => ?_
  obtain ⟨d,U,hd,dx⟩ := shiny_tile hp (c z)
  let e := c.trans d.symm
  refine ⟨_, e.open_source.mem_nhds ⟨hz,dx⟩, ?_⟩
  have h : ∀ᵐ w ∂volume.restrict e.target, w ∈ U := by
    apply ae_restrict_of_ae_restrict_of_subset inter_subset_left
    rw [OpenPartialHomeomorph.symm_target, ← Measure.restrict_congr_set hd.clear.full]
    exact ae_restrict_mem hd.clear.op.measurableSet
  filter_upwards [ae_restrict_mem e.open_source.measurableSet, (change_bel c d).pull h]
    with w hw hy
  obtain ⟨i,b,hb,eq,_⟩ := hd.face (e w) hy
  exact ⟨i, b, hb, eq.trans (d.right_inv hw.2)⟩

omit [Finite ι] in
lemma face_lip (hp : M.Realizes g p) (hu : Lip u) (i : ι) :
    LocallyLipschitzOn IP (u ∘ p i) := by
  rw [lipAt_iff isOpen_interior]
  intro z hz
  let c := Tile.here (p i z)
  have hx : p i z ∈ c.target := Tile.mem_here _
  exact (((lipAt_iff c.open_source).mp (hu c) _ (c.map_target hx)).comp (f := c.symm ∘ p i)
    (.smooth ((conform_coat hp c hz hx).smooth.of_le (by simp)))).congr
      ((read_germ hp.toPresents hz hx).fun_comp u).symm

lemma Light.face_mass [MeasurableSpace S] [BorelSpace S]
    (hp : M.Realizes g p) (hu : Light u) (i : ι) :
    IntegrableOn (dirichlet (g i) (u ∘ p i)) patch ∧
    (load u).real (p i '' IP) = energy (g i) (u ∘ p i) patch := by
  have := hp.compact
  obtain ⟨c, eq⟩ := face_tile hp i
  let f := c.symm ∘ p i
  have hx : MapsTo (p i) IP c.target := by rw [eq]; exact mapsTo_image ..
  have coat z (hz : z ∈ IP) : Coat (facing M g i z) f z :=
    conform_coat hp c hz (hx hz)
  have inject : InjOn f IP :=
    c.symm.injOn.comp (hp.chart i).injOn hx
  have onto : f '' IP = c.source := by
    rw [image_comp, ← eq]
    exact c.symm.image_source_eq_target
  have cov : ∀ z ∈ IP, HasFDerivWithinAt f (fderiv ℝ f z) IP z :=
    fun _ hz => (coat _ hz).diff.hasFDerivAt.hasFDerivWithinAt
  let d := dirichlet 1 (u ∘ c)
  have ker : dirichlet (g i) (u ∘ p i) =ᵐ[volume.restrict IP]
      fun z => |(fderiv ℝ f z).det| • d (f z) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    obtain ⟨a, ha, h⟩ := tint_iff.mp (coat z hz).tint
    rw [smul_eq_mul, mul_comm]
    refine (dirichlet_congr rfl (show u ∘ p i =ᶠ[𝓝 z] (u ∘ c) ∘ f from
      ((read_germ hp.toPresents hz (hx hz)).fun_comp u).symm)).trans ?_
    apply dirichlet_comp ((coat z hz).smooth.of_le (by simp)) (coat z hz).regular
      (norm_pos_iff.mpr ha)
    intro v
    change ‖fderiv ℝ f z v‖ = _
    rw [h, norm_mul, facing_norm]
  rw [IntegrableOn, energy, ← Measure.restrict_congr_set interior_ae_patch]
  constructor
  · refine Integrable.congr ?_ ker.symm
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      isOpen_interior.measurableSet cov inject d).mp
    rw [onto]
    exact ((hu.int c).integrable.div_const 2).congr (hu.ae_dir c).symm
  rw [← eq, ← c.image_source_eq_target, hu.image _ c.open_source.measurableSet Subset.rfl,
    ← integral_congr_ae (hu.ae_dir c), ← onto, integral_congr_ae ker]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet
    cov inject d

-- Cf. measure_le_patches (PeriodBounds.SurfaceMetric.MeasureComparison).
lemma tileInduction [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Set S → Prop) (D : Set S)
    (zero : P ∅)
    (add : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → P s → P t → P (s ∪ t))
    (small : ∀ (c : Tile S) (s), MeasurableSet s → s ⊆ c.source → c '' s ⊆ D → P (c '' s))
    (m : MeasurableSet D) : P D := by
  classical
  suffices h : ∀ t : Finset S, ∀ a ⊆ D, MeasurableSet a →
      a ⊆ ⋃ x ∈ t, (Tile.here x).target → P a by
    obtain ⟨t, -, sub⟩ := isCompact_univ.elim_nhds_subcover
      (fun x : S => (Tile.here x).target)
      (fun x _ => (Tile.here x).open_target.mem_nhds (Tile.mem_here x))
    exact h t D Subset.rfl m ((subset_univ _).trans sub)
  intro t
  induction t using Finset.induction with
  | empty => intro a _ _ sub; simp at sub; exact sub ▸ zero
  | @insert x t hx ih =>
    intro a sub ma cover
    rw [Finset.set_biUnion_insert] at cover
    let c := Tile.here x
    have m := c.open_target.measurableSet
    rw [← inter_union_sdiff a c.target]
    refine add _ _ (ma.inter m) (ma.diff m) disjoint_inf_sdiff ?_
      (ih _ (sdiff_subset.trans sub) (ma.diff m) (fun y hy => (cover hy.1).resolve_left hy.2))
    have eq : c '' (c.symm '' (a ∩ c.target)) = a ∩ c.target :=
      (c.symm.leftInvOn.mono inter_subset_right).image_image
    rw [← eq]
    refine small c _ (measurableSet_image c.symm (ma.inter m) inter_subset_right)
      (image_subset_iff.mpr fun _ hy => c.map_target hy.2) ?_
    rw [eq]
    exact inter_subset_left.trans sub

lemma Light.sum_faces [ReferenceCharts] (hp : M.Realizes g p) (hu : Light u) :
    total u = ∑' i, energy (g i) (u ∘ p i) patch := by
  borelize S
  have := hp.compact
  have := hu.finite
  have ms (i) : MeasurableSet (p i '' IP) :=
    (hp.isOpen_image i isOpen_interior interior_subset).measurableSet
  have dis : Pairwise (Function.onFun Disjoint (fun i => p i '' IP)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    exact ne (hp.eq_of_mem_interior hx (interior_subset hy) eq.symm).1
  have ae : (⋃ i, p i '' IP) =ᵐ[load u] univ := by
    rw [ae_eq_univ]
    refine tileInduction (fun s => load u s = 0) _ (measure_empty)
      (fun _ _ _ _ _ => measure_union_null) ?_ (.compl (.iUnion ms))
    intro c s m sub bad
    refine (hu.paste_sq c s sub m (c.injOn.mono sub)).trans ?_
    have nil : volume s = 0 := by
      suffices volume.restrict c.source s = 0 by
        rwa [Measure.restrict_apply m, inter_eq_left.mpr sub] at this
      exact measure_mono_null
        (fun z hz ok => bad (mem_image_of_mem _ hz) (mem_iUnion.mpr ok)) (face_ae hp c)
    rw [Measure.restrict_eq_zero.mpr nil, lintegral_zero_measure]
  let := Fintype.ofFinite ι
  rw [total_eq, measureReal_def, ← measure_congr ae, ← measureReal_def,
    measureReal_iUnion_fintype dis ms, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => (hu.face_mass hp i).2

theorem Weight.of_prerequisites [ReferenceCharts] : Weight where
  light hp := face_light hp
  locLip hp := face_lip hp
  sum hp := Light.sum_faces hp
  integrable := by
    intro S _ _ _ _ _ _ _ _ hp _ hu i
    borelize S
    exact (hu.face_mass hp i).1
  null hp t := by
    simpa only [ae_restrict_iff' t.open_source.measurableSet, ae_iff, Classical.not_imp]
      using face_ae hp t

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
