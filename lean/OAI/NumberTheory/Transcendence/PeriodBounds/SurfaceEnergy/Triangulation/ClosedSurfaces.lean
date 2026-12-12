module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SmoothTriangles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Cuts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.DissectionTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity

/-!
# Closed Riemann surfaces

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Specialize to a cover by tiles; obtain faces actually modeled on
diffeomorphisms. Pulling back the Euclidean metrics in those tiles
gives the conformal realization, hence `Blue`. Uses MetricMesh.Selvedge,
SurfaceMetric.Tile; related MeshCosts.FlagTests and MetricMesh.Twills.
Includes helpers from BlueLip and PearlProof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

/-- Identity piece for a closed surface. -/
lemma piece_univ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [LocallyConnectedSpace S] :
    Piece (univ : Set S) id := by
  refine ⟨inferInstance,inferInstance,continuous_id,dense_univ,
    fun x _ => ⟨x,rfl,fun _ => id⟩, fun x => finite_singleton x, ?_⟩
  intro x N n
  obtain ⟨V,v,s⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp n
  exact ⟨V, by simpa using v.1.mem_nhds v.2.1, by simpa, v.2.2.isPreconnected⟩

lemma SmoothTri.closed {S T ι : Type} [TopologicalSpace S] [TopologicalSpace T]
    {c : Coordinates S} {π : T → S} {M : Mesh ι} {p}
    (h : SmoothTri c univ π M p) : M.Closed := by
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  exact (h.border _).mpr ⟨e,he,mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩ (mem_univ _)

lemma open_face {V : Set ℂ} (o : IsOpen V) {p : ℂ → ℂ}
    (m : MapsTo p patch V) (inj : InjOn p patch) (sm : ContDiffOn ℝ ∞ p patch)
    (pos : ∀ z ∈ patch, 0 < (fderivWithin ℝ p patch z).det) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      patch ⊆ e.source ∧ e.target ⊆ V ∧ EqOn e p patch ∧
        ContDiff ℝ ∞ e ∧ ∀ z ∈ e.source, 0 < (fderiv ℝ e z).det := by
  obtain ⟨f,d,q⟩ := MetricMesh.extend_patch sm
  let good z := 0 < (fderiv ℝ f z).det
  have here : patch ⊆ {z | good z} := by
    intro z hz
    change 0 < (fderiv ℝ f z).det
    rw [← fderivWithin_eq_fderiv (uniqueDiffOn_patch z hz) (d.differentiable (by simp) z),
      fderivWithin_congr q (q hz)]
    exact pos z hz
  have s (z) (gz : good z) : Signed 1 f z := ⟨d.contDiffAt, by rwa [one_mul]⟩
  obtain ⟨U,u,l,j⟩ := (inj.congr q.symm).exists_isOpen_superset isCompact_patch
    (fun _ _ => d.continuous.continuousAt) (by
      intro z hz
      obtain ⟨e,rfl,m⟩ := (s z (here hz)).chart
      exact ⟨e.source,e.open_source.mem_nhds m,e.injOn⟩)
  let W := U ∩ {z | good z} ∩ f ⁻¹' V
  have w : IsOpen W :=
    (u.inter (isOpen_lt continuous_const (ContinuousLinearMap.continuous_det.comp
      (d.continuous_fderiv (by simp))))).inter (o.preimage d.continuous)
  have i : InjOn f W := j.mono (inter_subset_left.trans inter_subset_left)
  have a : IsOpenMap (W.domRestrict f) := by
    refine isOpenMap_iff_nhds_le.mpr (fun z => ?_)
    change 𝓝 (f z) ≤ map (f ∘ Subtype.val) _
    rw [← map_map, w.isOpenEmbedding_subtypeVal.map_nhds_eq]
    obtain ⟨e,h,m⟩ := (s z z.property.1.2).chart
    exact (show map f (𝓝 (z:ℂ)) = 𝓝 (f z) from h ▸ e.map_nhds_eq m).ge
  exact ⟨.ofContinuousOpenRestrict (i.toPartialEquiv f W) d.continuous.continuousOn a w,
    show patch ⊆ W from fun z hz => ⟨⟨l hz, here hz⟩,show f z ∈ V from q hz ▸ m hz⟩,
    show f '' W ⊆ V from image_subset_iff.mpr inter_subset_right, q, d, fun _ hz => hz.1.2⟩

open SurfaceMetric

section
variable {S ι : Type} [TopologicalSpace S] {M : Mesh ι}
variable [ChartedSpace ℂ S]

lemma signed_change (c d : Tile S) {z} (hz : z ∈ c.source) (ht : c z ∈ d.target) :
    Signed 1 (d.symm ∘ c) z := by
  have ha := c.analytic_change d hz ht
  refine ⟨ha.contDiffAt.restrict_scalars ℝ, ?_⟩
  rw [one_mul, Arcs.Surface.det_of_hasDeriv ha.differentiableAt.hasDerivAt]
  exact pow_pos (norm_pos_iff.mpr (c.deriv_change_ne d hz ht)) _

variable {U : Set (Tile S)} {t : ι → Tile S} {e : ι → OpenPartialHomeomorph ℂ ℂ}

lemma SmoothFaceCharts.lands (h : SmoothFaceCharts U M t e) (i) : MapsTo (e i) MetricMesh.patch (t i).source :=
  fun _ hz => h.target i ((e i).map_source (h.patch i hz))

end

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {t : S → Tile S}

def tileCoordinates (ctr : ∀ a, a ∈ (t a).target) : Coordinates S where
  src a := (t a).target
  read a := (t a).symm
  center := ctr
  source a := (t a).open_target
  embedding a := (t a).symm.isOpenEmbedding_restrict.isEmbedding
  change {a b x} ha hb := by
    have h := signed_change (t a) (t b) ((t a).map_target ha)
      (by rwa [(t a).right_inv ha])
    refine ⟨_,?_,h.smooth,by simpa using h.pos⟩
    exact ((t a).eventually_right_inverse ha).mono fun _ e => congrArg (t b).symm e.symm

lemma tile_cutting [CompactSpace S] (ctr : ∀ a, a ∈ (t a).target) :
    Cutting (tileCoordinates ctr) univ := by
  refine ⟨isOpen_univ, fun a => ?_, by simp [isCompact_univ], by simp⟩
  simpa [Coordinates.view, tileCoordinates] using (t a).symm.isOpen_image_of_subset_source
    (t a).open_target (Subset.rfl (α := S))

lemma SmoothFaceCharts.smoothTri {m : Mesh ι} {U : Set (Tile S)} {u e}
    (h : SmoothFaceCharts U m u e) (ctr : ∀ a, a ∈ (t a).target) :
    SmoothTri (tileCoordinates ctr) univ id m (pblue u e) := by
  refine ⟨h.realizes.toPresents,fun x => ?_,?_⟩
  · simp [show m.rim = ∅ from h.realizes.closed]
  intro i a z hz ha
  have land := h.patch i hz
  have s : Signed 1 (e i) z :=
    ⟨(h.smooth i).contDiffAt ((e i).open_source.mem_nhds land),
     by rw [one_mul]; exact h.det_pos i z land⟩
  have ht := signed_change (u i) (t a) (h.lands i hz) ha
  have ok : Signed (m.sign i) ((tileCoordinates ctr).read a ∘ id ∘ pblue u e i) z := by
    rw [show m.sign i = 1 * 1 by simp [Mesh.sign, h.neg i]]
    exact ht.comp s
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_patch z hz) (ok.smooth.differentiableAt (by simp))]
  exact ⟨ok.smooth.contDiffWithinAt,ok.pos⟩

lemma blue_of_fine (ctr : ∀ a, a ∈ (t a).target)
    {M : Mesh ι} {p} (h : FineTri (tileCoordinates ctr) univ id M p)
    {U : Set (Tile S)} (inU : ∀ a, t a ∈ U) :
    ∃ u e, SmoothFaceCharts U M u e := by
  choose a m using h.chart
  let u i := t (a i)
  have lands (i) : MapsTo (p i) patch (u i).target := m i
  let v i := (u i).symm ∘ p i
  choose e sub inside eq sm pos using fun i =>
    open_face (p := v i) (u i).open_source
      (fun _ hz => (u i).map_target (lands i hz))
      ((u i).symm.injOn.comp (h.inj i) (lands i))
      (fun _ hz => (h.smooth i _ _ hz (m i hz)).1)
      (fun z hz => by
        have p := (h.smooth i _ _ hz (m i hz)).2
        rw [show M.sign i = 1 by simp [Mesh.sign, h.positive], one_mul] at p
        exact p)
  have put (i) : EqOn (pblue u e i) (p i) patch := fun _ hz =>
    (congrArg _ (eq i hz)).trans ((u i).right_inv (lands i hz))
  refine ⟨u,e, ?_, h.positive, fun i => inU _,sub,inside,fun i => (sm i).contDiffOn, pos⟩
  refine ⟨⟨fun i => (h.presents.continuous i).congr (put i),
    h.presents.fits.congr (fun i => (put i).symm), ?_, ?_⟩,
    h.toSmoothTri.closed, ?_, ?_⟩
  · intro x
    obtain ⟨i,z,hz,rfl⟩ := h.presents.surj x
    exact ⟨i,z,hz,put i hz⟩
  · intro i z j w hz hw q
    rw [put i hz, put j hw] at q
    exact h.presents.inj hz hw q
  · exact ⟨fun i => ((sm i).fderiv_right (by simp)).contDiffOn,
      fun i _ hz => pos i _ (sub i hz)⟩
  · intro i c z hz hc
    have me := inside i ((e i).map_source (sub i (interior_subset hz)))
    have an := (u i).analytic_change c me hc
    refine ⟨(an.contDiffAt.restrict_scalars ℝ).comp _ (sm i).contDiffAt, _,
      (u i).deriv_change_ne c me hc, fun w => ?_⟩
    have d := (an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp _
      ((sm i).differentiable (by simp) z).hasFDerivAt
    change fderiv ℝ ((c.symm ∘ u i) ∘ e i) z w = _
    rw [d.fderiv,h.positive]
    simp [gblue, mul_comm]

theorem Blue.of_prerequisites [CutSurfaces] : Blue := by
  constructor
  intro S _ _ _ _ U covers
  choose t mem ctr using covers
  have := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨ι,fin,M,p,h⟩ :=
    (CutSurfaces.triangulate (tile_cutting ctr) (piece_univ S)).plain
  exact ⟨ι,fin,M,blue_of_fine ctr h mem⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
