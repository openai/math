module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.OpenMapping
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann

/-!
# Working in tiles

Scalar local analysis for the inverse of an analytic open partial
homeomorphism (and nonvanishing of its derivative) via Arcs.Surface.Riemann.
The API here includes making tiles out of injective holomorphic maps
from open subsets of the plane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]

theorem holAt_iff_analyticAt {f : ℂ → ℂ} {z : ℂ} :
    HolAt f z ↔ AnalyticAt ℂ f z := by
  rw [HolAt, contMDiffAt_iff_contDiffAt]
  exact ⟨fun h => h.analyticAt, fun h => h.contDiffAt⟩

namespace Tile

def here (x : S) : Tile S where
  toOpenPartialHomeomorph := (chartAt ℂ x).symm
  maximal := IsManifold.chart_mem_maximalAtlas x

@[simp] theorem mem_here (x : S) : x ∈ (here x).target := mem_chart_source ℂ x

omit [IsSurface S] [IsSurface T]

theorem hol (c : Tile S) {z : ℂ} (hz : z ∈ c.source) : HolAt c z :=
  contMDiffAt_symm_of_mem_maximalAtlas c.maximal hz

theorem hol_symm (c : Tile S) {x : S} (hx : x ∈ c.target) : HolAt c.symm x :=
  contMDiffAt_of_mem_maximalAtlas c.maximal hx

theorem holAt_source (c : Tile S) {z : ℂ} (hz : z ∈ c.source) (f : S → T) :
    HolAt f (c z) ↔ HolAt (f ∘ c) z := by
  constructor
  · exact fun h => h.comp _ (c.hol hz)
  · intro h
    have g : HolAt (f ∘ c) (c.symm (c z)) := (c.left_inv hz).symm ▸ h
    refine (g.comp (c z) (c.hol_symm (c.map_source hz))).congr_of_eventuallyEq ?_
    exact (c.eventually_right_inverse (c.map_source hz)).mono fun _ he => congrArg f he.symm

theorem holAt_target (d : Tile T) {f : S → T} {x : S} (hc : ContinuousAt f x)
    (hx : f x ∈ d.target) : HolAt f x ↔ HolAt (d.symm ∘ f) x := by
  constructor
  · exact fun h => (d.hol_symm hx).comp _ h
  · intro h
    refine ((d.hol (d.map_target hx)).comp x h).congr_of_eventuallyEq ?_
    exact hc.eventually (d.eventually_right_inverse hx) |>.mono fun _ he => he.symm

theorem analytic (c : Tile S) (d : Tile T) {z : ℂ} (hz : z ∈ c.source)
    {f : S → T} (hf : HolAt f (c z)) (ht : f (c z) ∈ d.target) :
    AnalyticAt ℂ (d.symm ∘ f ∘ c) z :=
  holAt_iff_analyticAt.mp ((d.hol_symm ht).comp (f := f ∘ c) z (hf.comp _ (c.hol hz)))

theorem analytic_change (c d : Tile S) {z : ℂ} (hz : z ∈ c.source) (ht : c z ∈ d.target) :
    AnalyticAt ℂ (d.symm ∘ c) z :=
  holAt_iff_analyticAt.mp ((d.hol_symm ht).comp _ (c.hol hz))

theorem deriv_change_ne (c d : Tile S) {z : ℂ} (hz : z ∈ c.source) (ht : c z ∈ d.target) :
    deriv (d.symm ∘ c) z ≠ 0 :=
  Arcs.Surface.Riemann.deriv_ne (e := c.trans d.symm) ⟨hz, ht⟩ (c.analytic_change d hz ht)

end Tile

/-- Inverse to a holomorphic local homeomorphism is holomorphic. -/
theorem holAt_symm {e : OpenPartialHomeomorph S T} {x : S} (hx : x ∈ e.source)
    (he : HolAt e x) : HolAt e.symm (e x) := by
  let c := Tile.here x
  let d := Tile.here (e x)
  have hz := Tile.mem_here x
  have hw := Tile.mem_here (e x)
  have hi : e.symm (e x) ∈ c.target := by rwa [e.left_inv hx]
  let g := c.trans (e.trans d.symm)
  have cx : c (c.symm x) = x := c.right_inv hz
  have hm : c.symm x ∈ g.source := by
    refine ⟨c.map_target hz, ?_⟩
    change c (c.symm x) ∈ (e.trans d.symm).source
    rw [cx]
    exact ⟨hx, hw⟩
  have hb : AnalyticAt ℂ g (c.symm x) :=
    c.analytic d (c.map_target hz) (by rwa [cx]) (by rwa [cx])
  have v : g (c.symm x) = d.symm (e x) := congrArg (d.symm ∘ e) cx
  have w := Arcs.Surface.Riemann.analytic_symm hm hb
  rw [v] at w
  rw [c.holAt_target (e.symm.continuousAt (e.map_source hx)) hi]
  simpa only [d.right_inv hw] using
    (d.holAt_source (d.map_target hw) (c.symm ∘ e.symm)).mpr
      (holAt_iff_analyticAt.mpr w)

theorem HolAt.constant_or_open {f : S → T} {x : S} (h : HolAt f x) :
    (∀ᶠ y in 𝓝 x, f y = f x) ∨ Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨c,z,hz,rfl⟩ : ∃ c : Tile S, ∃ z, z ∈ c.source ∧ c z = x :=
    ⟨Tile.here x, _, (Tile.here x).map_target (Tile.mem_here _),
      (Tile.here x).right_inv (Tile.mem_here _)⟩
  obtain ⟨d,hy⟩ : ∃ d : Tile T, f (c z) ∈ d.target := ⟨_, Tile.mem_here _⟩
  have hc := (h.comp z (c.hol hz)).continuousAt
  rcases (c.analytic d hz h hy).eventually_constant_or_nhds_le_map_nhds with k|k
  · left
    rw [← c.map_nhds_eq hz, eventually_map]
    filter_upwards [k, hc.eventually (d.open_target.eventually_mem hy)]
    exact fun _ a b => d.symm.injOn b hy a
  right
  refine le_antisymm h.continuousAt ?_
  rw [← c.map_nhds_eq hz, Filter.map_map]
  replace k := Filter.map_mono (m := d) k
  change map d (𝓝 (d.symm (f (c z)))) ≤ _ at k
  rw [Filter.map_map, d.map_nhds_eq (d.map_target hy), d.right_inv hy] at k
  exact k.trans_eq (Filter.map_congr (hc.eventually (d.eventually_right_inverse hy)))

namespace Tile

def ofHol (e : OpenPartialHomeomorph ℂ S)
    (h : ∀ z ∈ e.source, HolAt e z) : Tile S where
  toOpenPartialHomeomorph := e
  maximal := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    refine ⟨fun x hx => ?_, fun z hz => (h z hz).contMDiffWithinAt⟩
    have l := holAt_symm (e.map_target hx) (h _ (e.map_target hx))
    rw [e.right_inv hx] at l
    exact l.contMDiffWithinAt

section ofInjOn

variable (f : ℂ → S) (s : Set ℂ) (hs : IsOpen s) (hj : InjOn f s) (h : ∀ z ∈ s, HolAt f z)

include hs hj h in
theorem open_restrict : IsOpenMap (s.domRestrict f) := by
  apply isOpenMap_iff_nhds_le.mpr
  rintro ⟨z,hz⟩
  rcases (h z hz).constant_or_open with e|e
  · have b : ∀ᶠ w in 𝓝[≠] z, w ∈ s ∧ f w = f z :=
      ((hs.eventually_mem hz).and e).filter_mono nhdsWithin_le_nhds
    obtain ⟨w, ⟨hw,he⟩,hn⟩ := (b.and self_mem_nhdsWithin).exists
    exact (hn (hj hw hz he)).elim
  change 𝓝 (f z) ≤ Filter.map (f ∘ Subtype.val) _
  rw [← Filter.map_map, hs.isOpenEmbedding_subtypeVal.map_nhds_eq]
  exact e.ge

def ofInjOn : Tile S :=
  ofHol (.ofContinuousOpenRestrict (hj.toPartialEquiv f s)
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (open_restrict f s hs hj h) hs) h

@[simp] theorem ofInjOn_source : (ofInjOn f s hs hj h).source = s := rfl
@[simp] theorem coe_ofInjOn : ⇑(ofInjOn f s hs hj h) = f := rfl
@[simp] theorem ofInjOn_target : (ofInjOn f s hs hj h).target = f '' s := rfl

end ofInjOn

/-- Restrict the tile, with given domain. -/
def sub (c : Tile S) (s : Set ℂ) (hs : IsOpen s) (hs' : s ⊆ c.source) : Tile S :=
  ofInjOn c s hs (c.injOn.mono hs') fun _ hz => c.hol (hs' hz)

@[simp] theorem sub_source (c : Tile S) (s : Set ℂ) (hs hs') :
    (c.sub s hs hs').source = s := rfl
@[simp] theorem coe_sub (c : Tile S) (s : Set ℂ) (hs hs') :
    ⇑(c.sub s hs hs') = c := rfl
@[simp] theorem sub_target (c : Tile S) (s : Set ℂ) (hs hs') :
    (c.sub s hs hs').target = c '' s := rfl

def refl : Tile ℂ :=
  ofHol (.refl ℂ) fun _ _ => contMDiffAt_id

@[simp] theorem refl_source : refl.source = univ := rfl
@[simp] theorem refl_target : refl.target = univ := rfl
@[simp] theorem coe_refl : ⇑refl = id := rfl
@[simp] theorem coe_refl_symm : ⇑refl.symm = id := rfl

section Affine

variable (c : Tile S) (a b : ℂ) (ha : a ≠ 0)

/-- Reparametrize by `a*z+b`. -/
def affine : Tile S :=
  ofInjOn (fun z => c (a*z+b)) ((fun z => a*z+b) ⁻¹' c.source)
    (c.open_source.preimage (by fun_prop))
    (fun _ hz _ hw h => mul_left_cancel₀ ha (add_right_cancel (c.injOn hz hw h)))
    (fun z hz => (c.hol hz).comp z (holAt_iff_analyticAt.mpr
      (by exact analyticAt_const.mul analyticAt_id |>.add analyticAt_const)))

@[simp] theorem affine_source :
    (c.affine a b ha).source = (fun z => a*z+b) ⁻¹' c.source := rfl

@[simp] theorem coe_affine : ⇑(c.affine a b ha) = fun z => c (a*z+b) := rfl

end Affine

theorem exists_center (x : S) : ∃ c : Tile S, 0 ∈ c.source ∧ c 0 = x := by
  let d := here x
  refine ⟨d.affine 1 (d.symm x) one_ne_zero, ?_⟩
  simpa only [affine_source, mem_preimage, coe_affine, mul_zero, zero_add] using
    And.intro (d.map_target (mem_here x)) (d.right_inv (mem_here x))

theorem exists_disk {x : S} {s : Set S} (hs : s ∈ 𝓝 x) {R : ℝ} (hR : 0 < R) :
    ∃ c : Tile S, c.source = Metric.ball 0 R ∧ c 0 = x ∧ c.target ⊆ s := by
  obtain ⟨d,hz,hx⟩ := exists_center x
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp <| inter_mem (d.open_source.mem_nhds hz)
    (d.continuousAt hz (show s ∈ 𝓝 (d 0) by rwa [hx]))
  let e := d.affine (r/R) 0 (div_ne_zero (by exact_mod_cast hr.ne') (by exact_mod_cast hR.ne'))
  have g (z : ℂ) (hz : z ∈ Metric.ball 0 R) : z ∈ e.source ∧ e z ∈ s :=
    h (show (r/R)*z + 0 ∈ Metric.ball (0 : ℂ) r by
      rw [add_zero, Metric.mem_ball, dist_zero_right, norm_mul, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hR.le,
        div_mul_eq_mul_div, div_lt_iff₀ hR]
      exact mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball] using hz) hr)
  exact ⟨e.sub _ Metric.isOpen_ball (fun z hz => (g z hz).1), rfl,
    by change d ((r/R : ℂ)*0 + 0) = x; simpa using hx, image_subset_iff.mpr (fun z hz => (g z hz).2)⟩

end Tile

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
