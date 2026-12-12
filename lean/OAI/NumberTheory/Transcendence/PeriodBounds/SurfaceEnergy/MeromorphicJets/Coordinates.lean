module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DualLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Local coordinate and differential calculations (on SurfaceMetric.Tile)

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

variable {f g h : S → ℂ} {x : S} {z : ℂ}

lemma hol_const {a : ℂ} : HolAt (fun _ => a) x := contMDiffAt_const

lemma hol_congr (hf : HolAt f x) (h : f =ᶠ[𝓝 x] g) : HolAt g x :=
  hf.congr_of_eventuallyEq h.symm

lemma coords (c : Tile S) (hx : x ∈ c.target) : Coord c.symm x :=
  ⟨c.hol_symm hx, c.target, c.open_target.mem_nhds hx, c.symm.injOn⟩

lemma read_hol (c : Tile S) (hz : z ∈ c.source) :
    HolAt f (c z) ↔ AnalyticAt ℂ (f ∘ c) z :=
  (c.holAt_source hz _).trans holAt_iff_analyticAt

lemma read_hol' (c : Tile S) (hx : x ∈ c.target) :
    HolAt f x ↔ AnalyticAt ℂ (f ∘ c) (c.symm x) := by
  rw [← read_hol c (c.map_target hx), c.right_inv hx]

lemma map_punct {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    map e (𝓝[≠] x) = 𝓝[≠] (e x) := by
  apply OpenPartialHomeomorph.IsImage.map_nhdsWithin_eq _ hx
  exact fun y hy => not_congr (e.injOn.eq_iff hy hx)

lemma punct (x : S) : (𝓝[≠] x).NeBot := by
  rw [← map_neBot_iff (f := (chartAt ℂ x)), map_punct _ (mem_chart_source ℂ x)]
  infer_instance

variable [IsSurface S]

lemma hol_ev (hf : HolAt f x) : ∀ᶠ y in 𝓝 x, HolAt f y :=
  (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf

namespace Coord

lemma eventually (hf : Coord f x) : ∀ᶠ y in 𝓝 x, Coord f y := by
  obtain ⟨u,hu,hj⟩ := hf.2
  filter_upwards [hol_ev hf.1, eventually_eventually_nhds.mpr hu] using
    fun y hy h => ⟨hy, u, h, hj⟩

omit [IsSurface S] in
lemma ev_ne (hf : Coord f x) : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x := by
  obtain ⟨u,hu,hj⟩ := hf.2
  exact eventually_nhdsWithin_iff.mpr <| mem_of_superset hu fun _ hy hn h =>
    hn (hj hy (mem_of_mem_nhds hu) h)

lemma map_nhds (hf : Coord f x) : map f (𝓝 x) = 𝓝 (f x) := by
  apply hf.1.constant_or_open.resolve_left
  intro h
  have := punct x
  obtain ⟨_,hn,he⟩ := (hf.ev_ne.and (h.filter_mono nhdsWithin_le_nhds)).exists
  contradiction

-- As in SurfaceMetric.Tile.ofInjOn (adapted), for coordinates from S *to* ℂ.
lemma tile_of_inj [Nonempty S] {u : Set S} (ho : IsOpen u) (hj : InjOn f u)
    (hh : ∀ x ∈ u, HolAt f x) :
    ∃ c : Tile S, c.target = u ∧ ⇑c.symm = f := by
  have hopen : IsOpenMap (u.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    rintro ⟨x,hx⟩
    change 𝓝 (f x) ≤ Filter.map (f ∘ Subtype.val) _
    rw [← Filter.map_map, ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
    exact (map_nhds ⟨hh x hx, u, ho.mem_nhds hx, hj⟩).ge
  let e : OpenPartialHomeomorph S ℂ := .ofContinuousOpenRestrict
    (hj.toPartialEquiv f u) (fun x hx => (hh x hx).continuousAt.continuousWithinAt) hopen ho
  refine ⟨Tile.ofHol e.symm ?_, rfl, rfl⟩
  intro z hz
  have h := holAt_symm (e.map_target hz) (hh _ (e.map_target hz))
  rwa [e.right_inv hz] at h

lemma tile (hf : Coord f x) : ∃ c : Tile S, x ∈ c.target ∧ ⇑c.symm = f := by
  obtain ⟨u,hu,hj⟩ := hf.2
  have : Nonempty S := ⟨x⟩
  obtain ⟨v,hsub,hv,hx⟩ := mem_nhds_iff.mp (inter_mem hu (hol_ev hf.1))
  obtain ⟨c,hc,he⟩ := tile_of_inj hv (hj.mono (hsub.trans inter_subset_left))
    (fun _ hy => (hsub hy).2)
  exact ⟨c,hc.symm ▸ hx,he⟩

lemma dh_ne (hf : Coord f x) : dh f x ≠ 0 := by
  obtain ⟨c,hx,rfl⟩ := hf.tile
  let d := Tile.here x
  have hx' : x ∈ d.target := Tile.mem_here x
  exact d.deriv_change_ne c (z := d.symm x) (d.map_target hx') (by rwa [d.right_inv hx'])

end Coord

lemma coord_iff : Coord f x ↔ HolAt f x ∧ dh f x ≠ 0 := by
  refine ⟨fun h => ⟨h.1,h.dh_ne⟩, fun ⟨hf,hd⟩ => ⟨hf,?_⟩⟩
  let c := Tile.here x
  have hx : x ∈ c.target := Tile.mem_here x
  have hi := ((read_hol' c hx).mp hf).hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨g,hg⟩ : ∃ g : ℂ → S, ∀ᶠ y in 𝓝 x, g (f y) = y := by
    obtain ⟨k,hk⟩ : ∃ k : ℂ → ℂ, ∀ᶠ w in 𝓝 (c.symm x), k (f (c w)) = w := ⟨_,hi⟩
    refine ⟨c ∘ k, ?_⟩
    filter_upwards [(c.symm.continuousAt hx).eventually hk, c.eventually_right_inverse hx] with y hy he
    rw [he] at hy
    rw [Function.comp_apply, hy, he]
  exact ⟨_, hg, LeftInvOn.injOn (f₁' := g) (fun _ => id)⟩

lemma dh_congr (h : f =ᶠ[𝓝 x] g) : dh f x = dh g x :=
  have ht := Tile.mem_here x
  have hc := (Tile.here x).continuousAt ((Tile.here x).map_target ht)
  (h.comp_tendsto (hc.tendsto.trans_eq (by rw [(Tile.here x).right_inv ht]))).deriv_eq

lemma dh_chain {u : ℂ → ℂ} (hu : AnalyticAt ℂ u (f x)) (hf : HolAt f x) :
    dh (u ∘ f) x = deriv u (f x) * dh f x := by
  let c := Tile.here x
  have hx : x ∈ c.target := Tile.mem_here x
  have he : (f ∘ c) (c.symm x) = f x := congrArg f (c.right_inv hx)
  rw [← he] at hu ⊢
  exact deriv_comp _ hu.differentiableAt ((read_hol' c hx).mp hf).differentiableAt

lemma dh_read' (c : Tile S) (hx : x ∈ c.target) (hf : HolAt f x) :
    (dh f / dh c.symm) x = deriv (f ∘ c) (c.symm x) := by
  rw [Pi.div_apply, div_eq_iff (coords c hx).dh_ne,
    ← dh_chain ((read_hol' c hx).mp hf) (c.hol_symm hx)]
  exact dh_congr ((c.eventually_right_inverse hx).mono fun _ h => congrArg f h.symm)

lemma dh_read (c : Tile S) (hz : z ∈ c.source) (hf : HolAt f (c z)) :
    (dh f / dh c.symm) (c z) = deriv (f ∘ c) z := by
  rw [dh_read' c (c.map_source hz) hf, c.left_inv hz]

lemma hol_dh_ratio (hf : HolAt f x) (hh : Coord h x) : HolAt (dh f / dh h) x := by
  obtain ⟨c,hx,rfl⟩ := hh.tile
  refine hol_congr ((holAt_iff_analyticAt.mpr
    (((read_hol' c hx).mp hf).deriv)).comp x hh.1) ?_
  filter_upwards [c.open_target.eventually_mem hx, hol_ev hf] using fun y hy h =>
    (dh_read' c hy h).symm

lemma dh_add (hf : HolAt f x) (hg : HolAt g x) : dh (f + g) x = dh f x + dh g x :=
  deriv_add ((read_hol' _ (Tile.mem_here x)).mp hf).differentiableAt
    ((read_hol' _ (Tile.mem_here x)).mp hg).differentiableAt

lemma dh_sub (hf : HolAt f x) (hg : HolAt g x) : dh (f - g) x = dh f x - dh g x :=
  deriv_sub ((read_hol' _ (Tile.mem_here x)).mp hf).differentiableAt
    ((read_hol' _ (Tile.mem_here x)).mp hg).differentiableAt

section Center
omit [IsSurface S]

/-- Local coordinate recentered. -/
def delta (f : S → ℂ) (x : S) : S → ℂ := fun y => f y - f x

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
@[simp]
lemma delta_self (f : S → ℂ) (x : S) : delta f x x = 0 := sub_self _

@[simp]
lemma dh_delta (f : S → ℂ) (x : S) : dh (delta f x) = dh f :=
  funext fun _ => deriv_sub_const (f x)

lemma Coord.center (hf : Coord f x) : Coord (delta f x) x :=
  have ⟨u,hu,hj⟩ := hf.2
  ⟨hf.1.sub hol_const, u, hu, fun _ ha _ hb h => hj ha hb (sub_left_inj.mp h)⟩

end Center

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
