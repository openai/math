module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Quilting geometry

Pound triangular stamps upon a surface. We need disjoint interiors,
coverage in measure up to ε. The triangles here are in *holomorphic*
coordinates. Cf. Triangulation tilings (including `Recut` using dyadic
refinement to reach prescribed fineness as here); more general shapes,
on compact domains, and requiring full coverage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter Topology
open scoped ENNReal

variable {S : Type} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]

structure Stamp (p : T → S) where
  c : Tile T
  sub : patch ⊆ c.source
  inj : InjOn (p ∘ c) patch

namespace Stamp

variable {p : T → S}

def printSet (r : Stamp p) : Set S := (p ∘ r.c) '' patch

def center (r : Stamp p) : Set S := (p ∘ r.c) '' interior patch

lemma subcenter (r : Stamp p) : r.center ⊆ r.printSet := image_mono interior_subset

lemma compact_print [TopologicalSpace S] (hp : IsLocalHomeomorph p)
    (r : Stamp p) : IsCompact r.printSet :=
  isCompact_patch.image_of_continuousOn
    (hp.continuous.comp_continuousOn (r.c.continuousOn.mono r.sub))

lemma open_center [TopologicalSpace S] (hp : IsLocalHomeomorph p)
    (r : Stamp p) : IsOpen r.center := by
  rw [center, image_comp]
  exact hp.isOpenMap _ (r.c.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans r.sub))

variable [IsSurface T]

lemma exists_center [TopologicalSpace S] (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (x : S) : ∃ r : Stamp p, x ∈ r.center := by
  obtain ⟨y,rfl⟩ := hs x

  obtain ⟨U, oU, hy, inj⟩ := hp.isLocallyInjective y
  obtain ⟨c, src, zero, tgt⟩ := Tile.exists_disk (oU.mem_nhds hy) (R := 3) (by norm_num)
  obtain ⟨z, hz⟩ := interior_patch_nonempty
  let d := c.affine 1 (-z) one_ne_zero
  have sub : patch ⊆ d.source := fun w hw => by
    rw [Tile.affine_source, src, mem_preimage, one_mul, ← sub_eq_add_neg,
      Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (dist_le_two hw (interior_subset hz)).trans_lt (by norm_num)
  have map : MapsTo d patch U := fun _ hw => tgt (c.map_source (sub hw))
  exact ⟨⟨d, sub, inj.comp (d.injOn.mono sub) map⟩, _, hz,
    show p (d z) = p y from congrArg p (by simpa [d] using zero)⟩

lemma child (r : Stamp p) {n} (u : Panel n) :
    ∃ d : Stamp p, ⇑d.c = r.c ∘ u.map := by
  let c := r.c.affine u.scale u.bias (Complex.ofReal_ne_zero.mpr u.scale_ne)
  have e z : (u.scale : ℂ) * z + u.bias = u.map z := by
    rw [u.map_eq, Complex.real_smul, add_comm]
  have E : ⇑c = r.c ∘ u.map := funext fun z => congrArg r.c (e z)
  refine ⟨⟨c, ?_, ?_⟩, E⟩
  · intro z hz
    rw [Tile.affine_source, mem_preimage, e]
    exact r.sub (u.mapsTo hz)
  · rw [E]
    exact r.inj.comp u.bijective.1.injOn u.mapsTo

variable [TopologicalSpace S] [T2Space S]

lemma pack [SecondCountableTopology S] [Nonempty S]
    [MeasurableSpace S] [BorelSpace S] (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (μ : Measure S) [IsFiniteMeasure μ]
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Finite ι) (r : ι → Stamp p),
      Pairwise (fun i j => Disjoint (r i).center (r j).center) ∧
      μ (⋃ i, (r i).printSet)ᶜ < ε := by
  classical
  have : Nonempty (Stamp p) := (exists_center hp hs (Classical.ofNonempty : S)).nonempty
  obtain ⟨r, cover⟩ := isLindelof_univ.indexed_countable_subcover center (open_center hp)
    (fun x _ => mem_iUnion.mpr (exists_center hp hs x))
  let fresh m := (⋃ i : Fin m, (r i).printSet)ᶜ
  have fresh_open m : IsOpen (fresh m) :=
    (isClosed_iUnion_of_finite fun i : Fin m => (compact_print hp (r i)).isClosed).isOpen_compl
  choose d hd using fun (m n : ℕ) (u : Panel n) => child (r m) u
  have small m n u : (d m n u).printSet ⊆ (r m).printSet := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hd]
    exact ⟨_, u.mapsTo hz, rfl⟩
  let J n := {a : Fin n × Panel n // (d a.1 n a.2).printSet ⊆ fresh a.1}
  let stamp n (j : J n) := d j.val.1 n j.val.2
  let gap n := (⋃ j, (stamp n j).printSet)ᶜ
  -- Assign each point to its first stamp. The point is eventually
  -- covered as fineness increases, even on boundaries.
  have lim : Tendsto (fun n => μ (gap n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ _
      (fun n => (MeasurableSet.iUnion fun j => (compact_print hp _).measurableSet).compl)
      (fun x => ?_)
    have h : ∃ m, x ∈ (r m).printSet := by
      obtain ⟨m,hm⟩ := mem_iUnion.mp (cover (mem_univ x))
      exact ⟨m, (r m).subcenter hm⟩
    let m := Nat.find h
    obtain ⟨z,hz,ez⟩ := (Nat.find_spec h : x ∈ (r m).printSet)
    have hx : x ∈ fresh m := fun e => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp e
      exact Nat.find_min h i.isLt hi
    obtain ⟨δ,hδ,f⟩ := Metric.mem_nhds_iff.mp
      ((hp.continuous.continuousAt.comp ((r m).c.continuousAt ((r m).sub hz)))
        ((fresh_open m).mem_nhds (ez.symm ▸ hx)))
    filter_upwards [eventually_gt_atTop m,
      (tendsto_step.const_mul 2).eventually (gt_mem_nhds (by simpa using hδ))]
      with n hn hδ
    obtain ⟨u,v,hv,hz'⟩ := Panel.cover n hz
    have ok : (d m n u).printSet ⊆ fresh m := by
      rintro _ ⟨w,hw,rfl⟩
      rw [hd]
      exact f (Metric.mem_ball.mpr ((u.dist_le ⟨w,hw,rfl⟩ ⟨v,hv,hz'⟩).trans_lt hδ))
    have inside : x ∈ (d m n u).printSet :=
      ⟨v,hv,by rw [hd]; exact (congrArg (p ∘ (r m).c) hz').trans ez⟩
    exact iff_of_false (fun h => h (mem_iUnion.mpr ⟨⟨(⟨_,hn⟩,u),ok⟩,inside⟩)) (notMem_empty _)
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨J n, inferInstance, stamp n, ?_, hn⟩
  rintro ⟨⟨i,u⟩,hi⟩ ⟨⟨k,v⟩,hk⟩ ne
  change Disjoint (d i n u).center (d k n v).center
  refine Set.disjoint_left.mpr fun {x} h g => ?_
  have u1 := (d i n u).subcenter h
  have v1 := (d k n v).subcenter g
  rcases lt_trichotomy i k with l|rfl|l
  · exact hk v1 (mem_iUnion.mpr ⟨⟨_,l⟩,small i n u u1⟩)
  · obtain ⟨z,hz,e⟩ := h
    obtain ⟨w,hw,f⟩ := g
    rw [hd] at e f
    have same := (r i).inj (u.mapsTo (interior_subset hz)) (v.mapsTo (interior_subset hw))
      (e.trans f.symm)
    cases (Panel.eq_of_mem_interior hz (interior_subset hw) same).1
    exact ne rfl
  · exact hi u1 (mem_iUnion.mpr ⟨⟨_,l⟩,small k n v v1⟩)

end Stamp

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
