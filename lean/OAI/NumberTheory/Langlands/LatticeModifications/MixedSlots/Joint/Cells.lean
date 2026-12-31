module

public import OAI.NumberTheory.Langlands.Jordan.Subdivision
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Rectangular approximation on finite products
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint

open MeasureTheory Set Filter Topology

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ]

local notation "Rect" => (ι → Jordan μ)
local notation "vol" => Measure.pi (fun _ : ι => μ)

@[expose] def brick {μ : Measure X} (r : ι → Jordan μ) : Set (ι → X) :=
  univ.pi (fun i => (r i : Set X))

private lemma brick_nhd (x : ι → X) {s} (h : s ∈ 𝓝 x) :
    ∃ r : Rect, brick r ∈ 𝓝 x ∧ brick r ⊆ s := by
  rw [nhds_pi] at h
  obtain ⟨I,_,t,ht,sub⟩ := Filter.mem_pi.mp h
  choose r op mem small using fun i => Jordan.exists_open μ (ht i)
  exact ⟨r,set_pi_mem_nhds finite_univ (fun i _ => (op i).mem_nhds (mem i)),
    fun _ h => sub (fun i _ => small i (subset_closure (h i trivial)))⟩

private lemma pavement {K : Set (ι → X)} (h : IsCompact K) (V : (ι → X) → Set (ι → X))
    (hv : ∀ x ∈ K, V x ∈ 𝓝 x) :
    ∃ P : Finset Rect, (P : Set Rect).PairwiseDisjoint brick ∧
      K ⊆ ⋃ r ∈ P, brick r ∧
      ∀ r ∈ P, ∃ x ∈ K, brick r ⊆ V x := by
  classical
  have : Nonempty (Jordan μ) := ⟨⊥⟩
  choose! r nhd sub using fun x hx => brick_nhd μ x (hv x hx)
  obtain ⟨s, hs, cov⟩ := h.elim_nhds_subcover _ nhd
  let Ω (i : ι) := s.sup fun x => r x i
  choose p hp using fun i =>
    ((eventually_all_finset s).mpr fun x _ => Mask.eventually_decides (Ω i) (r x i)).exists
  refine ⟨(Fintype.piFinset (fun i => (p i).parts)).filter fun q => ∃ x ∈ K, x ∈ brick q,
    ?_, ?_, ?_⟩
  · intro q hq r hr ne
    obtain ⟨i,ne⟩ : ∃ i, q i ≠ r i := Function.ne_iff.mp ne
    have q' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1 i
    have r' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 i
    exact disjoint_left.mpr (fun x h h' => disjoint_left.mp
      (Jordan.disjoint.mp ((p i).disjoint q' r' ne)) (h i trivial) (h' i trivial))
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cov hx)
    choose q hq xm using fun i => (Jordan.mem_part (p i)
      (Jordan.mem_finsetSup .. |>.mpr ⟨y,hy,hxy i trivial⟩)).exists
    have b : x ∈ brick q := fun i _ => xm i
    exact mem_iUnion₂.mpr
      ⟨q,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hq,x,hx,b⟩,b⟩
  · intro q hq
    obtain ⟨hq,x,hx,hb⟩ := Finset.mem_filter.mp hq
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cov hx)
    refine ⟨y,hs y hy,fun z hz => sub _ (hs y hy) (fun i _ => ?_)⟩
    have le := (hp i y hy (q i) (Fintype.mem_piFinset.mp hq i)).resolve_right
      (fun d => disjoint_left.mp (Jordan.disjoint.mp d) (hb i trivial) (hxy i trivial))
    exact le (hz i trivial)

omit [LocallyCompactSpace X] [T2Space X] [BorelSpace X] in
private lemma cost {P : Finset Rect} (disj : (P : Set Rect).PairwiseDisjoint brick)
    {s} (fin : vol s ≠ ⊤) (sub : ∀ r ∈ P, brick r ⊆ s) :
    ∑ r ∈ P, ∏ i, μ.real (r i) ≤ (vol).real s := by
  refine le_trans ?_ (measureReal_mono (μ := vol) (iUnion₂_subset sub) fin)
  rw [measureReal_biUnion_finset disj
    (fun _ _ => MeasurableSet.pi (to_countable _) (fun _ _ => Jordan.measurableSet _))
    (fun r hr => ((measure_mono (sub r hr)).trans_lt (lt_top_iff_ne_top.mpr fin)).ne)]
  simp [brick,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]

/-- Two finite sets of bricks. Good ones are inside `s`. Those and bad ones together
cover `s`. Bad ones can be kept arbitrarily cheap. -/
lemma sandwich {s : Set (ι → X)} (h : IsCompact (closure s))
    (null : vol (frontier s) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G B : Finset Rect,
      (∑ r ∈ G, ∏ i, μ.real (r i)) ≤ (vol).real s ∧
      (∑ r ∈ B, ∏ i, μ.real (r i)) < ε ∧
      (∀ r ∈ G, brick r ⊆ s) ∧
      s ⊆ (⋃ r ∈ G, brick r) ∪ (⋃ r ∈ B, brick r) := by
  classical
  have fin : vol s ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt h.measure_lt_top).ne
  obtain ⟨u,sub,op,small⟩ := (frontier s).exists_isOpen_lt_of_lt (μ := vol)
    (ENNReal.ofReal ε) (by simp [null,hε])
  have fin' := (small.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨P,disj,cov,hP⟩ := pavement μ h
    (fun x => if x ∈ interior s then s else u) (by
      intro x hx
      split
      · exact mem_interior_iff_mem_nhds.mp ‹_›
      · exact op.mem_nhds (sub ⟨hx,‹_›⟩))
  refine ⟨P.filter (fun r => brick r ⊆ s), P.filter (fun r => brick r ⊆ u),
    ?_, ?_, fun _ hr => (Finset.mem_filter.mp hr).2, ?_⟩
  · exact cost μ (disj.subset (Finset.filter_subset ..)) fin
      (fun _ hr => (Finset.mem_filter.mp hr).2)
  · refine (cost μ (disj.subset (Finset.filter_subset ..)) fin'
      (fun _ hr => (Finset.mem_filter.mp hr).2)).trans_lt ?_
    exact (ENNReal.lt_ofReal_iff_toReal_lt fin').mp small
  intro x hx
  obtain ⟨r,hr,hxr⟩ := mem_iUnion₂.mp (cov (subset_closure hx))
  obtain ⟨y,-,hy⟩ := hP r hr
  split at hy
  · exact Or.inl (mem_iUnion₂.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hy⟩,hxr⟩)
  exact Or.inr (mem_iUnion₂.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,hy⟩,hxr⟩)

lemma null_pi {s : ι → Set X} (h : ∀ i, IsCompact (closure (s i)))
    (hf : ∀ i, μ (frontier (s i)) = 0) : vol (frontier (univ.pi s)) = 0 := by
  have fin : vol (interior (univ.pi s)) ≠ ⊤ := by
    apply LT.lt.ne
    refine (measure_mono (interior_subset.trans subset_closure)).trans_lt ?_
    rw [closure_pi_set]
    exact (isCompact_univ_pi h).measure_lt_top
  rw [frontier, measure_sdiff (interior_subset.trans subset_closure)
      isOpen_interior.measurableSet.nullMeasurableSet fin,
    interior_pi_set finite_univ, closure_pi_set, Measure.pi_pi, Measure.pi_pi]
  simp only [measure_interior_of_null_frontier (hf _),
    measure_closure_of_null_frontier (hf _), tsub_self]

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Joint
