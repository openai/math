module

public import OAI.NumberTheory.Langlands.Plaque.Geo

/-!
# Local-to-global volume comparison

A comparison on charts yields comparison on all measurable sets (equality in the injective
case). Also the local volume charts characterize null sets.
-/

@[expose] public section

open Set MeasureTheory Topology

namespace OAI.NumberTheory.Langlands.Plaque

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X]
  [TopologicalSpace Y] {f : X → Y}

/-- Local homeomorphism, with volume calibration on charts. -/
structure ChartLaw (μ : Measure X) (ν : Measure Y) (f : X → Y) : Prop where
  continuous : Continuous f
  openMap : IsOpenMap f
  law (x) : ∃ u ∈ 𝓝 x, InjOn f u ∧ ∀ s ⊆ u, MeasurableSet s → ν (f '' s) = μ s

variable [BorelSpace X] [BorelSpace Y]

lemma image_measurable_open (hc : Continuous f) (ho : IsOpenMap f) {u s : Set X}
    (hu : IsOpen u) (hi : InjOn f u) (h : s ⊆ u) (hs : MeasurableSet s) :
    MeasurableSet (f '' s) := by
  have op : IsOpenEmbedding (u.domRestrict f) :=
    .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
      hi.injective (ho.comp hu.isOpenMap_subtype_val)
  have := op.measurableEmbedding.measurableSet_image' (hs.preimage measurable_subtype_coe)
  change MeasurableSet ((f ∘ (Subtype.val : u → X)) '' _) at this
  rwa [image_comp, image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.mpr h] at this

namespace ChartLaw

variable {μ : Measure X} {ν : Measure Y} [SecondCountableTopology X]
  [Nonempty X] (c : ChartLaw μ ν f) {s : Set X}

include c

lemma split (hs : MeasurableSet s) :
    ∃ p : ℕ → Set X, (⋃ n, p n) = s ∧ Pairwise (Function.onFun Disjoint p) ∧
    (∀ n, MeasurableSet (p n)) ∧ (∀ n, MeasurableSet (f '' p n)) ∧
    ∀ n, ν (f '' p n) = μ (p n) := by
  choose u hu hi he using c.law
  obtain ⟨r, hr⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (u x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  let w n := s ∩ interior (u (r n))
  have hm := MeasurableSet.disjointed (f := w) (fun _ => hs.inter isOpen_interior.measurableSet)
  have le n := subset_trans (disjointed_le w n) inter_subset_right
  refine ⟨disjointed w, ?_, disjoint_disjointed _, hm, fun n => ?_, fun n => ?_⟩
  · rw [iUnion_disjointed, ← inter_iUnion, univ_subset_iff.mp hr, inter_univ]
  · exact image_measurable_open c.continuous c.openMap isOpen_interior
      ((hi _).mono interior_subset) (le n) (hm n)
  · exact he _ _ ((le n).trans interior_subset) (hm n)

lemma measurable_image (hs : MeasurableSet s) : MeasurableSet (f '' s) := by
  obtain ⟨p,hp,_,_,hm,_⟩ := c.split hs
  rw [← hp, image_iUnion]
  exact .iUnion hm

lemma le (hs : MeasurableSet s) : ν (f '' s) ≤ μ s := by
  obtain ⟨p,hp,d,m,_,e⟩ := c.split hs
  rw [← hp, image_iUnion, measure_iUnion d m]
  exact (measure_iUnion_le _).trans (tsum_congr e).le

lemma eq (hs : MeasurableSet s) (hi : InjOn f s) : ν (f '' s) = μ s := by
  obtain ⟨p,hp,d,m,m',e⟩ := c.split hs
  rw [← hp] at hi ⊢
  rw [image_iUnion, measure_iUnion d m, measure_iUnion _ m']
  · exact tsum_congr e
  · intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    obtain rfl := hi (mem_iUnion_of_mem j hy) (mem_iUnion_of_mem i hx) hxy
    exact disjoint_left.mp (d h) hx hy

lemma null (hs : MeasurableSet s) (hn : ν (f '' s) = 0) : μ s = 0 := by
  obtain ⟨p,hp,_,_,_,e⟩ := c.split hs
  rw [← hp] at hn ⊢
  exact measure_iUnion_null fun i =>
    (e i).symm.trans (measure_mono_null (image_mono (subset_iUnion p i)) hn)

end ChartLaw
end OAI.NumberTheory.Langlands.Plaque
