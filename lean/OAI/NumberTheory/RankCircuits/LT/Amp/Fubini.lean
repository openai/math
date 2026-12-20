module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Restrict
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]
variable {A : Amp X} {s : Set X} {F : X → Y → ℂ} {f : X → ℂ} {μ : Measure Y}

/-- General low-level interchange. -/
lemma Within.fubini [CompactSpace s] (h : A.Within s)
    (c : ∀ y, Continuous (fun x => F x y))
    (i : Integrable (fun y => (⟨fun x => F x y,
      (c y).comp continuous_subtype_val⟩ : C(s,ℂ))) μ)
    (cf : Continuous f) (e : ∀ x ∈ s, f x = ∫ y, F x y ∂μ) :
    Integrable (fun y => A (fun x => F x y)) μ ∧
      A f = ∫ y, A (fun x => F x y) ∂μ := by
  obtain ⟨L,eL⟩ := h.represent
  simp_rw [← eL f cf, ← eL _ (c _)]
  refine ⟨L.integrable_comp i,?_⟩
  rw [L.integral_comp_comm i]
  congr 1
  ext x
  exact (e x x.2).trans (ContinuousMap.integral_apply i x).symm

variable [TopologicalSpace Y]

structure Dominated (μ : Measure Y) (F : X → Y → ℂ) : Prop where
  cont : Continuous (fun z : X × Y => F z.1 z.2)
  dom : ∀ s, IsCompact s → ∃ b : Y → ℝ, Integrable b μ ∧
    ∀ᵐ y ∂μ, ∀ x ∈ s, ‖F x y‖ ≤ b y

lemma Dominated.slice (h : Dominated μ F) (y : Y) : Continuous (fun x => F x y) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

lemma dominated_of_compact [T2Space Y] [OpensMeasurableSpace Y] [IsLocallyFiniteMeasure μ]
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧
      ∀ x ∈ s, ∀ y ∉ t, F x y = 0) :
    Dominated μ F := by
  classical
  refine ⟨c,fun s hs => ?_⟩
  obtain ⟨t,ht,kt⟩ := k s hs
  obtain ⟨b,hb⟩ := (hs.prod ht).exists_bound_of_continuousOn c.continuousOn
  refine ⟨t.indicator (fun _ => b), (integrable_indicator_iff ht.measurableSet).mpr
    (integrableOn_const ht.measure_lt_top.ne),Eventually.of_forall (fun y x hx => ?_)⟩
  by_cases hy : y ∈ t
  · rw [Set.indicator_of_mem hy]
    exact hb (x,y) ⟨hx,hy⟩
  rw [Set.indicator_of_notMem hy,kt x hx y hy,norm_zero]

lemma dominated_of_bound [IsFiniteMeasure μ]
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (b : ∀ s, IsCompact s → ∃ C, ∀ x ∈ s, ∀ y, ‖F x y‖ ≤ C) :
    Dominated μ F := by
  refine ⟨c,fun s hs => ?_⟩
  obtain ⟨C,hC⟩ := b s hs
  exact ⟨_,integrable_const C,Eventually.of_forall (fun y x hx => hC x hx y)⟩

variable [OpensMeasurableSpace Y]

lemma Dominated.integrable (h : Dominated μ F) (x : X) : Integrable (F x) μ := by
  obtain ⟨b,i,e⟩ := h.dom {x} isCompact_singleton
  exact i.mono' (fiber_cont h.cont x).aestronglyMeasurable (e.mono (fun _ he => he x rfl))

variable [SecondCountableTopology Y]

lemma integrable_section [CompactSpace s]
    (c : Continuous fun z : X × Y => F z.1 z.2)
    {b : Y → ℝ} (i : Integrable b μ)
    (e : ∀ᵐ y ∂μ, ∀ x ∈ s, ‖F x y‖ ≤ b y) :
    Integrable (fun y => (⟨fun x => F x y,
      c.comp (continuous_subtype_val.prodMk continuous_const)⟩ : C(s,ℂ))) μ := by
  let g : C(Y, C(s,ℂ)) := ContinuousMap.curry
    ⟨_, c.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  refine i.norm.mono' g.continuous.aestronglyMeasurable ?_
  filter_upwards [e] with y hy
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    (hy x x.2).trans (le_abs_self _)

lemma Dominated.section_int (h : Dominated μ F) (s : Set X) [CompactSpace s] :
    Integrable (fun y => (⟨fun x => F x y,
      (h.slice y).comp continuous_subtype_val⟩ : C(s,ℂ))) μ := by
  obtain ⟨b,i,e⟩ := h.dom s (isCompact_iff_compactSpace.mpr inferInstance)
  exact integrable_section h.cont i e

variable [WeaklyLocallyCompactSpace X]

lemma Dominated.continuous (h : Dominated μ F) : Continuous (fun x => ∫ y, F x y ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs,n⟩ := exists_compact_mem_nhds x
  have := isCompact_iff_compactSpace.mp hs
  apply ContinuousOn.continuousAt _ n
  rw [continuousOn_iff_continuous_domRestrict]
  exact ContinuousMap.continuous _ |>.congr (ContinuousMap.integral_apply (h.section_int s))

lemma Dominated.fubini (h : Dominated μ F) (A : Amp X) :
    Integrable (fun y => A (fun x => F x y)) μ ∧
      A (fun x => ∫ y, F x y ∂μ) = ∫ y, A (fun x => F x y) ∂μ := by
  obtain ⟨s,hs,a⟩ := A.exists_within
  have := isCompact_iff_compactSpace.mp hs
  exact a.fubini h.slice (h.section_int _) h.continuous (fun _ _ => rfl)

lemma integral_swap (A : Amp X) (h : Dominated μ F) :
    A (fun x => ∫ y, F x y ∂μ) = ∫ y, A (fun x => F x y) ∂μ :=
  (h.fubini A).2

lemma integral_swap_of_compact [T2Space Y] [IsLocallyFiniteMeasure μ]
    (A : Amp X)
    (c : Continuous fun z : X × Y => F z.1 z.2)
    (k : ∀ s, IsCompact s → ∃ t, IsCompact t ∧ ∀ x ∈ s, ∀ y ∉ t, F x y = 0) :
    A (fun x => ∫ y, F x y ∂μ) = ∫ y, A (fun x => F x y) ∂μ :=
  A.integral_swap (dominated_of_compact c k)

variable {ι : Type*} {u : ι → X → ℂ}

omit [WeaklyLocallyCompactSpace X] in
lemma Within.hasSum (h : A.Within s) (hs : IsCompact s)
    (c : ∀ i, Continuous (u i))
    {b : ι → ℝ} (hb : Summable b) (bd : ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i)
    (cf : Continuous f) (e : ∀ x ∈ s, f x = ∑' i, u i x) :
    HasSum (fun i => A (u i)) (A f) := by
  have := isCompact_iff_compactSpace.mp hs
  obtain ⟨L,eL⟩ := h.represent
  simp_rw [← eL f cf, ← eL _ (c _)]
  apply L.hasSum
  let g (i : ι) : C(s,ℂ) := ⟨_, (c i).comp continuous_subtype_val⟩
  have hg : Summable g := hb.norm.of_norm_bounded fun i =>
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
      (bd i x x.2).trans (le_abs_self _)
  have eq : (⟨_,cf.comp continuous_subtype_val⟩ : C(s,ℂ)) = ∑' i, g i := by
    ext x
    exact (e x x.2).trans ((ContinuousMap.evalCLM ℂ x).hasSum hg.hasSum).tsum_eq
  exact eq.symm ▸ hg.hasSum

lemma continuous_tsum_of_compact_dom (c : ∀ i, Continuous (u i))
    (d : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i) :
    Continuous (fun x => ∑' i, u i x) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨s,hs,n⟩ := exists_compact_mem_nhds x
  obtain ⟨b,hb,bd⟩ := d s hs
  exact (continuousOn_tsum (fun i => (c i).continuousOn) hb bd).continuousAt n

lemma eval_hasSum (A : Amp X) (c : ∀ i, Continuous (u i))
    (d : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i) :
    HasSum (fun i => A (u i)) (A (fun x => ∑' i, u i x)) := by
  obtain ⟨s,hs,h⟩ := A.exists_within
  obtain ⟨b,hb,bd⟩ := d s hs
  exact h.hasSum hs c hb bd (continuous_tsum_of_compact_dom c d) (fun _ _ => rfl)

lemma eval_tsum (A : Amp X) (c : ∀ i, Continuous (u i))
    (d : ∀ s, IsCompact s → ∃ b, Summable b ∧ ∀ i, ∀ x ∈ s, ‖u i x‖ ≤ b i) :
    A (fun x => ∑' i, u i x) = ∑' i, A (u i) :=
  (A.eval_hasSum c d).tsum_eq.symm

end OAI.NumberTheory.RankCircuits.LT.Amp
