module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak limits of probability laws

Helpers for laws represented by raw Measures, perhaps only eventually
probability measures. Existence along ultrafilters given uniform tightness,
in particular on sets of couplings.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open BoundedContinuousFunction

namespace OAI.Probability.Langlands

variable {X Y ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] {l : Filter ι}

/-- Eventually probability laws, with a weak limit. -/
structure LawLimit (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop where
  eventually_prob : ∀ᶠ i in l, IsProbabilityMeasure (μ i)
  prob : IsProbabilityMeasure ν
  integral (f : X →ᵇ ℝ) : Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν))

namespace LawLimit

variable {μ : ι → Measure X} {ν : Measure X}

theorem const (ν : Measure X) [IsProbabilityMeasure ν] :
    LawLimit (fun _ => ν) l ν :=
  ⟨.of_forall fun _ => inferInstance, inferInstance, fun _ => tendsto_const_nhds⟩

theorem congr (h : LawLimit μ l ν) {μ'} (he : μ =ᶠ[l] μ') : LawLimit μ' l ν where
  eventually_prob := by
    filter_upwards [h.eventually_prob, he] with i hi he
    rwa [← he]
  prob := h.prob
  integral f := (h.integral f).congr' (by filter_upwards [he] with i hi; rw [hi])

variable [BorelSpace X] [BorelSpace Y]

theorem of_tendsto {m : ι → ProbabilityMeasure X} {n : ProbabilityMeasure X} (h : Tendsto m l (𝓝 n)) :
    LawLimit (fun i => m i) l (n : Measure X) :=
  ⟨.of_forall fun _ => inferInstance, inferInstance,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h⟩

theorem tendsto {m : ι → ProbabilityMeasure X} {n : ProbabilityMeasure X}
    (h : LawLimit (fun i => m i) l (n : Measure X)) : Tendsto m l (𝓝 n) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h.integral

theorem represent (h : LawLimit μ l ν) :
    ∃ m : ι → ProbabilityMeasure X, (fun i => (m i : Measure X)) =ᶠ[l] μ ∧
      Tendsto m l (𝓝 ⟨ν, h.prob⟩) := by
  classical
  let m (i) : ProbabilityMeasure X :=
    if hp : IsProbabilityMeasure (μ i) then ⟨μ i, hp⟩ else ⟨ν,h.prob⟩
  have he : (fun i => (m i : Measure X)) =ᶠ[l] μ := by
    filter_upwards [h.eventually_prob] with i hi
    unfold m; erw [dite_eq_left hi]
    rfl
  exact ⟨m, he, tendsto (h.congr he.symm)⟩

theorem map (h : LawLimit μ l ν) {f : X → Y} (hf : Continuous f) :
    LawLimit (fun i => (μ i).map f) l (ν.map f) := by
  obtain ⟨m,he,ht⟩ := h.represent
  refine (of_tendsto (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hf)).congr ?_
  filter_upwards [he] with i hi
  rw [← hi]; rfl

theorem of_tight [T2Space X] {u : Ultrafilter ι} {S : Set (Measure X)}
    (ht : IsTightMeasureSet S)
    (he : ∀ᶠ i in (u : Filter ι), IsProbabilityMeasure (μ i) ∧ μ i ∈ S) :
    ∃ ν, LawLimit μ u ν := by
  classical
  let A := {m : ProbabilityMeasure X | (m : Measure X) ∈ S}
  have hc : IsCompact (closure A) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨m,hm,rfl⟩
    exact hm
  obtain ⟨j,hj,_⟩ := he.exists
  let m (i) : ProbabilityMeasure X :=
    if hp : IsProbabilityMeasure (μ i) then ⟨μ i, hp⟩ else ⟨μ j,hj⟩
  have me : (fun i => (m i : Measure X)) =ᶠ[(u : Filter ι)] μ := by
    filter_upwards [he] with i hi
    unfold m; erw [dite_eq_left hi.1]
    rfl
  have h : ∀ᶠ i in (u : Filter ι), m i ∈ closure A := by
    filter_upwards [he, me] with i hi hi'
    exact subset_closure (show (m i : Measure X) ∈ S from hi' ▸ hi.2)
  obtain ⟨n,_,hn⟩ := hc.ultrafilter_le_nhds (u.map m) (le_principal_iff.mpr h)
  exact ⟨n,(of_tendsto (show Tendsto m u (𝓝 n) from hn)).congr me⟩

section
variable [TopologicalSpace.PseudoMetrizableSpace X]

theorem unique [l.NeBot] (h : LawLimit μ l ν) {ν'} (h' : LawLimit μ l ν') : ν = ν' := by
  obtain ⟨m,he,ht⟩ := h.represent
  exact congrArg (fun n : ProbabilityMeasure X => (n : Measure X))
    (tendsto_nhds_unique ht (tendsto (n := ⟨ν',h'.prob⟩) (h'.congr he.symm)))

theorem eq_of_eventually [l.NeBot] (h : LawLimit μ l ν) {ν'}
    (he : ∀ᶠ i in l, μ i = ν') : ν = ν' := by
  obtain ⟨i,rfl,hp⟩ := (he.and h.eventually_prob).exists
  exact h.unique ((const (μ i)).congr (he.mono fun _ => Eq.symm))

theorem le_liminf (h : LawLimit μ l ν) {s} (hs : IsOpen s) :
    ν s ≤ liminf (fun i => μ i s) l := by
  obtain ⟨m,he,ht⟩ := h.represent
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hs).trans
    (liminf_congr ?_).le
  filter_upwards [he] with i hi; rw [hi]

theorem limsup_le (h : LawLimit μ l ν) {s} (hs : IsClosed s) :
    limsup (fun i => μ i s) l ≤ ν s := by
  obtain ⟨m,he,ht⟩ := h.represent
  refine (limsup_congr ?_).le.trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hs)
  filter_upwards [he] with i hi; rw [hi]

theorem tendsto_measure (h : LawLimit μ l ν) {s} (hs : ν (frontier s) = 0) :
    Tendsto (fun i => μ i s) l (𝓝 (ν s)) := by
  obtain ⟨m,he,ht⟩ := h.represent
  refine (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hs).congr' ?_
  filter_upwards [he] with i hi; rw [hi]

theorem tendsto_real (h : LawLimit μ l ν) {s} (hs : ν (frontier s) = 0) :
    Tendsto (fun i => (μ i).real s) l (𝓝 (ν.real s)) := by
  have := h.prob
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h.tendsto_measure hs)

end

variable [PolishSpace X] [PolishSpace Y]
    {ρ : ι → Measure (X × Y)} {σ : Measure (X × Y)}

theorem of_fixed_marginals {u : Ultrafilter ι} {x : Measure X} {y : Measure Y}
    [IsFiniteMeasure x] [IsFiniteMeasure y]
    (he : ∀ᶠ i in (u : Filter ι), IsProbabilityMeasure (ρ i) ∧
      (ρ i).fst = x ∧ (ρ i).snd = y) :
    ∃ σ, LawLimit ρ u σ ∧ σ.fst = x ∧ σ.snd = y := by
  have ht : IsTightMeasureSet {r : Measure (X × Y) | r.fst = x ∧ r.snd = y} := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := x)).subset
      rintro _ ⟨_,⟨hx,_⟩,rfl⟩; exact hx
    · apply (isTightMeasureSet_singleton (μ := y)).subset
      rintro _ ⟨_,⟨_,hy⟩,rfl⟩; exact hy
  obtain ⟨σ,h⟩ := of_tight ht he
  exact ⟨σ,h, (h.map continuous_fst).eq_of_eventually (he.mono fun _ hi => hi.2.1),
    (h.map continuous_snd).eq_of_eventually (he.mono fun _ hi => hi.2.2)⟩

variable (h : LawLimit ρ l σ)
    (he : ∀ᶠ i in l, (ρ i).fst = σ.fst ∧ (ρ i).snd = σ.snd)
    {s : Set X} {t : Set Y}
include h he

private theorem rect_lower (hs : MeasurableSet s) (ht : MeasurableSet t)
    {z} (hz : z < σ.real (s ×ˢ t)) :
    ∀ᶠ i in l, z < (ρ i).real (s ×ˢ t) := by
  have := h.prob
  by_cases hz0 : 0 ≤ z
  swap
  · exact .of_forall fun _ => (not_le.mp hz0).trans_le measureReal_nonneg
  have z' : ENNReal.ofReal z < σ (s ×ˢ t) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hz0 (measure_ne_top _ _)).mpr hz
  obtain ⟨a,za,a'⟩ := exists_between z'
  obtain ⟨b,ab,b'⟩ := exists_between a'
  obtain ⟨e,ep,rfl⟩ := exists_pos_add_of_lt za
  obtain ⟨d,dp,rfl⟩ := exists_pos_add_of_lt ab
  obtain ⟨U,hU,uo,_,ue⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top σ.fst _) ep.ne'
  obtain ⟨V,hV,vo,_,vd⟩ := ht.exists_isOpen_sdiff_lt (measure_ne_top σ.snd _) dp.ne'
  have sub : U ×ˢ V ⊆ ((s ×ˢ t) ∪ (Prod.fst ⁻¹' (U \ s))) ∪ (Prod.snd ⁻¹' (V \ t)) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases yt : y ∈ t
    · left
      by_cases xs : x ∈ s
      · exact Or.inl ⟨xs,yt⟩
      · exact Or.inr ⟨hx,xs⟩
    · exact Or.inr ⟨hy,yt⟩
  have lim := b'.trans_le ((measure_mono (prod_mono hU hV)).trans (h.le_liminf (uo.prod vo)))
  filter_upwards [eventually_lt_of_lt_liminf lim, he, h.eventually_prob] with i hi mi pi
  apply (ENNReal.ofReal_lt_iff_lt_toReal hz0 (measure_ne_top _ _)).mp
  by_contra! hc
  refine hi.not_ge ((measure_mono sub).trans ((measure_union_le ..).trans ?_))
  rw [← Measure.snd_apply (vo.measurableSet.diff ht), mi.2]
  refine add_le_add ((measure_union_le ..).trans ?_) vd.le
  rw [← Measure.fst_apply (uo.measurableSet.diff hs), mi.1]
  exact add_le_add hc ue.le

/-- With fixed marginals, even rectangles of arbitrary measurable sets converge. -/
theorem real_rect (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Tendsto (fun i => (ρ i).real (s ×ˢ t)) l (𝓝 (σ.real (s ×ˢ t))) := by
  have := h.prob
  have add (m : Measure (X × Y)) [IsFiniteMeasure m] :
      m.real (s ×ˢ t) + m.real (s ×ˢ tᶜ) = m.fst.real s := by
    rw [← measureReal_union _ (hs.prod ht.compl), ← prod_union, union_compl_self, prod_univ,
      Measure.real, Measure.real, Measure.fst_apply hs]
    exact disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  refine tendsto_order.mpr ⟨fun _ => rect_lower h he hs ht, fun z hz => ?_⟩
  have hz' : σ.fst.real s - z < σ.real (s ×ˢ tᶜ) := by linarith [add σ]
  filter_upwards [rect_lower h he hs ht.compl hz', he, h.eventually_prob] with i hi mi pi
  rw [← mi.1] at hi
  linarith [add (ρ i)]

end LawLimit
end OAI.Probability.Langlands
