module

public import OAI.NumberTheory.Langlands.MeterLimit
public import OAI.NumberTheory.Langlands.Meter.Split
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Cell bounds at a meter limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
  {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S]

open scoped RankMetric

namespace Meter

variable (m : Meter M S)


omit [TopologicalSpace S] [BorelSpace S]

theorem cell_iUnion_le {u : ℕ → Set S} (hu : ∀ i, MeasurableSet (u i)) {x : M}
    (h : ∀ i, m.cell (u i) ≤ x) : m.cell (⋃ i, u i) ≤ x := by
  let := Ranked.metricSpace M
  have ha i : MeasurableSet (accumulate u i) := .iUnion fun j ↦ .iUnion fun _ ↦ hu j
  rw [← iUnion_accumulate]
  refine le_of_tendsto' (m.tendsto_cell_iUnion ha monotone_accumulate) ?_
  intro i
  induction i with
  | zero => simpa using h 0
  | succ i ih =>
    rw [accumulate_succ, m.cell_union (ha _) (hu _)]
    exact sup_le ih (h _)

theorem le_cell_iInter {u : ℕ → Set S} (hu : ∀ i, MeasurableSet (u i)) {x : M}
    (h : ∀ i, x ≤ m.cell (u i)) : x ≤ m.cell (⋂ i, u i) := by
  let := Ranked.metricSpace M
  have ha i : MeasurableSet (accumulate (fun j ↦ (u j)ᶜ) i) :=
    .iUnion fun j ↦ .iUnion fun _ ↦ (hu j).compl
  rw [← compl_compl (⋂ i, u i), compl_iInter, ← iUnion_accumulate]
  refine ge_of_tendsto' (m.tendsto_cell_compl ha (.iUnion ha)
    (m.tendsto_cell_iUnion ha monotone_accumulate)) ?_
  intro i
  induction i with
  | zero => simpa using h 0
  | succ i ih =>
    rw [accumulate_succ, compl_union, compl_compl, m.cell_inter (ha _).compl (hu _)]
    exact le_inf ih (h _)

end Meter

namespace RankLimit.IsMeterLimit

variable [PseudoMetrizableSpace S] {p : RankLimit U L c M}
    {w : ∀ i, Meter (L i) S} {m : Meter M S}

theorem le_cell_closed (h : p.IsMeterLimit w m) {s} (hs : IsClosed s) {x : ∀ i, L i}
    (hx : ∀ t, IsOpen t → s ⊆ t → ∀ᶠ i in U.f, x i ≤ (w i).cell t) :
    p x ≤ m.cell s := by
  obtain ⟨t,rfl,ht⟩ := continuityAlg.closed_approx m.measure hs
  refine m.le_cell_iInter (fun i ↦ (ht i).1.1) fun i ↦ ?_
  rw [h.cell_eq (ht i).1.1 (ht i).1.2]
  exact p.mono (hx _ (ht i).2 (iInter_subset t i))

theorem cell_open_le (h : p.IsMeterLimit w m) {s} (hs : IsOpen s) {x : ∀ i, L i}
    (hx : ∀ t, IsClosed t → t ⊆ s → ∀ᶠ i in U.f, (w i).cell t ≤ x i) :
    m.cell s ≤ p x := by
  obtain ⟨t,he,ht⟩ := continuityAlg.closed_approx m.measure hs.isClosed_compl
  rw [← compl_compl s, he, compl_iInter]
  refine m.cell_iUnion_le (fun i ↦ (ht i).1.1.compl) fun i ↦ ?_
  rw [h.cell_eq (ht i).1.1.compl (by rw [frontier_compl]; exact (ht i).1.2)]
  refine p.mono (hx _ (ht i).2.isClosed_compl ?_)
  rw [← compl_compl s, he, compl_subset_compl]
  exact iInter_subset t i


theorem le_cell_of_closed (h : p.IsMeterLimit w m) {s} (hs : IsClosed s) :
    p (fun i ↦ (w i).cell s) ≤ m.cell s :=
  h.le_cell_closed hs fun _ ht st ↦ .of_forall fun i ↦
    (w i).cell_mono hs.measurableSet ht.measurableSet st

theorem cell_le_of_open (h : p.IsMeterLimit w m) {s} (hs : IsOpen s) :
    m.cell s ≤ p (fun i ↦ (w i).cell s) :=
  h.cell_open_le hs fun _ ht st ↦ .of_forall fun i ↦
    (w i).cell_mono ht.measurableSet hs.measurableSet st

theorem splits (h : p.IsMeterLimit w m) {x : ∀ i, L i}
    (hx : ∀ᶠ i in U.f, (w i).Splits (x i)) : m.Splits (p x) := by
  apply Meter.splits_of_generateFrom (continuityAlg.gen m.measure)
  intro s hs
  rw [h.cell_eq hs.1 hs.2, h.cell_eq hs.1.compl (by rw [frontier_compl]; exact hs.2)]
  unfold Meter.Binary
  rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, ← SupHomClass.map_sup]
  exact p.congr (hx.mono fun i hi ↦ hi.binary hs.1)


variable {T : Type*} [MeasurableSpace T] [TopologicalSpace T] [BorelSpace T]
    [PseudoMetrizableSpace T] {v : ∀ i, Meter (L i) T} {n : Meter M T}

theorem commute (h : p.IsMeterLimit w m) (k : p.IsMeterLimit v n)
    (hc : ∀ᶠ i in U.f, (w i).Commute (v i)) : m.Commute n := by
  have e t (ht : t ∈ continuityAlg n.measure) : m.Splits (n.cell t) := by
    rw [k.cell_eq ht.1 ht.2]
    exact h.splits (hc.mono fun _ hi ↦ hi.splits_cell t)
  exact Meter.commute_of_generateFrom (continuityAlg.gen m.measure) (continuityAlg.gen n.measure)
    fun _ hs _ ht ↦ ⟨(e _ ht).binary hs.1,
      (e _ ((continuityAlg.alg _).compl_mem ht)).binary hs.1⟩


omit [PseudoMetrizableSpace S] in
theorem congr (h : p.IsMeterLimit w m) {w' : ∀ i, Meter (L i) S}
    (he : ∀ᶠ i in U.f, w i = w' i) : p.IsMeterLimit w' m where
  tendsto := h.tendsto.congr' <| he.mono fun i hi ↦ by rw [hi]
  cell_eq hs hc := (h.cell_eq hs hc).trans (p.congr <| he.mono fun i hi ↦ by rw [hi])

theorem prod [CompactSpace S] [CompactSpace T] [T2Space S] [T2Space T] [RankCC M]
    (h : p.IsMeterLimit w m) (k : p.IsMeterLimit v n)
    (hc : ∀ᶠ i in U.f, (w i).Joint (v i)) :
    m.Joint n ∧ p.IsMeterLimit (fun i ↦ (w i).prod (v i)) (m.prod n) := by
  obtain ⟨q,hq⟩ := p.exists_meterLimit (fun i ↦ (w i).prod (v i))
  have f : q.fst = m :=
    ((hq.map continuous_fst).congr (hc.mono fun _ hi ↦ hi.fst_prod)).unique h
  have g : q.snd = n :=
    ((hq.map continuous_snd).congr (hc.mono fun _ hi ↦ hi.snd_prod)).unique k
  exact ⟨⟨q,f,g⟩, (Meter.prod_unique f g).symm ▸ hq⟩

theorem ae_mem (h : p.IsMeterLimit w m) {s} (hs : IsClosed s)
    (hw : ∀ᶠ i in U.f, ∀ᵐ x ∂(w i).measure, x ∈ s) :
    ∀ᵐ x ∂m.measure, x ∈ s := by
  have hm := hs.measurableSet.compl
  apply (m.cell_eq_bot_iff hm).mp
  apply le_bot_iff.mp
  refine (h.cell_le_of_open hs.isOpen_compl).trans ?_
  rw [← map_bot p]
  exact p.mono (hw.mono fun i hi ↦ ((w i).cell_eq_bot_iff hm).mpr hi |>.le)

end RankLimit.IsMeterLimit

variable [MetricSpace M] [RankMetric M]

omit [TopologicalSpace S] [BorelSpace S] in
theorem Meter.exists_seq_cell (m : Meter M S) {C}
    (hC : IsSetAlgebra C) (hg : MeasurableSpace.generateFrom C = ‹MeasurableSpace S›)
    {s} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set S, (∀ n, t n ∈ C) ∧
      Tendsto (fun n ↦ m.cell (t n)) atTop (𝓝 (m.cell s)) ∧
      Tendsto (fun n ↦ m.cell (t n)ᶜ) atTop (𝓝 (m.cell sᶜ)) := by
  have hd : Dense (SetLike.coe ⁻¹' C : Set (MeasuredSets m.measure)) :=
    dense_of_generateFrom_isSetRing hC.isSetRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hC.univ_mem, by simp⟩ hg.symm
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp (hd ⟨s,hs⟩)
  refine ⟨fun n ↦ u n, hu, ?_⟩
  refine (fun k ↦ ⟨k, m.tendsto_cell_compl (fun n ↦ (u n).2) hs k⟩) ?_
  erw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine h.congr fun n ↦ ?_
  rw [dist_eq_rdist (m.cell _)]
  exact (rdist_cell m (u n).2 hs).symm

theorem RankLimit.IsMeterLimit.approx [PseudoMetrizableSpace S] {p : RankLimit U L c M}
    {w : ∀ i, Meter (L i) S} {m : Meter M S} (h : p.IsMeterLimit w m)
    {s} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set S, (∀ n, MeasurableSet (t n)) ∧
      Tendsto (fun n ↦ p (fun i ↦ (w i).cell (t n))) atTop (𝓝 (m.cell s)) ∧
      Tendsto (fun n ↦ p (fun i ↦ (w i).cell (t n)ᶜ)) atTop (𝓝 (m.cell sᶜ)) := by
  obtain ⟨t,ht,f,g⟩ := m.exists_seq_cell (continuityAlg.alg _) (continuityAlg.gen m.measure) hs
  exact ⟨t, fun n ↦ (ht n).1,
    f.congr fun n ↦ h.cell_eq (ht n).1 (ht n).2,
    g.congr fun n ↦ h.cell_eq (ht n).1.compl (by rw [frontier_compl]; exact (ht n).2)⟩

end OAI.NumberTheory.Langlands
