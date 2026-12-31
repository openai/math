module

public import OAI.NumberTheory.Langlands.Meter.Tag
public import OAI.NumberTheory.Langlands.Meter.Finite
public import OAI.NumberTheory.Langlands.MeterTensor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tagged cuts exist; distance integral
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

open Langlands

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {S : Type*} [MeasurableSpace S]

open Topology Filter
open scoped Langlands.RankMetric

section Simple

variable (m : Meter α S) (P : IndepPair α β γ)
  (x y : SimpleFunc S β)

theorem splits_rect (s) (b : β) : (m.onLeft P).Splits (P.rect (m.cell s) b) :=
  ((m.onLeft P).splits_cell s).inf (m.splits_right P b)

theorem splits_simpleTag : (m.onLeft P).Splits (m.simpleTag P x) :=
  Splits.finset_sup fun b _ ↦ m.splits_rect P (x ⁻¹' {b}) b

theorem simpleTag_inf_cell {s} (hs : MeasurableSet s) {b} (h : ∀ t ∈ s, x t = b) :
    m.simpleTag P x ⊓ (m.onLeft P).cell s = P.rect (m.cell s) b := by
  rcases s.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  rw [simpleTag, (m.onLeft P).finset_sup_inf_cell (fun b _ ↦ m.splits_rect P (x ⁻¹' {b}) b)]
  have eq (a) : P.rect (m.cell (x ⁻¹' {a})) a ⊓ (m.onLeft P).cell s =
      P.rect (m.cell (x ⁻¹' {a} ∩ s)) a := by
    rw [cell_onLeft, ← P.rect_top, P.rect_inf_rect, inf_top_eq,
      cell_inter _ (x.measurableSet_fiber _) hs]
  have hb : x ⁻¹' {b} ∩ s = s := inter_eq_self_of_subset_right (fun u hu ↦ h u hu)
  apply le_antisymm
  · refine Finset.sup_le fun a _ ↦ ?_
    rw [eq]
    by_cases ha : a = b
    · rw [ha,hb]
    · rw [show x ⁻¹' {a} ∩ s = ∅ by grind, cell_empty, P.bot_rect]
      exact bot_le
  · apply Finset.le_sup_of_le (show b ∈ x.range by rw [← h t ht]; exact x.mem_range_self _)
    rw [eq,hb]

@[simp] theorem simpleTag_const (b : β) :
    m.simpleTag P (SimpleFunc.const _ b) = P.right b := by
  simpa using m.simpleTag_inf_cell P (SimpleFunc.const _ b) MeasurableSet.univ (fun _ _ ↦ rfl)

theorem simpleTag_partition {ι : Type*} {s : Finset ι} {t : ι → Set S}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) (hu : ⋃ i ∈ s, t i = univ)
    (v : ι → β) (hv : ∀ i ∈ s, ∀ a ∈ t i, x a = v i) :
    m.simpleTag P x = s.sup (fun i ↦ P.rect (m.cell (t i)) (v i)) :=
  ((m.splits_simpleTag P x).decompose ht hu).symm.trans
    (Finset.sup_congr rfl fun i hi ↦ m.simpleTag_inf_cell P x (ht i hi) (hv i hi))

variable {B : Type*}

theorem fiber_cover (z : SimpleFunc S B) : ⋃ b ∈ z.range, z ⁻¹' {b} = univ :=
  eq_univ_of_forall fun t ↦ mem_iUnion₂.mpr ⟨z t,z.mem_range_self _,rfl⟩

theorem fiber_disjoint (z : SimpleFunc S B) :
    (z.range : Set B).PairwiseDisjoint (fun b ↦ z ⁻¹' {b}) :=
  fun _ _ _ _ h ↦ (disjoint_singleton.mpr h).preimage _

theorem simpleTag_fiber (z : SimpleFunc S B) (v : B → β) (h : ∀ s, x s = v (z s)) :
    m.simpleTag P x = z.range.sup (fun b ↦ P.rect (m.cell (z ⁻¹' {b})) (v b)) :=
  m.simpleTag_partition P x (fun _ _ ↦ z.measurableSet_fiber _) (fiber_cover z) v
    (fun _ _ s hs ↦ (h s).trans (congrArg v hs))

theorem rdist_cell_rect {s} (hs : MeasurableSet s) (b c : β) :
    rdist (P.rect (m.cell s) b) (P.rect (m.cell s) c) = m.measure.real s * rdist b c := by
  rw [rdist_eq, P.rect_inf_rect, inf_idem, ← P.rect_sup, rdist_eq,
    measureReal_apply _ hs]
  linear_combination (P.rk_rect_sub (m.cell s) (b ⊔ c)) - (P.rk_rect_sub (m.cell s) (b ⊓ c))

theorem rdist_simpleTag :
    rdist (m.simpleTag P x) (m.simpleTag P y) = ∫ s, rdist (x s) (y s) ∂m.measure := by
  let z := x.pair y
  have hs := fun b (_ : b ∈ z.range) ↦ z.measurableSet_fiber b
  have hi : Integrable (fun s ↦ rdist (x s) (y s)) m.measure :=
    (z.map fun p : β × β ↦ rdist p.1 p.2).integrable_of_isFiniteMeasure
  rw [simpleTag_fiber _ _ _ z Prod.fst (fun _ ↦ rfl), simpleTag_fiber _ _ _ z Prod.snd
    (fun _ ↦ rfl), ((m.onLeft P).cell_supIndep hs (fiber_disjoint z)).rdist_sup,
    ← setIntegral_univ, ← fiber_cover z,
    integral_biUnion_finset _ hs (fiber_disjoint z) (fun _ _ ↦ hi.integrableOn)]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [rdist_cell_rect _ _ (hs b hb), setIntegral_congr_fun
      (f := fun s ↦ rdist (x s) (y s)) (g := fun _ ↦ rdist b.1 b.2)
      (hs b hb) (fun _ h ↦ congrArg (fun p : β × β ↦ rdist p.1 p.2) h), setIntegral_const]
    rfl
  · exact fun _ _ ↦ inf_le_left
  · exact fun _ _ ↦ inf_le_left

end Simple

variable {m : Meter α S} {P : IndepPair α β γ}
  {x y : S → β} {a b : γ}

theorem norm_rdist_le (u v : β) : ‖rdist u v‖ ≤ rk (⊤ : β) - rk (⊥ : β) := by
  rw [Real.norm_of_nonneg (rdist_nonneg _ _), rdist_eq]
  exact sub_le_sub (rk_mono le_top) (rk_mono bot_le)

section
variable [MetricSpace β] [RankMetric β]

theorem tendsto_integral_rdist {μ : Measure S} [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f g : ι → S → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (ht : ∀ᵐ s ∂μ, Tendsto (fun i ↦ f i s) l (𝓝 (x s)))
    (hu : ∀ᵐ s ∂μ, Tendsto (fun i ↦ g i s) l (𝓝 (y s))) :
    Tendsto (fun i ↦ ∫ s, rdist (f i s) (g i s) ∂μ) l
      (𝓝 (∫ s, rdist (x s) (y s) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ rk (⊤ : β) - rk (⊥ : β)) ?_
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_rdist_le ..) (integrable_const _) ?_
  · simp only [← dist_eq_rdist]
    exact .of_forall fun i ↦ (hf i).dist (hg i)
  · simp only [← dist_eq_rdist]
    exact (ht.and hu).mono fun _ h ↦ h.1.dist h.2

variable [MetricSpace γ] [RankMetric γ]

theorem isTag_iff :
    m.IsTag P x a ↔ ∃ f : ℕ → SimpleFunc S β,
      (∀ᵐ s ∂m.measure, Tendsto (fun n ↦ f n s) atTop (𝓝 (x s))) ∧
      Tendsto (fun n ↦ m.simpleTag P (f n)) atTop (𝓝 a) := by
  rw [metric_eq_ranked (α := β), metric_eq_ranked (α := γ)]
  rfl

theorem cauchy_simpleTag (P : IndepPair α β γ) {f : ℕ → SimpleFunc S β}
    (hf : ∀ᵐ s ∂m.measure, Tendsto (fun n ↦ f n s) atTop (𝓝 (x s))) :
    CauchySeq (fun n ↦ m.simpleTag P (f n)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  simp only [dist_eq_rdist, rdist_simpleTag]
  rw [show 𝓝 0 = 𝓝 (∫ s, rdist (x s) (x s) ∂m.measure) by simp]
  exact tendsto_integral_rdist (fun i ↦ (f i.1).aestronglyMeasurable)
    (fun i ↦ (f i.2).aestronglyMeasurable) (hf.mono fun _ h ↦ h.comp tendsto_fst)
    (hf.mono fun _ h ↦ h.comp tendsto_snd)
end

namespace IsTag

theorem congr (hx : m.IsTag P x a) (h : x =ᵐ[m.measure] y) : m.IsTag P y a := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  obtain ⟨f,hf,ha⟩ := isTag_iff.mp hx
  refine isTag_iff.mpr ⟨f,?_,ha⟩
  filter_upwards [hf,h] with s hs e
  rwa [← e]

theorem measurable [MetricSpace β] [RankMetric β] (hx : m.IsTag P x a) :
    AEStronglyMeasurable x m.measure := by
  let := Ranked.metricSpace γ
  obtain ⟨f,hf,-⟩ := isTag_iff.mp hx
  exact aestronglyMeasurable_of_tendsto_ae _ (fun i ↦ (f i).aestronglyMeasurable) hf

theorem splits (hx : m.IsTag P x a) : (m.onLeft P).Splits a := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  obtain ⟨f,-,ha⟩ := isTag_iff.mp hx
  exact (m.onLeft P).isClosed_splits.mem_of_tendsto ha
    (.of_forall fun i ↦ m.splits_simpleTag P (f i))

theorem rdist_eq (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    rdist a b = ∫ s, rdist (x s) (y s) ∂m.measure := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  obtain ⟨f,hf,ha⟩ := isTag_iff.mp hx
  obtain ⟨g,hg,hb⟩ := isTag_iff.mp hy
  rw [← dist_eq_rdist a]
  apply tendsto_nhds_unique (ha.dist hb)
  simp only [dist_eq_rdist, rdist_simpleTag]
  exact tendsto_integral_rdist (fun i ↦ (f i).aestronglyMeasurable)
    (fun i ↦ (g i).aestronglyMeasurable) hf hg

theorem unique (hx : m.IsTag P x a) (hy : m.IsTag P x b) : a = b := by
  rw [← rdist_eq_zero,hx.rdist_eq hy]
  simp

theorem tag_eq (hx : m.IsTag P x a) : m.tag P x = a :=
  unique (Classical.epsilon_spec ⟨a,hx⟩) hx

/-- Continuity assuming tags exist. -/
theorem tendsto [MetricSpace β] [RankMetric β] [MetricSpace γ] [RankMetric γ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → S → β} {g : ι → γ}
    (hx : m.IsTag P x a) (hf : ∀ i, m.IsTag P (f i) (g i))
    (ht : ∀ᵐ s ∂m.measure, Tendsto (fun i ↦ f i s) l (𝓝 (x s))) :
    Tendsto g l (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_rdist, fun i ↦ (hf i).rdist_eq hx]
  rw [show 𝓝 0 = 𝓝 (∫ s, rdist (x s) (x s) ∂m.measure) by simp]
  exact tendsto_integral_rdist (fun i ↦ (hf i).measurable) (fun _ ↦ hx.measurable) ht
    (.of_forall fun _ ↦ tendsto_const_nhds)

end IsTag

variable (m P)

theorem isTag_tag [MetricSpace β] [RankMetric β] [RankCC γ]
    (hx : AEStronglyMeasurable x m.measure) : m.IsTag P x (m.tag P x) := by
  let := Ranked.metricSpace γ
  obtain ⟨g,hg,he⟩ := hx
  have ht : ∀ᵐ s ∂m.measure, Tendsto (fun n ↦ hg.approx n s) atTop (𝓝 (g s)) :=
    .of_forall hg.tendsto_approx
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchy_simpleTag P ht)
  exact Classical.epsilon_spec ⟨a,(isTag_iff.mpr ⟨_,ht,ha⟩).congr he.symm⟩

theorem isTag_const (c : β) : m.IsTag P (fun _ ↦ c) (P.right c) := by
  simpa using! m.isTag_simpleTag P (SimpleFunc.const _ c)

@[simp] theorem tag_const (c : β) : m.tag P (fun _ ↦ c) = P.right c :=
  (m.isTag_const P c).tag_eq

@[simp] theorem tag_simple (f : SimpleFunc S β) : m.tag P f = m.simpleTag P f :=
  (m.isTag_simpleTag P f).tag_eq

theorem isTag_bot : m.IsTag P (fun _ ↦ ⊥) ⊥ := by simpa using m.isTag_const P ⊥

theorem isTag_top : m.IsTag P (fun _ ↦ ⊤) ⊤ := by simpa using m.isTag_const P ⊤

variable {m P}

theorem IsTag.rk_sub (hx : m.IsTag P x a) :
    rk a - rk (⊥ : γ) = ∫ s, rk (x s) - rk (⊥ : β) ∂m.measure := by
  simpa only [rdist_of_le bot_le] using (m.isTag_bot P).rdist_eq hx

theorem IsTag.rk_eq (hx : m.IsTag P x a) (h : rk (⊥ : β) = 0) :
    rk a = ∫ s, rk (x s) ∂m.measure := by
  have h' : rk (⊥ : γ) = 0 := by simpa [h] using P.rk_rect ⊥ ⊥
  simpa [h,h'] using hx.rk_sub

variable (m P) [MetricSpace β] [RankMetric β] [RankCC γ]

theorem splits_tag (hx : AEStronglyMeasurable x m.measure) :
    (m.onLeft P).Splits (m.tag P x) :=
  (m.isTag_tag P hx).splits

theorem tag_congr (hx : AEStronglyMeasurable x m.measure) (he : x =ᵐ[m.measure] y) :
    m.tag P x = m.tag P y :=
  ((m.isTag_tag P hx).congr he).tag_eq.symm

theorem rdist_tag (hx : AEStronglyMeasurable x m.measure) (hy : AEStronglyMeasurable y m.measure) :
    rdist (m.tag P x) (m.tag P y) = ∫ s, rdist (x s) (y s) ∂m.measure :=
  (m.isTag_tag P hx).rdist_eq (m.isTag_tag P hy)

theorem rk_tag (hx : AEStronglyMeasurable x m.measure) (h : rk (⊥ : β) = 0) :
    rk (m.tag P x) = ∫ s, rk (x s) ∂m.measure :=
  (m.isTag_tag P hx).rk_eq h

theorem tendsto_tag [MetricSpace γ] [RankMetric γ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {f : ι → S → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) m.measure)
    (ht : ∀ᵐ s ∂m.measure, Tendsto (fun i ↦ f i s) l (𝓝 (x s))) :
    Tendsto (fun i ↦ m.tag P (f i)) l (𝓝 (m.tag P x)) :=
  (m.isTag_tag P (aestronglyMeasurable_of_tendsto_ae _ hf ht)).tendsto
    (fun i ↦ m.isTag_tag P (hf i)) ht

end OAI.NumberTheory.Langlands.Meter
