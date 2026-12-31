module

public import OAI.NumberTheory.Langlands.Tensor.ComparisonChange
public import OAI.NumberTheory.Langlands.Tensor.TopologyCompact

/-! # Compactness and integration for comparisons -/

noncomputable section

public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

/-- Inner regularity suffices for full measure of support.
No second countability assumption. -/
theorem ae_support {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (μ : Measure Z) [μ.InnerRegular] :
    ∀ᵐ x ∂μ, x ∈ μ.support := by
  classical
  change μ μ.supportᶜ = 0
  by_contra h
  obtain ⟨k, hk, hck, hp⟩ := Measure.InnerRegular.innerRegular
    Measure.isOpen_compl_support.measurableSet 0 (pos_iff_ne_zero.mpr h)
  have ex : ∀ x ∈ k, ∃ u ∈ 𝓝 x, μ u = 0 :=
    fun _ hx => Measure.notMem_support_iff_exists.mp (hk hx)
  choose! u hu hz using ex
  obtain ⟨s,hs,hcover⟩ := hck.elim_nhds_subcover u hu
  exact hp.ne' (measure_mono_null hcover
    ((measure_biUnion_null_iff s.countable_toSet).mpr (fun x hx => hz x (hs x hx))))

namespace Price

variable {X K L α : Type} [Field K] [Field L]
variable {f : K →+* L} {τ : Tariff L}

theorem continuousOn_eval_real [Finite α] (A : Format X α) (t : α → L)
    {s : Set (Price X L)} (h : ∀ p ∈ s, p.WeakLaw τ) :
    ContinuousOn (fun p => (p.eval A t).unbotD 0) s := by
  by_cases ht : t = 0
  · exact (continuousOn_const (c := (⊥ : WithBot ℝ).unbotD 0)).congr
      fun p hp => congrArg _ ((h p hp).bot_iff.mpr ht)
  intro p hp
  exact ((continuousAt_unbotD 0 ((h p hp).bot_iff.not.mpr ht)).comp (f := fun p : Price X L => p.eval A t)
    (continuous_eval A t).continuousAt).continuousWithinAt

section

variable {ι : Type*} {l : Filter ι} [l.NeBot]
variable {P : ι → Price X K} {p : Price X K} {Q : ι → Price X L} {q : Price X L}

theorem DominatedBy.limit (hq : Tendsto Q l (𝓝 q)) (hp : Tendsto P l (𝓝 p))
    (h : ∀ᶠ i in l, (Q i).DominatedBy (P i) f τ) :
    q.DominatedBy p f τ where
  bound A t := le_of_tendsto_of_tendsto (tendsto_eval hq _ _)
    ((tendsto_eval hp A t).add tendsto_const_nhds) (h.mono fun _ k => k.bound A t)
  inherit_cost A B M := CostLE.limit hq ((tendsto_eval hp _ _).add tendsto_const_nhds)
    (h.mono fun _ k => k.inherit_cost A B M)

variable [PseudoMetricSpace X]

theorem MetricLaw.limit (hq : Tendsto Q l (𝓝 q))
    (h : ∀ᶠ i in l, (Q i).MetricLaw τ) :
    q.MetricLaw τ := by
  have h' := Law.limit hq (h.mono fun _ k => k.toLaw)
  refine ⟨h',fun x y => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_gap hq h'.toWeakLaw x y)
    tendsto_const_nhds (h.mono fun _ k => k.gap_eq x y)

theorem Compares.limit (hq : Tendsto Q l (𝓝 q)) (hp : Tendsto P l (𝓝 p))
    (hweak : p.WeakLaw .trivial)
    (h : ∀ᶠ i in l, (Q i).Compares (P i) f τ) :
    q.Compares p f τ := by
  have h' := MetricLaw.limit hq (h.mono fun _ k => k.toMetricLaw)
  exact ⟨h', DominatedBy.limit hq hp (h.mono fun _ k => k.toDominatedBy),
    fun ha s => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_width hq h'.toWeakLaw s) (tendsto_width hp hweak s)
      (h.mono fun _ k => k.width_infinite ha s)⟩

end

theorem isClosed_dominatedBy (p : Price X K) (f : K →+* L) (τ) :
    IsClosed {q | DominatedBy q p f τ} :=
  closed_limits (fun _ _ _ ht h => DominatedBy.limit ht tendsto_const_nhds h)

/-- With width bounds from the array upper bound (no laws on p needed). -/
theorem isCompact_weakLaw_dominatedBy (p : Price X K) (f : K →+* L) (τ) :
    IsCompact {q | WeakLaw q τ ∧ q.DominatedBy p f τ} := by
  classical
  apply compact_weakLaw τ ((isClosed_weakLaw X τ).inter (isClosed_dominatedBy p f τ))
    (fun _ h => h.1)
  intro x y
  have hs : ({x,y} : Finset X).Nonempty := ⟨x,by simp⟩
  let D := Format.diag (α := Bool) _ hs
  let t := fun _ : Bool => (1 : K)
  obtain ⟨b,hb⟩ : ∃ b : ℝ, p.eval D t + τ.vec (f ∘ t) ≤ ↑b := by
    cases p.eval D t + τ.vec (f ∘ t)
    · exact ⟨0,bot_le⟩
    · exact ⟨_,le_rfl⟩
  refine ⟨b / Real.log 2 - τ.side, fun q h => ?_⟩
  have k := (h.2.bound D t).trans hb
  rw [show f ∘ t = fun _ => 1 by ext; exact map_one f] at k
  unfold D at k
  rw [h.1.diag_bit, WithBot.coe_le_coe] at k
  rw [gap_def, le_sub_iff_add_le, le_div_iff₀ (Real.log_pos (by norm_num))]
  exact k

theorem isCompact_metricLaw (X : Type) [PseudoMetricSpace X] (τ : Tariff L) :
    IsCompact {p : Price X L | p.MetricLaw τ} :=
  compact_weakLaw τ
    (closed_limits (fun _ _ _ ht h => MetricLaw.limit ht h))
    (fun _ h => h.toWeakLaw)
    (fun x y => ⟨_, fun _ h => (h.gap_eq x y).le⟩)

variable [PseudoMetricSpace X]

theorem isCompact_compares (p : Price X K) (f : K →+* L) (τ) :
    IsCompact {q | Compares q p f τ} := by
  refine (isCompact_metricLaw X τ).of_isClosed_subset ?_ (fun _ h => h.toMetricLaw)
  apply closed_limits
  intro l _ q ht h
  have k := MetricLaw.limit ht (h.mono fun _ e => e.toMetricLaw)
  exact ⟨k, DominatedBy.limit ht tendsto_const_nhds (h.mono fun _ e => e.toDominatedBy),
    fun ha s => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_width ht k.toWeakLaw s) tendsto_const_nhds (h.mono fun _ e => e.width_infinite ha s)⟩

namespace LawCompares

variable {p : Price X K} {μ : ProbabilityMeasure (Price X L)}

theorem ae (h : LawCompares μ p f τ) :
    ∀ᵐ q ∂μ.toMeasure, q.Compares p f τ := by
  let := h.innerRegular
  exact (ae_support μ.toMeasure).mono h.support

theorem of_ae (h : μ.toMeasure.InnerRegular)
    (k : ∀ᵐ q ∂μ.toMeasure, q.Compares p f τ) :
    LawCompares μ p f τ where
  innerRegular := h
  support _ hq := Measure.support_subset_of_isClosed
    (isCompact_compares p f τ).isClosed k hq

theorem compact_support (h : LawCompares μ p f τ) :
    IsCompact μ.toMeasure.support :=
  (isCompact_compares p f τ).of_isClosed_subset Measure.isClosed_support
    (fun _ => h.support _)

variable [Finite α]

theorem integrable_eval (h : LawCompares μ p f τ)
    (A : Format X α) (t : α → L) :
    Integrable (fun q => (q.eval A t).unbotD 0) μ.toMeasure := by
  let := h.innerRegular
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_support μ.toMeasure)]
  exact ContinuousOn.integrableOn_compact h.compact_support
    (continuousOn_eval_real _ _ (fun _ k => (h.support _ k).toWeakLaw))

theorem integrable_deficit (h : LawCompares μ p f τ)
    (A : Format X α) (t : α → K) :
    Integrable (fun q => deficit q p f τ A t) μ.toMeasure :=
  ((integrable_const _).sub (h.integrable_eval _ _)).div_const _

end LawCompares

theorem Compares.deficit_nonneg {p : Price X K} {q : Price X L} (h : q.Compares p f τ)
    [Finite α] (A : Format X α) {t : α → K} (ht : t ≠ 0) :
    0 ≤ deficit q p f τ A t := by
  have ht' : f ∘ t ≠ 0 := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ht
    exact Function.ne_iff.mpr ⟨a,(map_ne_zero_iff _ f.injective).mpr ha⟩
  apply div_nonneg _ τ.scale_pos.le
  rw [sub_nonneg, ← WithBot.coe_le_coe, WithBot.coe_add, coe_unbotD (h.bot_iff.not.mpr ht'),
    coe_unbotD (τ.vec_eq_bot.not.mpr ht')]
  refine (h.bound A t).trans (add_le_add_left ?_ _)
  cases p.eval A t
  · exact bot_le
  · exact le_rfl

end Price
end OAI.NumberTheory.Langlands.Tensor
