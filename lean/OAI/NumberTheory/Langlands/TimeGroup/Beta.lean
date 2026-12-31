module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.Topology.Langlands.ClosedSubgroup

/-!
# Closed subgroups of TimeGroup, periods, canonical Haar

For a subgroup projecting to all times the normalized Haar measure projects to
Lebesgue; for discrete times of period p > 0 it has mass p per time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open Langlands

open _root_.MeasureTheory Set _root_.Topology
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  (D : ClosedSubgroup (TimeGroup G))

/-- Time projection on a subgroup. -/
def tau (d : D) : ℝ := d.1.1.toAdd

@[simp] lemma tau_one : tau D 1 = 0 := rfl

lemma tau_mul (x y : D) : tau D (x * y) = tau D x + tau D y := rfl

@[simp] lemma tau_inv (x : D) : tau D x⁻¹ = - tau D x := rfl

@[fun_prop] lemma continuous_tau : Continuous (tau D) :=
  continuous_subtype_val.fst.toAdd

lemma proper_tau [CompactSpace G] : IsProperMap (tau D) := by
  have h : IsClosed (D : Set (TimeGroup G)) := D.isClosed'
  exact isProperMap_fst_of_compactSpace.comp h.isClosedEmbedding_subtypeVal.isProperMap

/-- Time grid with convention `0` for continuous time. -/
def grid (p : ℝ) : Set ℝ :=
  if p = 0 then univ else range (fun n : ℤ => n * p)

/-- Either discrete times with this positive period, or continuous times indicated by zero. -/
structure HasPeriod (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  range_tau : range (tau D) = grid p

variable {D} {p q : ℝ}

lemma HasPeriod.mem_grid (hp : HasPeriod D p) (x : D) : tau D x ∈ grid p := by
  rw [← hp.range_tau]; exact mem_range_self _

@[simp] lemma grid_zero : grid 0 = univ := by simp [grid]

lemma grid_pos (hp : 0 < p) : grid p = range (fun n : ℤ => n * p) := ite_eq_right hp.ne'

lemma grid_mem (p : ℝ) : p ∈ grid p := by
  dsimp [grid]
  split
  · exact mem_univ _
  · exact ⟨1, by simp⟩

lemma grid_countable (hp : 0 < p) : (grid p).Countable := by
  rw [grid_pos hp]
  exact countable_range _

lemma measurableSet_grid (hp : 0 ≤ p) : MeasurableSet (grid p) := by
  obtain rfl|hp := hp.eq_or_lt
  · simp
  exact (grid_countable hp).measurableSet

lemma grid_dist (hp : 0 < p) {x} (hx : x ∈ grid p) (hne : x ≠ 0) : p ≤ |x| := by
  rw [grid_pos hp] at hx
  obtain ⟨n, rfl⟩ := hx
  have hn : n ≠ 0 := by rintro rfl; simp at hne
  rw [abs_mul, abs_of_pos hp]
  apply le_mul_of_one_le_left hp.le
  have := abs_pos.mpr hn
  exact_mod_cast (by omega : (1:ℤ) ≤ |n|)

lemma period_le (hp : 0 ≤ p) (hq : 0 ≤ q) (hle : grid q ⊆ grid p) : p ≤ q := by
  obtain rfl|hp := hp.eq_or_lt
  · exact hq
  obtain rfl|hq := hq.eq_or_lt
  · rw [grid_zero] at hle
    have ht : 0 < p/2 := by positivity
    have := grid_dist hp (hle (mem_univ _)) ht.ne'
    rw [abs_of_pos ht] at this
    linarith
  simpa only [abs_of_pos hq] using grid_dist hp (hle (grid_mem q)) hq.ne'

lemma HasPeriod.unique (hp : HasPeriod D p) (hq : HasPeriod D q) : p = q := by
  have he := hp.range_tau.symm.trans hq.range_tau
  exact le_antisymm (period_le hp.nonneg hq.nonneg he.ge)
    (period_le hq.nonneg hp.nonneg he.le)

variable (D)

/-- Normalizing window width. -/
def span : ℝ :=
  open scoped Classical in
  if h : ∃ p, HasPeriod D p ∧ 0 < p then h.choose else 1

lemma span_pos : 0 < span D := by
  unfold span
  split
  · rename_i h; exact h.choose_spec.2
  norm_num

lemma HasPeriod.span_pos {D : ClosedSubgroup (TimeGroup G)} (hp : HasPeriod D p) (h : 0 < p) :
    span D = p := by
  have he : ∃ p, HasPeriod D p ∧ 0 < p := ⟨_, hp, h⟩
  rw [span, dite_eq_left he]
  exact he.choose_spec.1.unique hp

lemma HasPeriod.span_zero {D : ClosedSubgroup (TimeGroup G)} (hp : HasPeriod D 0) :
    span D = 1 := by
  rw [span, dite_eq_right]
  rintro ⟨q,hq,hq'⟩; exact hq'.ne (hp.unique hq)

variable [CompactSpace G]

open TopologicalSpace in
def center : PositiveCompacts D :=
  ⟨⟨tau D ⁻¹' Icc (-(span D)/2) (span D/2), (proper_tau D).isCompact_preimage isCompact_Icc⟩,
    by
      have := span_pos D
      refine ⟨1, mem_interior_iff_mem_nhds.mpr ((continuous_tau D).continuousAt ?_)⟩
      rw [tau_one]
      exact Icc_mem_nhds (by linarith) (by linarith)⟩

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- Canonical Haar on a subgroup, normalized on the centered window. -/
def beta : Measure D :=
  ENNReal.ofReal (span D) • Measure.haarMeasure (center D)

instance : (beta D).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (span_pos D)).ne' ENNReal.ofReal_ne_top

lemma beta_center : beta D (center D) = ENNReal.ofReal (span D) := by
  simp [beta, Measure.haarMeasure_self]

private lemma coeff_one {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {r : NNReal} (he : μ = r • ν)
    {s : Set X} (h : μ s = ν s) (hp : ν s ≠ 0) (hf : ν s ≠ ⊤) :
    μ = ν := by
  have hr : (r : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj hp hf).mp (by
    rw [one_mul]
    rw [he] at h
    exact h)
  have : r = 1 := by exact_mod_cast hr
  rwa [this, one_smul] at he

variable [SecondCountableTopology G]

lemma eq_beta (μ : Measure D) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (h : μ (center D) = ENNReal.ofReal (span D)) : μ = beta D :=
  coeff_one (Measure.isMulLeftInvariant_eq_smul μ _) (h.trans (beta_center D).symm)
    (by rw [beta_center]; exact (ENNReal.ofReal_pos.mpr (span_pos D)).ne')
    (by rw [beta_center]; exact ENNReal.ofReal_ne_top)

instance : (beta D).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    apply eq_beta
    rw [← beta_center, ← map_mul_left_eq_self (beta D) g]
    -- remove also rewrite lhs
    nth_rw 1 [map_mul_left_eq_self]
    have hm : MeasurableSet (center D : Set D) :=
      (measurableSet_Icc.preimage (continuous_tau D).measurable)
    rw [Measure.map_apply (measurable_mul_const g) hm,
      Measure.map_apply (measurable_const_mul g) hm]
    congr 1
    ext x
    change tau D (x*g) ∈ Icc _ _ ↔ tau D (g*x) ∈ Icc _ _
    rw [tau_mul, tau_mul, add_comm (tau D x)]

instance : (beta D).IsInvInvariant := by
  refine ⟨eq_beta D (beta D).inv ?_⟩
  rw [Measure.inv_apply, ← beta_center]
  congr 1
  ext x
  change tau D x⁻¹ ∈ Icc _ _ ↔ tau D x ∈ Icc _ _
  rw [tau_inv]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

variable {D}

lemma HasPeriod.beta_time_zero (hp : HasPeriod D 0) :
    (beta D).map (tau D) = volume := by
  let μ := (beta D).map (tau D)
  have : IsFiniteMeasureOnCompacts μ := ⟨fun s hs => by
    rw [show μ = _ from rfl, Measure.map_apply (continuous_tau D).measurable hs.measurableSet]
    exact ((proper_tau D).isCompact_preimage hs).measure_lt_top⟩
  have : μ.IsAddLeftInvariant := ⟨fun x => by
    obtain ⟨d,rfl⟩ : x ∈ range (tau D) := by simp [hp.range_tau]
    dsimp [μ]
    rw [Measure.map_map (measurable_const_add _) (continuous_tau D).measurable]
    change (beta D).map (tau D ∘ (d*·)) = _
    rw [← Measure.map_map (continuous_tau D).measurable (measurable_const_mul d),
      map_mul_left_eq_self]⟩
  let s := Icc (-(span D)/2) (span D/2)
  have hμ : μ s = 1 := by
    dsimp [μ,s]
    rw [Measure.map_apply (continuous_tau D).measurable measurableSet_Icc]
    change beta D (center D) = _
    simp [beta_center, hp.span_zero]
  have hv : volume s = 1 := by norm_num [s,hp.span_zero]
  exact coeff_one (Measure.isAddLeftInvariant_eq_smul μ _) (hμ.trans hv.symm)
    (by simp [hv]) (by simp [hv])

lemma HasPeriod.beta_time_singleton (hp : HasPeriod D p) (h : 0 < p) {t : ℝ}
    (ht : t ∈ grid p) :
    beta D (tau D ⁻¹' {t}) = ENNReal.ofReal p := by
  rw [← hp.range_tau] at ht
  obtain ⟨x,rfl⟩ := ht
  have he : (x * ·) ⁻¹' (tau D ⁻¹' {tau D x}) = ↑(center D) := by
    ext y
    change tau D (x*y) = tau D x ↔ tau D y ∈ Icc (-(span D)/2) (span D/2)
    rw [tau_mul, add_eq_left, hp.span_pos h]
    constructor
    · intro hy; rw [hy]; constructor <;> linarith
    · rintro ⟨hl,hr⟩
      by_contra hn
      have := grid_dist h (hp.mem_grid y) hn
      rcases le_abs.mp this <;> linarith
  rw [← map_mul_left_eq_self (beta D) x,
    Measure.map_apply (measurable_const_mul x)
      ((measurableSet_singleton _).preimage (continuous_tau D).measurable),
    he, beta_center, hp.span_pos h]

private lemma restrict_eq {μ ν : Measure ℝ} {s : Set ℝ} (hs : s.Countable)
    (h : ∀ x ∈ s, μ {x} = ν {x}) : μ.restrict s = ν.restrict s := by
  have he := MeasurableEmbedding.subtype_coe hs.measurableSet
  have : Countable s := hs.to_subtype
  rw [← Subtype.range_coe (s := s), ← he.map_comap, ← he.map_comap]
  congr 1
  apply Measure.ext_of_singleton
  intro x
  rw [he.comap_apply, he.comap_apply, image_singleton]
  exact h _ x.2

lemma HasPeriod.beta_time_pos (hp : HasPeriod D p) (h : 0 < p) :
    (beta D).map (tau D) = ENNReal.ofReal p • Measure.count.restrict (grid p) := by
  have ae : ∀ᵐ t ∂(beta D).map (tau D), t ∈ grid p := by
    rw [ae_map_iff (p := (· ∈ grid p)) (continuous_tau D).measurable.aemeasurable (measurableSet_grid h.le)]
    exact Filter.Eventually.of_forall hp.mem_grid
  rw [← Measure.restrict_eq_self_of_ae_mem ae, ← Measure.restrict_smul]
  apply restrict_eq (grid_countable h)
  intro t ht
  rw [Measure.map_apply (continuous_tau D).measurable (measurableSet_singleton t),
    hp.beta_time_singleton h ht, Measure.smul_apply, Measure.count_singleton]
  simp

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [T2Space H]
    {E : ClosedSubgroup (TimeGroup H)}

theorem beta_preserving (q : D →ₜ* E) (hq : Function.Surjective q)
    (ht : ∀ d, tau E (q d) = tau D d) {p : ℝ} (h : HasPeriod D p) :
    MeasurePreserving q (beta D) (beta E) := by
  have he : tau E ∘ q = tau D := funext ht
  have he' : HasPeriod E p := by
    refine ⟨h.nonneg, ?_⟩
    rw [← h.range_tau, ← he, range_comp, hq.range_eq, image_univ]
  have hspan : span E = span D := by
    obtain rfl|hp := h.nonneg.eq_or_lt
    · rw [he'.span_zero, h.span_zero]
    · rw [he'.span_pos hp, h.span_pos hp]
  have hm : Measurable q := q.continuous.measurable
  have hp : IsProperMap q := isProperMap_of_comp_of_t2 q.continuous (continuous_tau E)
    (by rw [he]; exact proper_tau D)
  have : IsFiniteMeasureOnCompacts ((beta D).map q) := ⟨fun s hs => by
    rw [Measure.map_apply hm hs.measurableSet]
    exact (hp.isCompact_preimage hs).measure_lt_top⟩
  have : ((beta D).map q).IsMulLeftInvariant :=
    isMulLeftInvariant_map q.toMonoidHom.toMulHom hm hq
  refine ⟨hm, eq_beta E _ ?_⟩
  have : q ⁻¹' center E = (center D : Set D) := by
    ext x
    change tau E (q x) ∈ Icc (-(span E)/2) (span E/2) ↔ tau D x ∈ Icc (-(span D)/2) (span D/2)
    rw [ht, hspan]
  rw [Measure.map_apply hm (center E).isCompact.measurableSet, this, beta_center, hspan]

end OAI.NumberTheory.Langlands.TimeGroup
