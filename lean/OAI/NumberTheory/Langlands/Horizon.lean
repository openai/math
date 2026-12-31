module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
public import OAI.NumberTheory.Langlands.TapePrimes

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The horizon law: finite supports, sparse omissions and change of variables
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Multiplicative
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands Langlands

open Langlands.TimeGroup

lemma deltaPrime_pos (p : Nat.Primes) : 0 < deltaPrime p :=
  deltaPrime_positive p

/-- The log-time window centered at `y`, radius `C`. -/
def primeWindow (y C : ℝ) : Finset Nat.Primes :=
  returnWindow y (Icc (-C) C)

@[simp] lemma mem_primeWindow {y C : ℝ} {p : Nat.Primes} :
    p ∈ primeWindow y C ↔ |logPrime p-y| ≤ C :=
  (mem_returnWindow bddAbove_Icc).trans abs_le.symm

variable {G : Type*}

lemma exists_time_bound [TopologicalSpace G] {E : Type*} [Zero E] {f : TimeGroup G → E}
    (hf : HasCompactSupport f) :
    ∃ C, ∀ z, f z ≠ 0 → |z.1.toAdd| ≤ C := by
  obtain ⟨C,hC⟩ := hf.bddAbove_image continuous_fst.toAdd.abs.continuousOn
  exact ⟨C,fun z hz ↦ hC ⟨z,subset_tsupport _ hz,rfl⟩⟩

lemma compactSupport_of_time_bound [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {E : Type*} [Zero E] {f : TimeGroup G → E} {C : ℝ}
    (h : ∀ z, f z ≠ 0 → |z.1.toAdd| ≤ C) :
    HasCompactSupport f := by
  have hk : IsCompact (toAdd ⁻¹' Icc (-C) C) := @isCompact_Icc ℝ _ _ _ _ _
  exact .of_support_subset_isCompact (hk.prod isCompact_univ)
    fun z hz ↦ ⟨abs_le.mp (h z hz), trivial⟩

variable [MeasurableSpace G]

/-- Single-prime contribution in `horizonSum`. -/
def horizonTerm (ν : Nat.Primes → Measure G) (f : TimeGroup G → ℝ) (y : ℝ)
    (p : Nat.Primes) : ℝ :=
  deltaPrime p * ∫ g, f (ofAdd (logPrime p - y), g) ∂ν p

variable {ν ν' : Nat.Primes → Measure G} {f : TimeGroup G → ℝ}

lemma horizonTerm_zero_of_notMem {y C : ℝ} (h : ∀ z, f z ≠ 0 → |z.1.toAdd| ≤ C)
    (p : Nat.Primes) (hp : p ∉ primeWindow y C) :
    horizonTerm ν f y p = 0 := by
  have : ∀ g, f (ofAdd (logPrime p-y), g) = 0 :=
    fun g ↦ by_contra fun hx ↦ hp (mem_primeWindow.mpr (h _ hx))
  simp only [horizonTerm, this, integral_zero, mul_zero]

lemma horizonSum_eq_sum {y C : ℝ} (h : ∀ z, f z ≠ 0 → |z.1.toAdd| ≤ C) :
    horizonSum ν f y = ∑ p ∈ primeWindow y C, horizonTerm ν f y p :=
  tsum_eq_sum (horizonTerm_zero_of_notMem h)

variable [TopologicalSpace G]

lemma hasSum_horizonTerm (hf : HasCompactSupport f) (y : ℝ) :
    HasSum (horizonTerm ν f y) (horizonSum ν f y) := by
  obtain ⟨C,h⟩ := exists_time_bound hf
  rw [horizonSum_eq_sum h]
  exact hasSum_sum_of_ne_finset_zero (horizonTerm_zero_of_notMem h)

lemma horizonTerm_tendsto_zero (hf : HasCompactSupport f) (p : Nat.Primes) :
    Tendsto (fun y ↦ horizonTerm ν f y p) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := exists_time_bound hf
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (logPrime p + C)] with y hy
  exact (horizonTerm_zero_of_notMem h p fun hp ↦ by
    linarith [(abs_le.mp (mem_primeWindow.mp hp)).1]).symm

lemma _root_.OAI.NumberTheory.Langlands.IsSparse.summable_deltaPrime {s : Set Nat.Primes} (hs : IsSparse s) :
    Summable (fun p : s ↦ deltaPrime p) := by
  refine (hs 1).of_nonneg_of_le (fun p ↦ (deltaPrime_pos p).le) ?_
  intro p
  have hp := logPrime_pos p
  rw [deltaPrime, pow_one, ← exp_logPrime, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith) hp.le (Real.exp_pos _).le

omit [TopologicalSpace G] in
lemma norm_horizonTerm_le (p : Nat.Primes) [IsFiniteMeasure (ν p)] (y : ℝ)
    {A : ℝ} (h : ∀ z, ‖f z‖ ≤ A) :
    ‖horizonTerm ν f y p‖ ≤ deltaPrime p * (A * (ν p).real univ) := by
  rw [horizonTerm, norm_mul, Real.norm_of_nonneg (deltaPrime_pos p).le]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ ↦ h _)) (deltaPrime_pos p).le

lemma horizonTerm_sparse [∀ p, IsFiniteMeasure (ν p)]
    {s : Set Nat.Primes} (hs : IsSparse s) {B : ℝ} (hb : ∀ p, (ν p).real univ ≤ B)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun y ↦ ∑' p : s, horizonTerm ν f y p) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hf.bounded_above_of_compact_support hc
  rw [← show (∑' _ : s, (0:ℝ)) = 0 from tsum_zero]
  refine tendsto_tsum_of_dominated_convergence (hs.summable_deltaPrime.mul_right (max A 0 * B))
    (fun p ↦ horizonTerm_tendsto_zero hc p) (Eventually.of_forall fun y p ↦ ?_)
  exact (norm_horizonTerm_le p y hA).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (le_max_left ..) (hb p) measureReal_nonneg (le_max_right ..)) (deltaPrime_pos p).le)

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma HorizonLaw.congr_sparse (h : HorizonLaw ν)
    [∀ p, IsFiniteMeasure (ν p)] [∀ p, IsFiniteMeasure (ν' p)]
    {B B' : ℝ} (hB : ∀ p, (ν p).real univ ≤ B) (hB' : ∀ p, (ν' p).real univ ≤ B')
    {s : Set Nat.Primes} (hs : IsSparse s) (heq : ∀ p ∉ s, ν p = ν' p) :
    HorizonLaw ν' := by
  intro f hf hc
  have := ((h f hf hc).sub (horizonTerm_sparse hs hB hf hc)).add
    (horizonTerm_sparse hs hB' hf hc)
  rw [sub_zero, add_zero] at this
  refine this.congr' (Eventually.of_forall fun y ↦ ?_)
  have aux (μ : Nat.Primes → Measure G) :=
    (hasSum_horizonTerm (ν := μ) hc y).summable.tsum_subtype_add_tsum_subtype_compl s
  change (∑' p, horizonTerm ν f y p) - _ + _ = ∑' p, horizonTerm ν' f y p
  rw [← aux ν, ← aux ν', add_sub_cancel_left, add_comm]
  congr 1
  apply tsum_congr
  intro p
  simp only [horizonTerm, heq p p.prop]

variable [T2Space G]
variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [IsTopologicalGroup H] [CompactSpace H]

lemma HorizonLaw.map_of_preserving (h : HorizonLaw ν) (q : G → H) (hq : Continuous q)
    (hp : MeasurePreserving q (haarProb G) (haarProb H)) :
    HorizonLaw (fun p ↦ (ν p).map q) := by
  let Q : TimeGroup G → TimeGroup H := Prod.map id q
  have cQ : Continuous Q := continuous_id.prodMap hq
  have pQ : MeasurePreserving Q (kappa G) (kappa H) :=
    (MeasurePreserving.id _).prod hp
  intro f hf hc
  obtain ⟨C,hC⟩ := exists_time_bound hc
  have hcomp : HasCompactSupport (f ∘ Q) :=
    compactSupport_of_time_bound (C := C) (fun z ↦ hC (Q z))
  rw [← pQ.map_eq, integral_map pQ.measurable.aemeasurable hf.aestronglyMeasurable]
  refine (h (f ∘ Q) (hf.comp cQ) hcomp).congr' (Eventually.of_forall fun y ↦ ?_)
  refine tsum_congr fun p ↦ ?_
  rw [integral_map hp.measurable.aemeasurable]
  · rfl
  · exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

lemma HorizonLaw.map (h : HorizonLaw ν) (q : G →ₜ* H) (hq : Function.Surjective q) :
    HorizonLaw (fun p ↦ (ν p).map q) :=
  h.map_of_preserving _ q.continuous (haarProb_preserving q hq)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
