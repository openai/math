module

public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.LMS.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.LMS.Determine

/-!
# Detecting rank events by tensor powers

For a lattice-closed family in pure systems. At scale 3^n, detect
means that we have calculations approximating the scaled indicator
(scalar shift) to error O(2^n) at every sample. Detection is closed
under conjunction. Detect the sign of a rank by taking tensor powers
of order 4^n and clipping to [0,3^n]. Purity gives fluctuation of order
square root of power, i.e. negligible on this scale.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

noncomputable section

namespace Joint

variable {C : Ac} [Tensor C] [Rows C] {ι : Type*} {L : ι → LMS C}
  (F : Family L) {A : Row C} {x y : ∀ i, L i A}

/-- Family is closed under pointwise binary lattice operations. -/
structure LatticeClosed : Prop where
  sup {A : Row C} {x y : ∀ i, L i A} : F.has x → F.has y → F.has (x ⊔ y)
  inf {A : Row C} {x y : ∀ i, L i A} : F.has x → F.has y → F.has (x ⊓ y)

@[expose]
def Detect (s : Set ι) : Prop :=
  ∃ (B : ℕ → Row C) (x : ∀ n i, L i (B n)),
    (∀ n, F.has (x n)) ∧
    (∀ n i, 0 ≤ x n i ∧ x n i ≤ shift 0 (3^n)) ∧
    ∀ i, ∃ K : ℝ, ∀ᶠ n in atTop,
      dist (x n i) (shift 0 (s.indicator (fun _ => 3^n) i)) ≤ 2^n * K

variable {F} {s t : Set ι}

private lemma detect_of (h : LatticeClosed F) {B : ℕ → Row C}
    {x : ∀ n i, L i (B n)} (hx : ∀ n, F.has (x n))
    (ha : ∀ i, ∃ K : ℝ, ∀ᶠ n in atTop, ∃ r,
      dist (x n i) (shift 0 r) ≤ 2^n * K ∧ (i ∈ s → 3^n ≤ r) ∧ (i ∉ s → r ≤ 0)) :
    Detect F s := by
  refine ⟨B, fun n i => (x n i ⊓ shift 0 (3^n)) ⊔ 0, fun n =>
    h.sup (h.inf (hx n) (F.shift (F.zero _) _)) (F.zero _),
    fun n i => ⟨le_sup_right, sup_le inf_le_right (le_shift _ (by positivity))⟩,
    fun i => ?_⟩
  obtain ⟨K, ha⟩ := ha i
  refine ⟨K, ?_⟩
  filter_upwards [ha] with n hn
  obtain ⟨r, hr, h₁, h₀⟩ := hn
  have p : shift (0 : L i (B n)) (s.indicator (fun _ => 3^n) i) =
      (shift 0 r ⊓ shift 0 (3^n)) ⊔ 0 := by
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi, inf_eq_right.mpr (shift_mono_right _ (h₁ hi)),
        sup_eq_left.mpr (le_shift _ (by positivity))]
    · rw [Set.indicator_of_notMem hi, shift_zero,
        sup_eq_right.mpr (inf_le_left.trans (shift_le _ (h₀ hi)))]
  rw [p]
  exact (BTMetric.dist_sup_right_le ..).trans ((BTMetric.dist_inf_right_le ..).trans hr)

lemma detect_inter (h : LatticeClosed F) (hs : Detect F s) (ht : Detect F t) :
    Detect F (s ∩ t) := by
  obtain ⟨A, x, hx, -, xs⟩ := hs
  obtain ⟨B, y, hy, -, yt⟩ := ht
  refine detect_of h (fun n => F.shift (F.mul (hx n) (hy n)) (-(3^n))) (fun i => ?_)
  obtain ⟨a, ha⟩ := xs i
  obtain ⟨b, hb⟩ := yt i
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with n xn yn
  refine ⟨s.indicator (fun _ => 3^n) i + t.indicator (fun _ => 3^n) i + -(3^n), ?_, ?_⟩
  · rw [← shift_shift, BTMetric.dist_shift_shift, mul_add]
    have H := ((L i).dist_mul_le ..).trans (add_le_add xn yn)
    rwa [shift_mul_shift, mul_zero_zero] at H
  · have p : 0 ≤ (3:ℝ)^n := by positivity
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [hi, hj, p]

private def varDist {S : LMS C} (x : S A) := dist x (shift 0 (rk x))

private lemma var_mul {S : LMS C} [S.Pure] (x : S A) :
    varDist (S.mul x x) ^ 2 = 2 * varDist x ^ 2 := by
  have e {B} (z : S B) : varDist z = dist (shift z (-rk z)) 0 := by
    unfold varDist
    rw [← BTMetric.dist_shift_shift _ _ (-rk z), shift_shift, add_neg_cancel, shift_zero]
  rw [e, e, rk_mul, neg_add, ← shift_mul_shift]
  exact Pure.centered _ (by simp [rk_shift])

private lemma power [∀ i, (L i).Pure] (hx : F.has x) (n : ℕ) :
    ∃ (B : Row C) (y : ∀ i, L i B), F.has y ∧ ∀ i,
      rk (y i) = 4^n * rk (x i) ∧ varDist (y i) = 2^n * varDist (x i) := by
  induction n with
  | zero => exact ⟨_, x, hx, by simp⟩
  | succ n ih =>
    obtain ⟨B, y, hy, h⟩ := ih
    refine ⟨_, _, F.mul (F.mul hy hy) (F.mul hy hy), fun i => ⟨?_, ?_⟩⟩
    · rw [rk_mul, rk_mul, (h i).1, pow_succ]; ring
    · refine (sq_eq_sq₀ ?_ ?_).mp ?_
      · exact dist_nonneg
      · exact mul_nonneg (by positivity) dist_nonneg
      rw [var_mul, var_mul, (h i).2, pow_succ]
      ring

private lemma detect_pos [∀ i, (L i).Pure] (h : LatticeClosed F) (hx : F.has x) :
    Detect F {i | 0 < rk (x i)} := by
  choose B y hy he using power hx
  refine detect_of h hy (fun i => ⟨varDist (x i), ?_⟩)
  have H : ∀ᶠ n : ℕ in atTop, 0 < rk (x i) → 3^n ≤ 4^n * rk (x i) := by
    by_cases p : 0 < rk (x i)
    · have q : Tendsto (fun n : ℕ => ((3:ℝ) / 4)^n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      filter_upwards [q.eventually (ge_mem_nhds p)] with n hn _
      rwa [← div_le_iff₀' (by positivity), ← div_pow]
    · exact Eventually.of_forall fun _ h => (p h).elim
  filter_upwards [H] with n hn
  refine ⟨rk (y n i), (he n i).2.le, ?_⟩
  rw [(he n i).1]
  exact ⟨hn, fun p => mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp p)⟩

lemma detect_lt [∀ i, (L i).Pure] (h : LatticeClosed F) (hx : F.has x) (c : ℝ) :
    Detect F {i | c < rk (x i)} := by
  simpa only [rk_shift, mass, one_mul, ← sub_eq_add_neg, sub_pos] using
    detect_pos h (F.shift hx (-c))

lemma Detect.tendsto (hs : Detect F s) :
    ∃ (B : ℕ → Row C) (x : ∀ n i, L i (B n)),
      (∀ n, F.has (x n)) ∧
      (∀ n i, ‖rk (x n i) / 3^n‖ ≤ 1) ∧
      ∀ i, Tendsto (fun n => rk (x n i) / 3^n) atTop (𝓝 (s.indicator (fun _ => (1:ℝ)) i)) := by
  obtain ⟨B, x, hx, hb, he⟩ := hs
  refine ⟨B, x, hx, fun n i => ?_, fun i => ?_⟩
  · have lo : 0 ≤ rk (x n i) := by simpa using rk_mono (hb n i).1
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    simpa [rk_shift] using rk_mono (hb n i).2
  · obtain ⟨K, he⟩ := he i
    have H : Tendsto (fun n : ℕ => ((2:ℝ)/3)^n * K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_const K
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ H
    filter_upwards [he] with n hn
    have p := BTMetric.abs_rk_sub_le_dist (x n i)
      (shift 0 (s.indicator (fun _ => 3^n) i))
    rw [rk_shift, mass, Real.sqrt_one, rk_zero, zero_add, one_mul, one_mul] at p
    have d : 0 < (3:ℝ)^n := by positivity
    have eq : s.indicator (fun _ => (1:ℝ)) i =
        s.indicator (fun _ => 3^n) i / 3^n := by
      by_cases h : i ∈ s <;> simp [h, d.ne']
    rw [Real.dist_eq, eq, ← sub_div, abs_div, abs_of_pos d, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (p.trans hn) d.le

end Joint
end

end OAI.NumberTheory.Langlands.LMS

end

/-!
## A joint-law determination lemma

A family in pure systems. Compare two ways of sampling the index,
with the same expected rank for every member. All ranks, gaps and
distances have the same joint distribution. Indeed detection gives
this for ranks, by π-system uniqueness on a suitable σ-algebra;
then recover distances via readability.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

noncomputable section

namespace Joint

variable {C : Ac} [Tensor C] [Rows C] {ι : Type*} {L : ι → LMS C}
  (F : Family L) {A : Row C} {x y : ∀ i, L i A}

/-- Events used to compare two laws. -/
@[instance_reducible] def events : MeasurableSpace ι := .generateFrom {s | Detect F s}

variable {F}

section
variable [∀ i, (L i).Pure]

lemma measurable_rk (h : LatticeClosed F) (hx : F.has x) :
    Measurable[events F] (fun i => rk (x i)) :=
  measurable_of_Ioi fun c =>
    MeasurableSpace.measurableSet_generateFrom (show Detect F _ from detect_lt h hx c)

lemma measurable_gap (h : LatticeClosed F) (hx : F.has x) (hy : F.has y) :
    Measurable[events F] (fun i => gap (x i) (y i)) :=
  (measurable_rk h hx).sub (measurable_rk h (h.inf hx hy))

lemma measurable_dist (h : LatticeClosed F) (hx : F.has x) (hy : F.has y) :
    Measurable[events F] (fun i => dist (x i) (y i)) := by
  let := events F
  have hr : Readable (ι := ι) Measurable :=
    { const _ := measurable_const
      op _ hf _ _ ha hb := hf.measurable.comp (ha.prodMk hb)
      lim hm hlim := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hlim) }
  exact ReadRank.dist (fun _ _ => measurable_rk h) hr (fun _ _ _ => h.sup) hx hy

end

open Set

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma approx_indicator {u : Ω → ι} {s : Set ι} {f : ℕ → ι → ℝ}
    (hb : ∀ n i, ‖f n i‖ ≤ 1)
    (ht : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (s.indicator (fun _ => 1) i)))
    (hm : ∀ n, AEMeasurable (fun ω => f n (u ω)) μ) :
    NullMeasurableSet (u ⁻¹' s) μ ∧
      Tendsto (fun n => ∫ ω, f n (u ω) ∂μ) atTop (𝓝 (μ.real (u ⁻¹' s))) := by
  have h : ∀ᵐ ω ∂μ, Tendsto (fun n => f n (u ω)) atTop
      (𝓝 ((u ⁻¹' s).indicator (fun _ => 1) ω)) :=
    .of_forall fun ω => ht (u ω)
  have e : (u ⁻¹' s).indicator (fun _ => (1:ℝ)) ⁻¹' {1} = u ⁻¹' s := by
    ext ω
    simp [Set.indicator]
  have hs : NullMeasurableSet (u ⁻¹' s) μ :=
    e ▸ (aemeasurable_of_tendsto_metrizable_ae _ hm h).nullMeasurableSet_preimage
      (measurableSet_singleton 1)
  have k := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun _ => hb n _) h
  rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one] at k
  exact ⟨hs, k⟩

theorem mass_eq {u : Ω → ι} {v : Ξ → ι} (h : LatticeClosed F)
    (hm : ∀ ⦃A⦄ ⦃x : ∀ i, L i A⦄, F.has x →
      Integrable (fun ω => rk (x (u ω))) μ ∧ Integrable (fun ξ => rk (x (v ξ))) ν ∧
      ∫ ω, rk (x (u ω)) ∂μ = ∫ ξ, rk (x (v ξ)) ∂ν)
    {s : Set ι} (hs : MeasurableSet[events F] s) :
    NullMeasurableSet (u ⁻¹' s) μ ∧ NullMeasurableSet (v ⁻¹' s) ν ∧
      μ (u ⁻¹' s) = ν (v ⁻¹' s) := by
  let := events F
  induction s, hs using MeasurableSpace.induction_on_inter
      (show events F = .generateFrom {s | Detect F s} from rfl)
      (fun _ a _ b _ => detect_inter h a b) with
  | empty => simp
  | basic t ht =>
    obtain ⟨B, x, hx, hb, hl⟩ := Detect.tendsto ht
    obtain ⟨hu, ku⟩ := approx_indicator (u := u) hb hl
      (fun n => (hm (hx n)).1.aemeasurable.div_const _)
    obtain ⟨hv, kv⟩ := approx_indicator (u := v) hb hl
      (fun n => (hm (hx n)).2.1.aemeasurable.div_const _)
    refine ⟨hu, hv, (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (tendsto_nhds_unique ku (kv.congr fun n => ?_))⟩
    rw [integral_div, integral_div, (hm (hx n)).2.2]
  | compl t _ ih =>
    rw [preimage_compl, preimage_compl]
    refine ⟨ih.1.compl, ih.2.1.compl, ?_⟩
    rw [measure_compl₀ ih.1 (measure_ne_top _ _), measure_compl₀ ih.2.1 (measure_ne_top _ _),
      measure_univ, measure_univ, ih.2.2]
  | iUnion t hd _ ih =>
    rw [preimage_iUnion, preimage_iUnion]
    refine ⟨.iUnion (fun i => (ih i).1), .iUnion (fun i => (ih i).2.1), ?_⟩
    rw [measure_iUnion₀ _ (fun i => (ih i).1), measure_iUnion₀ _ (fun i => (ih i).2.1)]
    · exact tsum_congr fun i => (ih i).2.2
    all_goals exact fun _ _ hij => ((hd hij).preimage _).aedisjoint

end Joint
end

end OAI.NumberTheory.Langlands.LMS
