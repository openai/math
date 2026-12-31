module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Band certificates

Supported on finitely many adjacent strips, fitting under both
mass profiles and paying out a specified amount against a test
function. A lower Darboux approximation lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open MeasureTheory Set Filter

inductive Band (h k g : ℝ → ℝ) : ℝ → ℝ → Prop
  | nil (x) : Band h k g x 0
  | cons {x y m bill} : x ≤ y → 0 ≤ m →
      m ≤ h x - h y → m ≤ k x - k y →
      Band h k g y bill → Band h k g x (m * g x + bill)

variable {h k g : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

private lemma lower
    (mg : Monotone g) (ig : Integrable g μ)
    (pay : ∀ x y, x ≤ y →
      μ.real (Ico x y) ≤ h x - h y ∧ μ.real (Ico x y) ≤ k x - k y)
    {d : ℝ} (hd : 0 < d) (n : ℕ) {a b : ℝ} (le : a ≤ b)
    (small : μ.real (Ioc a b) < n * d) :
    ∃ bill, Band h k g a bill ∧
      (∫ x in a..b, g x ∂μ) ≤ bill + d * (g b - g a) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at small
    exact (not_lt.mpr measureReal_nonneg small).elim
  | succ n ih =>
    obtain ⟨c, hac, hcb, sc, bill, band, right⟩ :
        ∃ c, a ≤ c ∧ c ≤ b ∧ μ.real (Ioc a c) ≤ d ∧
          ∃ bill, Band h k g c bill ∧
            (∫ x in c..b, g x ∂μ) ≤ bill + d * (g b - g c) := by
      rcases le_total (μ.real (Ioc a b)) d with one|peel
      · exact ⟨b, le, le_rfl, one, 0, .nil b, by simp⟩
      · have con : ContinuousOn (fun c => μ.real (Ioc a c)) (Icc a b) := by
          simpa only [setIntegral_const, smul_eq_mul, mul_one] using
            (intervalIntegral.continuousOn_primitive (μ := μ) (a := a) (b := b)
              (integrable_const (1 : ℝ)).integrableOn)
        obtain ⟨c, ⟨hac, hcb⟩, eq⟩ :=
          intermediate_value_Icc le con (a := a) (b := b)
            (show d ∈ Icc _ _ from ⟨by simpa using hd.le, peel⟩)
        refine ⟨c, hac, hcb, eq.le, ih hcb ?_⟩
        dsimp at eq
        rw [← Ioc_union_Ioc_eq_Ioc hac hcb,
          measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, eq,
          Nat.cast_succ, add_mul, one_mul] at small
        linarith
    have p := pay a c hac
    rw [show μ.real (Ico a c) = μ.real (Ioc a c) from
      congrArg ENNReal.toReal (measure_congr Ico_ae_eq_Ioc)] at p
    refine ⟨_, .cons hac measureReal_nonneg p.1 p.2 band, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      ig.intervalIntegrable ig.intervalIntegrable]
    refine le_trans (add_le_add
      (intervalIntegral.integral_mono_on hac ig.intervalIntegrable
        (integrable_const (g c)).intervalIntegrable fun _ hx => mg hx.2)
      right) ?_
    rw [intervalIntegral.integral_of_le hac, setIntegral_const, smul_eq_mul]
    linear_combination mul_le_mul_of_nonneg_right sc (sub_nonneg.mpr (mg hac))

lemma Band.exists_big
    (mg : Monotone g) (ig : Integrable g μ) (bd : ∀ x, g x ∈ Icc 0 1)
    (pay : ∀ x y, x ≤ y →
      μ.real (Ico x y) ≤ h x - h y ∧ μ.real (Ico x y) ≤ k x - k y)
    {t : ℝ} (ht : t < ∫ x, g x ∂μ) :
    ∃ x bill, Band h k g x bill ∧ t ≤ bill := by
  obtain ⟨d, hd, td⟩ : ∃ d, 0 < d ∧ t + d < ∫ x, g x ∂μ := by
    refine ⟨((∫ x, g x ∂μ) - t)/2, by linarith, by linarith⟩
  have l := intervalIntegral_tendsto_integral ig tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨b, hb, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (l.eventually (lt_mem_nhds td))).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (μ.real (Ioc (-b) b) / d)
  obtain ⟨bill, band, e⟩ :=
    lower mg ig pay hd n ((neg_nonpos.mpr hb).trans hb) ((div_lt_iff₀ hd).mp hn)
  refine ⟨_, bill, band, ?_⟩
  have v := h.trans_le e
  nlinarith [(bd b).2, (bd (-b)).1]

/-- If set integrals against the two mass measures agree sufficiently,
build a common band of high payout. -/
lemma Band.of_setIntegral
    {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℝ} (q0 : 0 ≤ q) (hq : q < 1)
    (mg : Monotone g) (bd : ∀ x, g x ∈ Icc 0 1)
    (pay : ∀ x y, x ≤ y →
      μ.real (Ico x y) ≤ h x - h y ∧ ν.real (Ico x y) ≤ k x - k y)
    (gap : ∀ s : Set ℝ, MeasurableSet s →
      |(∫ x in s, g x ∂ν) - ∫ x in s, g x ∂μ| <
        (1 - q) * ∫ x, g x ∂μ) :
    ∃ x bill, Band h k g x bill ∧ (q * ∫ x, g x ∂μ) ≤ bill ∧ (q * ∫ x, g x ∂ν) ≤ bill := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  let m := μ.restrict s + ν.restrict sᶜ
  have left : m ≤ μ :=
    (add_le_add le_rfl hs.ge_on_compl).trans_eq
      (Measure.restrict_add_restrict_compl hs.measurableSet)
  have right : m ≤ ν :=
    (add_le_add hs.le_on le_rfl).trans_eq
      (Measure.restrict_add_restrict_compl hs.measurableSet)
  let : NullSingletonClass m :=
    ⟨fun a => nonpos_iff_eq_zero.mp ((left {a}).trans_eq (measure_singleton _))⟩
  have ig (u : Measure ℝ) [IsFiniteMeasure u] : Integrable g u :=
    Integrable.of_bound mg.measurable.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (bd x).1]
      exact (bd x).2)
  have split (u : Measure ℝ) [IsFiniteMeasure u] :
      (∫ x, g x ∂u) = (∫ x in s, g x ∂u) + ∫ x in sᶜ, g x ∂u := by
    rw [← integral_add_measure (ig _) (ig _),
      Measure.restrict_add_restrict_compl hs.measurableSet]
  have good : max (q * ∫ x, g x ∂μ) (q * ∫ x, g x ∂ν) < ∫ x, g x ∂m := by
    unfold m
    rw [integral_add_measure (ig _) (ig _)]
    have a := (abs_lt.mp (gap _ hs.measurableSet.compl)).1
    have b := (abs_lt.mp (gap _ hs.measurableSet)).2
    rcases le_total (∫ x, g x ∂ν) (∫ x, g x ∂μ) with l|l
    · rw [max_eq_left (mul_le_mul_of_nonneg_left l q0)]
      linarith only [a, split μ]
    · rw [max_eq_right (mul_le_mul_of_nonneg_left l q0)]
      linarith only [b, split ν, mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hq.le)]
  obtain ⟨x, bill, band, v⟩ := exists_big mg (ig m) bd (fun x y hxy => ⟨
      (ENNReal.toReal_mono (measure_ne_top _ _) (left _)).trans (pay x y hxy).1,
      (ENNReal.toReal_mono (measure_ne_top _ _) (right _)).trans (pay x y hxy).2⟩)
    good
  exact ⟨x, bill, band, max_le_iff.mp v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
