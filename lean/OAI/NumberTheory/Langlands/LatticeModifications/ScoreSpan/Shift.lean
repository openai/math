module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Band
public import OAI.NumberTheory.Langlands.Mills
import OAI.NumberTheory.Langlands.LatticeModifications.ScaleProof

/-!
# Numeric shift estimate

Applying the Prefix scale estimate and a Hahn decomposition,
extract a common lower Darboux sum of high payout for both
unscored-shifted and scored profiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open ProbabilityTheory MeasureTheory Real Set Filter

/-- Pilot tail. -/
def pilot (a : NNReal) (y : ℝ) := (gaussianReal 0 a).real (Ici y)

/-- Complement profile. -/
def remainder (m : Micro) (b : NNReal) (y : ℝ) := pilot b (m.peak ^ 2 - y)

/-- Micro-size goodness criterion. -/
def Paid (m : Micro) (D q : ℝ) : Prop :=
  ∀ a b : NNReal, m.peak ≤ (a : ℝ) → (a : ℝ) + b = m.peak ^ 2 →
    ∀ s : ℝ, |s| ≤ D →
    ∃ x bill, Band (fun y => exp (-s) * pilot a y)
        (fun y => pilot a (y+s)) (remainder m b) x bill ∧
      q * (exp (-s) * m.leafTail 0) ≤ bill ∧ q * m.leafTail s ≤ bill

lemma pilot_anti (a : NNReal) : Antitone (pilot a) :=
  fun _ _ le => measureReal_mono (Ici_subset_Ici.mpr le)

private lemma diff (μ : Measure ℝ) [IsFiniteMeasure μ] {x y} (le : x ≤ y) :
    μ.real (Ico x y) = μ.real (Ici x) - μ.real (Ici y) := by
  refine eq_sub_of_add_eq ?_
  rw [← measureReal_union (by exact disjoint_left.mpr fun _ h k => h.2.not_ge k) measurableSet_Ici,
      Ico_union_Ici_eq_Ici le]

lemma paid (D : ℝ) {q : ℝ} (q0 : 0 ≤ q) (hq : q < 1) :
    ∀ᶠ m in comap Micro.M atTop, Paid m D q := by
  let δ := ((1 - q) * exp (-D)) / 2
  have q1 : 0 < 1 - q := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [ScaleProof.eventual D hd] with m hm a b pa ab s hs
  let r : NNReal := ⟨exp (-s), (exp_pos _).le⟩
  let μ := r • gaussianReal 0 a
  let ν := gaussianReal (-s) a
  have nv : (gaussianReal 0 a).map (fun y => y - s) = ν := by
    rw [gaussianReal_map_sub_const, zero_sub]
  have mg : Monotone (remainder m b) :=
    fun _ _ le => pilot_anti b (sub_le_sub_left le _)
  have bd (y : ℝ) : remainder m b y ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have tot (t : ℝ) : (∫ y, remainder m b y ∂gaussianReal (-t) a) = m.leafTail t := by
    simpa only [sub_zero, remainder, pilot] using ScaleProof.total m 0 ab t
  have im (f : ℝ → ℝ) : (∫ y, f y ∂μ) = exp (-s) * (∫ y, f y ∂gaussianReal 0 a) :=
    integral_smul_nnreal_measure f r
  have tot0 : (∫ y, remainder m b y ∂μ) = exp (-s) * m.leafTail 0 := by
    rw [im, ← tot, neg_zero]
  have ap := m.peak_pos.trans_le pa
  let : NullSingletonClass (gaussianReal 0 a) :=
    nullSingletonClass_gaussianReal (by exact_mod_cast ap.ne')
  let : NullSingletonClass μ := ⟨by intro; simp [μ]⟩
  rw [← tot0, ← tot s]
  refine Band.of_setIntegral q0 hq mg bd ?_ ?_
  · have p (x : ℝ) : μ.real (Ici x) = exp (-s) * pilot a x := by
      change ((r : ENNReal) * (gaussianReal 0 a) _).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      rfl
    have v (x : ℝ) : ν.real (Ici x) = pilot a (x+s) := by
      rw [← nv, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
      have pre : (fun y => y - s) ⁻¹' Ici x = Ici (x+s) :=
        Set.ext fun y => (le_sub_iff_add_le : x ≤ y - s ↔ _)
      rw [pre]
      rfl
    intro x y le
    exact ⟨by rw [diff μ le, p, p], by rw [diff ν le, v, v]⟩
  · intro U hU
    let f := U.indicator (remainder m b)
    have mf : Measurable f := mg.measurable.indicator hU
    have bd1 (y : ℝ) : f y ∈ Icc 0 (remainder m b y) := by
      by_cases e : y ∈ U <;> simp [f, e, (bd y).1]
    have D0 : 0 ≤ D := (abs_nonneg _).trans hs
    have e := hm pa ab (T := 1) zero_le_one mf (fun y => (bd1 y).1)
      (fun y => by
        rw [one_mul]
        refine (bd1 y).2.trans (pilot_anti b ?_)
        linarith)
      hs
    have iv : (∫ y, f y ∂ν) = ∫ y, f (y - s) ∂gaussianReal 0 a := by
      rw [← nv]
      exact integral_map (measurable_id.sub_const s).aemeasurable
        mf.aestronglyMeasurable
    change |(∫ y in U, remainder m b y ∂ν) - _| < _
    rw [← integral_indicator hU, ← integral_indicator hU, iv, im f, tot0]
    refine e.trans_lt ?_
    rw [mul_one, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (m.leafTail_pos _)
    have l : δ < (1 - q) * exp (-D) := half_lt_self (by positivity)
    exact l.trans_le (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans hs))) q1.le)

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
