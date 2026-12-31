module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Steps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Canon
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.GammaGap
import OAI.NumberTheory.Langlands.ExplicitDigamma

/-! # Digamma steps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe MeasureTheory

open Set
open Complex (I)

private def half : ℝ := 1/2
private theorem hp : 0 < half := by norm_num [half]
private def shift (z : ℂ) := 1/2+z
private theorem lo {z : ℂ} (hz : 0 ≤ z.re) : half ≤ (shift z).re := by
  simpa [half, shift] using hz

private lemma lip :
    ∃ C, LipschitzOnWith C psi {z | 0 ≤ z.re} := by
  let M := ∫ x in Ioi (0 : ℝ), archDensity half x * x
  refine ⟨M.toNNReal, lipschitzOnWith_iff_dist_le_mul.2 ?_⟩
  intro z hz w hw
  have hz := lo hz
  have hw := lo hw
  rw [Real.dist_eq, psi, psi, ← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  change ‖digammaℝ (shift z) - digammaℝ (shift w)‖ ≤ _
  rw [digammaℝ_sub_eq_integral_archKernel (hp.trans_le hz) (hp.trans_le hw)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show M ≤ M.toNNReal by simp) dist_nonneg)
  dsimp [M]
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((integrable_archDensity_mul hp).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  convert norm_archKernel_sub_le hx hw hz using 1
  rw [dist_comm, dist_eq_norm]
  simp [shift]; ring

lemma Tools.gentle (z : ℂ) (hz : 0 ≤ z.re) :
    Gentle fun t => psi (z + t * I) := by
  obtain ⟨C,h⟩ := lip
  have into (t : ℝ) : 0 ≤ (z + t * I).re := by simpa
  refine ⟨h.continuousOn.comp_continuous (by fun_prop) into, |psi z| + C, fun t => ?_⟩
  have a : |psi (z + t * I) - psi z| ≤ C * |t| := by
    simpa [dist_eq_norm] using h.dist_le_mul _ (into t) _ hz
  linarith [abs_sub_abs_le_abs_sub (psi (z + t * I)) (psi z),
    mul_nonneg (abs_nonneg (psi z)) (abs_nonneg t), C.coe_nonneg]

private lemma walk {z : ℂ} (hz : 0 ≤ z.re) : psi z = gap z + psi 0 := by
  rw [← sub_eq_iff_eq_add, psi, psi, add_zero, ← Complex.sub_re]
  have ha := hp.trans_le (lo hz)
  have hb : 0 < (1/2:ℂ).re := by norm_num
  change (digammaℝ (shift z) - _).re = _
  rw [digammaℝ_sub_eq_integral_archKernel ha hb]
  exact (integral_re (integrable_archKernel_sub hb ha)).symm

private lemma chart {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    G b t = gapPair (b + t * I) + (2 * psi 0 + gap 1) := by
  unfold G gapPair
  rw [add_right_comm, walk (by simpa), walk (z := b + t * I + 1) (by simp; linarith)]
  ring

private lemma path {b : ℝ} (hb : 0 ≤ b) : J b = gapPair b := by
  rw [J, chart hb, chart le_rfl]; simp [gapPair_zero]

private lemma small {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    gap (b+t*I) - gap b ≤ gap (a+t*I) - gap a := by
  have hb := ha.trans hab
  rw [gap,gap, ← integral_sub (integrable_gapFn (by simpa)) (integrable_gapFn (by simpa)),
      gap,gap, ← integral_sub (integrable_gapFn (by simpa)) (integrable_gapFn (by simpa))]
  refine setIntegral_mono_on
    ((integrable_gapFn (by simpa)).sub (integrable_gapFn (by simpa)))
    ((integrable_gapFn (by simpa)).sub (integrable_gapFn (by simpa)))
    measurableSet_Ioi ?_
  intro x hx
  simp only [gapFn_eq, ← sub_div]
  have xpos : 0 < x := hx
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have cmp : Real.exp (-(1/2+b)*x) ≤ Real.exp (-(1/2+a)*x) :=
    Real.exp_le_exp.mpr (by gcongr)
  simp [-Real.exp_le_exp] at cmp ⊢
  linarith [mul_nonneg (sub_nonneg.mpr cmp) (sub_nonneg.mpr (Real.cos_le_one (t*x)))]

open scoped ComplexConjugate

lemma Tools.continuous : ContinuousOn J (Ici 0) := by
  obtain ⟨_,h⟩ := lip
  unfold J G
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
  · exact h.continuousOn.comp' (by fun_prop) (by simp [MapsTo])
  · exact h.continuousOn.comp' (by fun_prop) (by simp [MapsTo]; intros; linarith)

lemma Tools.strictMono : StrictMonoOn J (Ici 0) := by
  intro a ha b hb h
  rw [path ha, path hb]
  exact gapPair_lt ha h

lemma Tools.mid {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ b) :
    J a + J b < 2 * J ((a+b)/2) := by
  rw [path ha, path hb, path (by positivity)]
  exact gapPair_mid ha hb h

lemma Tools.J_nat (n : ℕ) : J n = rate n false := by
  rw [path (by positivity), Complex.ofReal_natCast, gapPair_nat]

lemma Tools.min_t {b t} (hb : 0 ≤ b) (ht : t ≠ 0) : G b 0 < G b t := by
  rw [chart hb, chart hb]
  simpa using gapPair_re_lt (z := b + t * I) (by simpa) (by simpa)

lemma Tools.bound {b} (hb : 0 ≤ b) (t) : G b t ≤ G 0 t + J b := by
  rw [chart hb, chart le_rfl, path hb]
  have g := small le_rfl hb t
  have h := small zero_le_one (b := b+1) (by linarith) t
  push_cast at g h ⊢
  rw [gap_zero] at g
  unfold gapPair
  rw [zero_add] at g
  rw [add_right_comm, zero_add, add_comm (t * I) 1]
  linarith

lemma Tools.correction_nonneg (t) : 0 ≤ correction t := by
  apply correction_nonneg_of
  rw [walk (by simp), walk (z := t * I) (by simp)]
  simpa using gap_conj (t * I)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

