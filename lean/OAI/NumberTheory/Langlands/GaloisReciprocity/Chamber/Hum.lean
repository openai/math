module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Unit-probability centered Bell law

Simple moment and rigidity lemmas for physical flags and voice outputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open MeasureTheory ProbabilityTheory

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {F G : Score2 L} {v w : ℝ}

/-- Centered Gaussian law of variance v (probability normalization). -/
def Hum (F : Score2 L) (v : ℝ) : Prop :=
  0 ≤ v ∧ F.law = gaussianReal 0 v.toNNReal

namespace Hum

lemma nonneg (h : Hum F v) : 0 ≤ v := h.1

lemma law (h : Hum F v) : F.law = gaussianReal 0 v.toNNReal := h.2

lemma mean (h : Hum F v) : F.mean = 0 := by
  rw [Score.mean, h.law, integral_id_gaussianReal]

variable [CutOK L]

lemma pair_self (h : Hum F v) : F.pair F = v := by
  rw [F.realizes.pair F.realizes, F.law_grid, h.law]
  simp only [← pow_two]
  have e := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 v.toNNReal)
    measurable_id.aemeasurable integral_id_gaussianReal
  rw [variance_id_gaussianReal, Real.coe_toNNReal v h.nonneg] at e
  exact e.symm

lemma dist_sq (h : Hum F v) : dist F 0 ^ 2 = v := by
  rw [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq, h.pair_self]

lemma eq_zero (h : Hum F 0) : F = 0 :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp h.dist_sq)

lemma zero (h : rk (⊤ : L) = 1) : Hum (0 : Score2 L) 0 := by
  let T := (0 : Score L).grid
  refine ⟨le_rfl, ?_⟩
  rw [Score2.toScore_zero, T.realizes_zero.law, Real.toNNReal_zero, gaussianReal_zero_var,
    Measure.map_const, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    T.total, h, ENNReal.ofReal_one, one_smul]

lemma scale (h : Hum F v) {a : ℝ} (ha : 0 ≤ a) : Hum (F.scale a) (a^2 * v) := by
  refine ⟨mul_nonneg (sq_nonneg _) h.nonneg, ?_⟩
  rw [Score2.toScore_scale, (F.realizes.scale ha).law, F.law_grid, h.law,
    gaussianReal_map_const_mul, Real.toNNReal_mul (sq_nonneg _), mul_zero]
  congr 2

  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm

lemma pair_of_add (hf : Hum F v) (hg : Hum G w) {c : ℝ}
    (h : Hum (F + G) (v + w + 2*c)) : F.pair G = c := by
  have := h.pair_self
  rw [Score2.toScore_add, Score.add_pair_self F.l2 G.l2, hf.pair_self, hg.pair_self] at this
  linarith

end Hum

variable [CutOK L]

lemma eq_of_pair_ge (hf : F.pair F = v) (hg : G.pair G = v)
    (h : v ≤ F.pair G) : F = G := by
  apply dist_eq_zero.mp
  suffices dist F G ^ 2 ≤ 0 from sq_eq_zero_iff.mp (this.antisymm (sq_nonneg _))
  rw [Score2.dist_eq, Score.d2_sq F.l2 G.l2, hf, hg]
  linarith

lemma opp_pair (h : F + G = 0) : F.pair G = -F.pair F := by
  have H := Score.add_pair_self F.l2 G.l2
  have a := Score.pair_add_le F.l2 G.l2 F.l2
  have b := Score.pair_add_le F.l2 G.l2 G.l2
  rw [← Score2.toScore_add, h, Score2.toScore_zero, Score.zero_pair] at H a b
  rw [Score.pair_comm G.toScore F] at a
  linarith

lemma pair_sum_nonpos (h : F + G = 0) (A : Score2 L) :
    F.pair A + G.pair A ≤ 0 := by
  simpa only [← Score2.toScore_add, h, Score2.toScore_zero, Score.zero_pair]
    using Score.pair_add_le F.l2 G.l2 A.l2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
