module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.FinLaw.Basic
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Comparing expected pairings via shifted second moments

A threshold-shifted comparison of expected cut rank in one variable
controls expected shifted second moment over bounded scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open MeasureTheory Filter Set

variable {L : Type} [CompleteLattice L] [Ranked L]

def shifted (a : ℝ) (F : Score L) : ℝ :=
  F.pair F + 2*a*F.mean + a^2 * rk (⊤ : L)

variable [CutOK L] {F : Score L} {R a d : ℝ}

lemma shifted_add {G} (hf : F.InRange (-R) R) (hg : G.InRange (-R) R) :
    shifted a (F+G) = shifted a F + shifted a G + 2*F.pair G - a^2*rk (⊤ : L) := by
  have lf : F.L2 := Score.Bounded.l2 ⟨_,_,hf⟩
  have lg : G.L2 := Score.Bounded.l2 ⟨_,_,hg⟩
  unfold shifted
  rw [Score.add_pair_self lf lg, Score.mean_add lf.l1 lg.l1]
  ring

private lemma shifted_bump (hf : F.InRange (-R) R) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    shifted (R+d) F ≤ shifted R F + d*(4*R+1)*rk (⊤ : L) := by
  have lf : F.L2 := Score.Bounded.l2 ⟨_,_,hf⟩
  have hm := Score.mean_monotone lf.l1 ((Score.bounded_constant R).l2.l1) hf.2
  rw [Score.mean_constant] at hm
  unfold shifted
  linarith [mul_le_mul_of_nonneg_left hm hd,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hd)
      (rk_nonneg (⊤ : L))]

private lemma shifted_layer (hf : F.InRange (-R) R) (ha : R ≤ a) (ha' : a ≤ R+1) :
    shifted a F = ∫ t in Ioc 0 ((2*R+1)^2), rk (F.ge (√t - a)) := by
  have i2 : Integrable (fun x => x^2) F.law := Score.Bounded.l2 ⟨_,_,hf⟩
  have i1 : Integrable (fun x => 2*a*x) F.law :=
    Integrable.const_mul (Score.L2.l1 i2) _
  have eq : (fun x : ℝ => (x+a)^2) = (fun x => x^2 + 2*a*x + a^2) :=
    funext fun _ => by ring
  have i : Integrable (fun x => (x+a)^2) F.law := by
    rw [eq]; exact (i2.add i1).add (integrable_const _)
  have ae := Score.ae_mem_iff.mpr hf
  trans ∫ x, (x+a)^2 ∂F.law
  · have ii : Integrable (fun x => x^2 + 2*a*x) F.law := i2.add i1
    rw [eq, integral_add ii (integrable_const _)]
    rw [integral_add i2 i1, integral_const_mul, integral_const, smul_eq_mul, F.law_real_univ]
    rw [shifted, Score.pair_self_eq_integral, Score.mean, mul_comm (a^2)]
  rw [i.integral_eq_integral_Ioc_meas_le (M := (2*R+1)^2)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← F.law_real_Ici]
    apply measureReal_congr
    filter_upwards [ae] with x hx
    exact propext ((Real.sqrt_le_left (by linarith [hx.1])).symm.trans sub_le_iff_le_add.symm)
  · filter_upwards [ae] with x hx
    exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _

omit [CutOK L] in
private lemma int_layer (F : Score L) (a M : ℝ) :
    Integrable (fun t => rk (F.ge (√t - a))) (volume.restrict (Ioc 0 M)) := by
  have h : Antitone (fun t => rk (F.ge (√t - a))) :=
    fun _ _ ht => rk_mono (F.ge_antitone (by gcongr))
  exact (h.intervalIntegrable).1

variable {S : Type} (μ : FinLaw S) {f : S → Score L}

private lemma expected_layer (hf : ∀ s, (f s).InRange (-R) R)
    (ha : R ≤ a) (ha' : a ≤ R+1) :
    μ.expect (fun s => shifted a (f s)) =
      ∫ t in Ioc 0 ((2*R+1)^2), μ.expect (fun s => rk ((f s).ge (√t - a))) := by
  unfold FinLaw.expect
  rw [integral_finsetSum _ (fun _ _ => (int_layer ..).const_mul _)]
  exact Finset.sum_congr rfl fun s _ => by dsimp only; rw [shifted_layer (hf s) ha ha',integral_const_mul]

lemma expected_shifted_le (hf : ∀ s, (f s).InRange (-R) R)
    {ν : FinLaw S} {e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : ∀ t, μ.expect (fun s => rk ((f s).ge (t+d))) ≤
      ν.expect (fun s => rk ((f s).ge t)) + e) :
    μ.expect (fun s => shifted R (f s)) ≤
      ν.expect (fun s => shifted R (f s)) + d*(4*R+1)*rk (⊤ : L) + (2*R+1)^2*e := by
  apply le_trans (b := ν.expect (fun s => shifted (R+d) (f s)) + (2*R+1)^2*e)
  · rw [expected_layer μ hf le_rfl (by linarith),
        expected_layer ν hf (by linarith) (by linarith)]
    have i (p : FinLaw S) (a : ℝ) :
        Integrable (fun t => p.expect (fun s => rk ((f s).ge (√t - a))))
          (volume.restrict (Ioc 0 ((2*R+1)^2))) :=
      integrable_finsetSum _ (fun _ _ => (int_layer ..).const_mul _)
    have eq : (∫ _t in Ioc 0 ((2*R+1)^2), e) = (2*R+1)^2*e := by
      rw [setIntegral_const, smul_eq_mul]
      simp [measureReal_def, sq_nonneg]
    rw [← eq, ← integral_add (i ν _) (integrable_const _)]
    refine integral_mono (i μ _) ((i ν _).add (integrable_const _)) (fun t => ?_)
    simpa only [show √t - (R+d)+d = √t - R by ring] using h (√t - (R+d))
  · gcongr
    generalize hC : d*(4*R+1)*rk (⊤ : L) = C
    rw [← ν.expect_const C, ← ν.expect_add, ← hC]
    exact ν.expect_mono (fun s _ => shifted_bump (hf s) hd hd')

lemma expected_shifted_add {g : S → Score L}
    (hf : ∀ s, (f s).InRange (-R) R) (hg : ∀ s, (g s).InRange (-R) R) :
    μ.expect (fun s => shifted R (f s + g s)) =
      μ.expect (fun s => shifted R (f s)) + μ.expect (fun s => shifted R (g s)) +
      2*μ.expect (fun s => (f s).pair (g s)) - R^2*rk (⊤ : L) := by
  simp only [fun s => shifted_add (a := R) (hf s) (hg s), μ.expect_sub, μ.expect_add,
    μ.expect_const, μ.expect_const_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
