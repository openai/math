module

public import OAI.NumberTheory.Langlands.GaussianDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Chernoff bounds on cuts of Gaussian scores
-/

public section

namespace OAI.NumberTheory.Langlands.GaussianPair

open _root_.MeasureTheory Real Set

variable {v w c a b : ℝ}

theorem chernoff {μ : Measure (ℝ × ℝ)} (h : GaussianPair μ v w c)
    (s t : ℝ) {S : Set (ℝ × ℝ)} (hs : ∀ x ∈ S, a*s + b*t ≤ a*x.1 + b*x.2) :
    μ.real S ≤ exp ((a^2*v + b^2*w + 2*a*b*c)/2 - (a*s + b*t)) := by
  have := h.prob
  rw [exp_sub, le_div_iff₀' (exp_pos _), ← h.mgf]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le) (h.integrable_exp a b) (exp (a*s + b*t)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => exp_le_exp.mpr (hs x hx)))
    (exp_pos _).le

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G : Score L}

theorem chernoff_inf (h : GaussianPair (F.pairLaw G) v w c)
    (s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rk (F.ge s ⊓ G.ge t) ≤ exp ((a^2*v + b^2*w + 2*a*b*c)/2 - (a*s + b*t)) := by
  rw [← F.pairLaw_real_Ici_prod_Ici]
  exact h.chernoff s t fun _ hx => add_le_add
    (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hx.2 hb)

theorem chernoff_gap (h : GaussianPair (F.pairLaw G) v w c)
    (s t : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) :
    gap (F.ge s) (G.ge t) ≤ exp ((a^2*v + b^2*w + 2*a*b*c)/2 - (a*s + b*t)) := by
  rw [← (F.realizes_fst G).cut_ge, ← (F.realizes_snd G).cut_ge, Grid.gap_cut, F.law_pairGrid]
  · exact h.chernoff s t fun _ hx => add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
      (mul_le_mul_of_nonpos_left (le_of_not_ge hx.2) hb)
  · exact (UpperEvent.Ici s).fst
  · exact (UpperEvent.Ici t).snd

end OAI.NumberTheory.Langlands.GaussianPair
