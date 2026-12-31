module

public import OAI.NumberTheory.Langlands.PNT.Sharp
public import OAI.NumberTheory.Langlands.PNT.Intervals
import OAI.NumberTheory.Langlands.PNT.Size.MassBound

/-! Explicit bounds for windows, with one endpoint controlling the error. -/

public section

namespace OAI.NumberTheory.Langlands.PNT.Sharp
open Real Set

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Size ι} {w : ι → E} {d : E} {C : ℝ}
  {a b : ℝ} {s : Set ℝ}

lemma theta_exp (h : Sharp S w d C) (t : ℝ) (ht : 0 ≤ t) :
    ‖S.theta w (exp t) - exp t • d‖ ≤ C * exp (t/2) * (1+t)^2 := by
  rw [← sqrt_sq (exp_pos (t/2)).le, sq, ← exp_add, add_halves]
  simpa only [log_exp] using h _ (one_le_exp ht)

lemma total (h : Sharp S w d C) (hs : Window a b s) (ha : 0 ≤ a) :
    ‖S.total w s - (exp b - exp a) • d‖ ≤ 2 * C * exp (b/2) * (1+b)^2 := by
  refine (S.norm_total_window (by fun_prop) h.theta_exp hs ha).trans ?_
  have := hs.le
  have := h.nonneg
  rw [two_mul, add_mul, add_mul]
  gcongr

lemma mass [CompleteSpace E] (h : Sharp S w d C) (hs : Window a b s) (ha : 0 ≤ a) :
    ‖S.mass w s - (b - a) • d‖ ≤ 158 * C * exp (-a/2) * (1+a)^2 := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      ‖S.theta w (exp t) - exp t • d‖ ≤ C * exp t * Rate.sharp.decay 1 t := by
    rw [Rate.decay_sharp, ← mul_assoc, mul_assoc C, ← exp_add,
      show t + -t/2 = t/2 by ring]
    exact h.theta_exp t ht
  refine (S.norm_mass_window w .sharp zero_lt_one h.nonneg he hs ha).trans (le_of_eq ?_)
  rw [Rate.decay_sharp]
  ring

end OAI.NumberTheory.Langlands.PNT.Sharp
