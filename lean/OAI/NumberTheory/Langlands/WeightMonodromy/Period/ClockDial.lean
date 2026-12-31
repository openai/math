module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Dial

/-!
# Dials used in a run
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-- The absolute ramification index, expressed from degree data. -/
def Spread.ram (P : Spread) : ℕ := max (absDegree P.L / P.f) 1

theorem Spread.ram_pos (P : Spread) : 0 < P.ram := zero_lt_one.trans_le (le_max_right _ _)

def Challenge.dial (c : Challenge) (t : ℕ) : Dial :=
  { t := t, Q := c.P.Q, e := c.P.ram, D := 1000, J := c.J t }

theorem Challenge.dial_positive (c : Challenge) {t : ℕ} (ht : 0 < t) :
    (c.dial t).Positive :=
  ⟨ht, zero_lt_one.trans (one_lt_resCard _), c.P.ram_pos⟩

namespace Run

variable (r : Run)

abbrev dial (i : ℕ) : Dial := r.c.dial (r.t i)

abbrev win (w : Window) (i : ℕ) : ℕ := (r.dial i).win w

abbrev energy (w : Window) (i : ℕ) : ℝ := (r.dial i).energy (r.win w i)

theorem dial_positive (i : ℕ) : (r.dial i).Positive := r.c.dial_positive (r.t_pos i)

theorem win_pos (w : Window) (i : ℕ) : 0 < r.win w i := (r.dial_positive i).win_pos

theorem energy_pos (w : Window) (i : ℕ) : 0 < r.energy w i :=
  (r.dial i).energy_pos (r.win_pos _ _)

end Run

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
