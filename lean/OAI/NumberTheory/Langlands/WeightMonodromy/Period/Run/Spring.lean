module

public import OAI.NumberTheory.Langlands.Well
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.Stripe
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.LabClock

/-!
# The calibration well
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

open EN

variable (r : Run) (W : ℕ → PosReal)

/-- Baseline energy, depths per unit temperature. -/
def base (i : ℕ) : PosReal :=
  ⟨r.fuel W 1 i, r.fuel_pos W 1 i⟩

theorem fuel_eq (u : ℕ → PosReal) (i : ℕ) :
    r.fuel W u i = r.base W i * (u i : ℝ) := by
  change _ / _ = (1 : ℝ) / _ * _
  rw [one_div, ← div_eq_inv_mul]

abbrev Spring [Env] := Well r.scale r.P.p (r.base W)

instance [Env] {r : Run} {W u : ℕ → PosReal} {w : r.Spring W} (t : w.Tank u) :
    t.patchbay.Mail :=
  t.mail r.scale_top

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run
