module

public import OAI.Yamabe.TorusCap.Slope
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict growth of the filling degree
-/

public section

namespace OAI.Yamabe.TorusCap

private theorem factor_count (k : ℕ) :
    ((8 * k + 3) ^ 2 - 1) ^ 2 = 2 * ((2 * k + 1) * (4 * k + 1)) ^ 2 * 32 := by
  rw [show (8 * k + 3) ^ 2 = 8 * ((2 * k + 1) * (4 * k + 1)) + 1 by ring,
    Nat.add_sub_cancel]
  ring

theorem fillingDegreeFormula_eq (k : ℕ) :
    fillingDegreeFormula k = 2 * ((2 * k + 1) * (4 * k + 1)) ^ 2 := by
  unfold fillingDegreeFormula
  rw [factor_count, Nat.mul_div_cancel _ (by decide)]

theorem fillingDegreeFormula_mul (k : ℕ) :
    fillingDegreeFormula k * 32 = ((8 * k + 3) ^ 2 - 1) ^ 2 := by
  rw [fillingDegreeFormula_eq, factor_count]

theorem fillingDegreeFormula_zero : fillingDegreeFormula 0 = 2 := by decide

theorem fillingDegreeFormula_ne_zero (k : ℕ) : fillingDegreeFormula k ≠ 0 := by
  rw [fillingDegreeFormula_eq]
  positivity

theorem fillingDegreeFormula_strictMono : StrictMono fillingDegreeFormula := by
  intro a b h
  rw [fillingDegreeFormula_eq, fillingDegreeFormula_eq]
  gcongr

theorem fillingDegreeFormula_injective : Function.Injective fillingDegreeFormula :=
  fillingDegreeFormula_strictMono.injective

end OAI.Yamabe.TorusCap

end
