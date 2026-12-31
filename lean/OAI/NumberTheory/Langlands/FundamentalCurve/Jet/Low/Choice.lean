module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Margin
import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Applying two-target margin on a grade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith}
variable (S : R.Bundle) (p q : S.Cut)

/-- All quotients on an interval have degree ≥ k·rank − c. -/
def LowStrike (k c : ℝ) : Prop :=
  ∀ V, p ≤ V → V ≤ q → S.Rational V → k * (rk q - rk V) - c ≤ S.rd q - S.rd V

variable {S p q}

theorem LowStrike.budget {k c} (hs : LowStrike S p q k c) (hp : S.Rational p) :
    Budget S p q (S.rd q - S.rd p + c - k * (rk q - rk p)) k := by
  intro V lo hi
  rw [← hp.coe_rd]
  by_cases hv : S.Rational V
  · rw [← hv.coe_rd, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith only [hs V lo hi hv]
  rw [Bundle.d_eq_bot.mpr hv, EReal.bot_sub]
  exact bot_le

variable {C : R.Bundle} {Y Z : C.Cut} {h g τ m n c : ℝ}

local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "T" => C.tensor S
local notation:max "cg" => cylGrade C S p q

private theorem cg_rank (le : p ≤ q) (U : C.Cut) :
    rk (cg U) - rk (D p) = rk U * (rk q - rk p) := by
  rw [cylGrade, rk_grCut_sub ((tLeft _).sub_mono le), Sb.rk_cyl_inf, Sb.rk_cyl_inf, mul_sub]

variable [Ambient R] [TiltAPI] {X : (C.tensor S).Cut}

theorem Margin.choice (M : Margin C Y Z h g τ m) (hm : 0 ≤ m) (cap : Cap C S p q X h)
    (rx : (T).Rational X)
    (choice : (rk X - rk (D p) = h * (rk q - rk p) ∧ c = 0) ∨ LowStrike S p q (τ-n) c) :
    (T).rd X - (T).rd (D p) ≤
      g * (rk q - rk p) + h * (S.rd q - S.rd p + c) +
      n * (h * (rk q - rk p) - (rk X - rk (D p))) +
      m * (gap (cg Y) X + gap X (cg Z)) := by
  have t := (TiltAPI.tiltLaws C S p q).bound cap (M.penalty C hm)
  rw [sum_identity, eq_add_of_sub_eq (cg_rank cap.le Y), eq_add_of_sub_eq (cg_rank cap.le Z)]
  rcases choice with ⟨r,rfl⟩|lo
  · have k := t.2 r
    rw [← rx.coe_rd, ← (cap.lo.left_cyl C).coe_rd, ← EReal.coe_sub, EReal.coe_le_coe_iff] at k
    unfold Bundle.rd at *
    rw [r] at *
    linarith only [k]
  · have k := t.1 (lo.budget cap.lo)
    rw [← rx.coe_rd, ← (cap.lo.left_cyl C).coe_rd, ← EReal.coe_sub, EReal.coe_le_coe_iff] at k
    linarith only [k]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
