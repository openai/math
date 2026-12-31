module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Tick

/-!
# Budgets for one-scale arcs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]
    (S : FieldSetup F) (p : Nat.Primes)

/-- Exterior comparison length per unit scale. -/
def wind : ℝ := 1024 * S.swing^2

/-- Arc budget per scale. -/
def octaveWind : ℝ := 32 * (p.val : ℝ)^(Nat.card S.Emb) * S.wind

/-- Price allowance per round per scale. -/
def coin (C : ℝ) : ℝ := 64 * (C * S.octaveWind p + 1)

def fund (C : ℝ) : ℝ := S.swing * S.coin p C

lemma swing_one : 1 ≤ S.swing := le_trans (by norm_num) S.swing_ge
lemma rounds_swing : 8 * S.rounds ≤ S.swing := by
  unfold swing; gcongr; norm_num

lemma wind_ge : S.swing ≤ S.wind := by
  rw [wind, sq, ← mul_assoc]
  exact le_mul_of_one_le_left S.swing_pos.le (one_le_mul_of_one_le_of_one_le (by norm_num)
    S.swing_one)

lemma wind_pos : 0 < S.wind := S.swing_pos.trans_le S.wind_ge

lemma octaveWind_ge : S.swing ≤ S.octaveWind p := by
  refine S.wind_ge.trans (le_mul_of_one_le_left S.wind_pos.le ?_)
  have : (1:ℝ) ≤ p.val := by exact_mod_cast p.prop.pos
  linarith [one_le_pow₀ this (n := Nat.card S.Emb)]

lemma octaveWind_pos : 0 < S.octaveWind p := S.swing_pos.trans_le (S.octaveWind_ge p)

variable {C : ℝ}

lemma coin_pos (hC : 0 ≤ C) : 0 < S.coin p C := by
  have := S.octaveWind_pos p
  unfold coin; positivity

lemma coin_le (hC : 0 ≤ C) : S.coin p C ≤ S.fund p C :=
  le_mul_of_one_le_left (S.coin_pos p hC).le S.swing_one

lemma fund_pos (hC : 0 ≤ C) : 0 < S.fund p C :=
  (S.coin_pos p hC).trans_le (S.coin_le p hC)

lemma octaveWind_coin : 64 * (C * S.octaveWind p) ≤ S.coin p C := by
  unfold coin; gcongr; linarith

namespace Scope

variable {S p} {l : S.Scope p} (P : l.Pass)

namespace Pass

def purse (C : ℝ) (n : ℕ) :=
  S.fund p C * (P.h + P.μ) + n * (S.coin p C * P.μ)

lemma purse_add (n) :
    P.purse C (n+1) = P.purse C n + S.coin p C * P.μ := by
  unfold purse
  push_cast
  ring

lemma purse_zero : P.purse C 0 = S.fund p C * (P.h + P.μ) := by simp [purse]

lemma purse_le (hC : 0 ≤ C) {n : ℕ} (hn : n ≤ S.rounds) :
    P.purse C n ≤ S.fund p C * (P.h + 2*P.μ) := by
  have hr : (n:ℝ) ≤ S.swing := le_trans
    (by exact_mod_cast hn : (n:ℝ) ≤ S.rounds) (by linarith [S.rounds_swing])
  rw [purse, fund]
  linarith [mul_le_mul_of_nonneg_right hr (mul_pos (S.coin_pos p hC) P.μpos).le]

def yardage := S.wind * P.μ

def toll := S.octaveWind p * P.μ

lemma yardage_pos : 0 < P.yardage := mul_pos S.wind_pos P.μpos

lemma toll_le : P.toll ≤ S.octaveWind p * P.h :=
  mul_le_mul_of_nonneg_left P.μle (S.octaveWind_pos p).le

lemma budget (k : l.Tack) :
    8 * (k.fieldSize * (2*P.yardage)) ≤ P.toll := by
  have h : (k.fieldSize : ℝ) ≤ (p.val : ℝ) ^ Nat.card S.Emb := by
    unfold Tack.fieldSize
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast p.prop.pos) (l.lap_le _)
  rw [toll, octaveWind, mul_assoc (_ * _) S.wind, ← yardage]
  linarith [mul_le_mul_of_nonneg_right h P.yardage_pos.le,
    mul_pos k.size_pos P.yardage_pos]

lemma clear_goal : S.swing * P.d ≤ S.octaveWind p * P.h :=
  mul_le_mul (S.octaveWind_ge p) P.dle P.dpos.le (S.octaveWind_pos p).le

lemma clear_arc (k : l.Tack) :
    P.slip + 4*(k.fieldSize * (2*P.yardage)) ≤ S.octaveWind p * P.h := by
  rw [slip]
  have := (le_mul_of_one_le_left P.dpos.le S.swing_one).trans P.clear_goal
  linarith [(P.budget k).trans P.toll_le]

end Pass

namespace Turn

variable (b : l.Turn)

lemma reach_curve : b.reach * b.h ≤ S.swing * b.μ^2 := by
  rw [← b.curve, ←mul_assoc]
  exact mul_le_mul_of_nonneg_right b.reach_le b.hpos.le

lemma ratio {c : ℝ} (hc : 1 ≤ c) :
    b.reach / (c * (S.wind * b.μ)) * (1024 * S.swing * b.h) ≤ b.μ := by
  have y : 0 < S.wind * b.μ := b.yardage_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (zero_lt_one.trans_le hc) y)]
  calc
    _ = 1024 * S.swing * (b.reach*b.h) := by ring
    _ ≤ 1024 * S.swing * (S.swing*b.μ^2) :=
      mul_le_mul_of_nonneg_left b.reach_curve (mul_nonneg (by norm_num) S.swing_pos.le)
    _ = b.μ * (S.wind * b.μ) := by unfold wind; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left b.yardage_pos.le hc) b.μpos.le

lemma burn {c x : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C)
    (hx : x ≤ 4 * (S.fund p C * b.h)) :
    (1 + b.reach / (c * (S.wind * b.μ))) * (x + 2 * (C * (S.octaveWind p * b.μ))) +
        (S.coin p C * b.μ / 2)
      ≤ x + S.coin p C * b.μ := by
  have r := b.ratio hc
  have pos : 0 < b.reach / (c * (S.wind * b.μ)) :=
    div_pos b.reach_pos (mul_pos (zero_lt_one.trans_le hc) b.yardage_pos)
  generalize b.reach / (c * (S.wind * b.μ)) = t at *
  have le : t ≤ 1 := by
    have big : 1 ≤ 1024 * S.swing :=
      one_le_mul_of_one_le_of_one_le (by norm_num) S.swing_one
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left b.hpos.le big) pos.le).trans (r.trans ?_)) b.hpos
    rw [one_mul]; exact b.μle
  unfold fund at hx
  linarith only [mul_le_mul_of_nonneg_left hx pos.le,
    mul_le_mul_of_nonneg_left r (S.coin_pos p hC).le,
    mul_le_mul_of_nonneg_right le (mul_nonneg (mul_nonneg hC (S.octaveWind_pos p).le) b.μpos.le),
    mul_le_mul_of_nonneg_right (S.octaveWind_coin p (C := C)) b.μpos.le,
    mul_pos (S.coin_pos p hC) b.μpos]

lemma burn_tick {c x : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C)
    {n} (hn : n ≤ S.rounds) (hx : x ≤ b.purse C n) :
    (1 + b.reach / (c * b.yardage)) * (x + 2*(C*b.toll)) + S.coin p C * b.μ / 2
      ≤ b.purse C (n+1) := by
  have f := S.fund_pos p hC
  rw [b.purse_add]
  exact le_trans (b.burn hc hC ((hx.trans (b.purse_le hC hn)).trans
    (by linarith [mul_le_mul_of_nonneg_left b.μle f.le, mul_pos f b.hpos])))
    (add_le_add_left hx _)

end Turn
end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
