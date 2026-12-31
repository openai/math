module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Tests
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock

/-!
# Calibration games

`RankWager`, `PowerWager`: the two cases of the calibration argument.
`Run.Success` is the target after amplification has been fixed and
ticks chosen: neither Wager is possible. To be proved via the
single-scale calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open Filter NumberField

namespace Challenge

variable (c : Challenge)

/-- Energy budget. -/
def budget : ℝ := Fintype.card c.C.Ax * c.hidden

/-- Leakage tolerable per block extraction. -/
def leak : ℝ := c.hidden / 8

theorem hidden_pos : 0 < c.hidden := by
  unfold hidden ε
  cases c.rank
  · exact one_div_pos.mpr (Nat.cast_pos.mpr c.N_pos)
  · exact zero_lt_one

theorem leak_pos : 0 < c.leak := div_pos c.hidden_pos (by norm_num)

/-- We have enough mask copies. -/
structure Loud : Prop where
  pos : 0 < c.amp
  big : Fintype.card c.C.Ax * c.budget ≤ c.amp * c.leak ^ 2

theorem exists_loud : ∃ N, ({ c with amp := N } : Challenge).Loud := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (Fintype.card c.C.Ax * c.budget / c.leak ^ 2))
  exact ⟨N, Nat.cast_pos.mp ((le_max_left ..).trans_lt hN),
    (div_le_iff₀ (pow_pos c.leak_pos 2)).mp ((le_max_right ..).trans hN.le)⟩

end Challenge

/-- Defying an image or coker rank bound. The chosen pair of sides
(first image, then coker) always consists of opposite sides. -/
structure RankWager (r : Run) where
  rank : r.c.rank = true
  c : r.C.Tags → 𝓞 r.P.E
  I : Bool → Finset (Fin r.C.d)
  sub (b) : I b ⊆ (r.P.sheet b).co
  fills (b) : (r.P.sheet b).Fills ((r.P.sheet b).combine c) (I b)
  b : Bool
  gap : r.P.first.co.card <
    (I b).card + ((r.P.sheet (!b)).co \ I (!b)).card

/-- Digit injectivity in a distinguished coefficient of the powers
recurrence. -/
structure PowerWager (r : Run) where
  rank : r.c.rank = false
  c : ℕ → Fin r.C.m → r.P.first.O
  relation (i) :
    r.P.first.power (r.c.late (r.t i)) = ∑ k, c i k • r.P.first.power k.val
  a : Fin r.C.m
  row : r.C.Ax → r.P.first.O
  dual_a : row ⬝ᵥ (r.P.first.power a.val).vec ≠ 0
  dual (k : Fin r.C.m) (hk : k ≠ a) :
    row ⬝ᵥ (r.P.first.power k.val).vec = 0 ∨ ∀ i, c i k = 0
  inject (i) :
    Function.Injective fun x : Word r.P.first.K (r.b i) =>
      r.P.first.codec.high (r.c.B_le (r.t i))
        (Word.mk (r.n i) (c i a) * r.P.first.codec.shift (r.n i) x)

structure Run.Success (r : Run) : Prop where
  rank : RankWager r → False
  power : PowerWager r → False

/-- Goal given some hypotheses `ready` on the Spread. -/
def SuccessAPI (ready : Spread → Prop) : Prop :=
  ∀ (c : Challenge), ready c.P → c.Loud →
    ∃ t₀ : ℕ, ∀ s : Clock, (∀ i, t₀ ≤ s.t i) → (Run.mk s c).Success

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
