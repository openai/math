module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def Lights (F : Type*) [Field F] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ z : F, IsPrimitiveRoot z n

namespace Lights

variable {F : Type*} [Field F] (h : Lights F)
include h

theorem neg_one : IsSquare (-1 : F) := by
  obtain ⟨z,hz⟩ := h 4 (by decide)
  have hr : IsPrimitiveRoot (z ^ 2) 2 := hz.pow_of_dvd (by decide) (by decide)
  exact ⟨z, by rw [← sq, hr.eq_neg_one_of_two_right]⟩

theorem two : IsSquare (2 : F) := by
  obtain ⟨z,hz⟩ := h 8 (by decide)
  have hr : IsPrimitiveRoot (z ^ 4) 2 := hz.pow_of_dvd (by decide) (by decide)
  refine ⟨z - z ^ 3, ?_⟩
  linear_combination (2-z^2)*hr.eq_neg_one_of_two_right

variable [CharZero F]

theorem prime (p : ℕ) (hp : p.Prime) : IsSquare (p : F) := by
  by_cases hp2 : p = 2
  · rw [hp2, Nat.cast_ofNat]
    exact h.two
  obtain ⟨z,hz⟩ := h p hp.ne_zero
  let : Fact p.Prime := ⟨hp⟩
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F)
  have hn : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))
  have hg := gaussSum_sq hn ((quadraticChar_isQuadratic _).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root p hz)
  rw [ZMod.card] at hg
  have hs : IsSquare (χ (-1) * (p : F)) := ⟨_, hg.symm.trans (sq _)⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show χ (-1) ^ 2 = 1 ^ 2 from by rw [← map_pow, neg_one_sq, map_one, one_pow]) with e | e
  · rwa [e, one_mul] at hs
  · simpa [e] using h.neg_one.mul hs

theorem nat (n : ℕ) : IsSquare (n : F) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp => rw [Nat.cast_pow]; exact (h.prime p hp).pow n
  | coprime a b _ _ _ ha hb => rw [Nat.cast_mul]; exact ha.mul hb

theorem int (n : ℤ) : IsSquare (n : F) := by
  cases n with
  | ofNat n => simpa using h.nat n
  | negSucc n =>
    change IsSquare ((-(n.succ : ℤ) : ℤ) : F)
    simpa using h.neg_one.mul (h.nat n.succ)

theorem sqrt (d : ℚ) : ∃ x : F, x ^ 2 = d := by
  rw [Rat.cast_def]
  obtain ⟨x,hx⟩ := (h.int d.num).div (h.nat d.den)
  exact ⟨x, by rw [sq,hx]⟩

end Lights
