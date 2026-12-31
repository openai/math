module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod

/-! # Remainders for Pulse -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField ArithmeticIntersections

def modulus (p : Nat.Primes) (n : ℕ) : ℕ+ :=
  ⟨(p : ℕ)^n, pow_pos p.prop.pos n⟩

variable (K : GField) (p : Nat.Primes)

/-- `n` digits of `𝓞 K` at `p`. -/
abbrev Word (n : ℕ) := OKMod K (modulus p n)

abbrev red (n : ℕ) : 𝓞 K →+* Word K p n := OKMod.mk _ _

variable {K p} {n m : ℕ}

/-- Prefix ring homomorphism. -/
def shorten (h : m ≤ n) : Word K p n →+* Word K p m :=
  OKMod.lift K _ (red K p m) <| by
    rw [← map_natCast (red K p m), OKMod.mk_eq_zero]
    exact Nat.cast_dvd_cast (pow_dvd_pow (p : ℕ) h)

lemma shorten_red (h : m ≤ n) (x : 𝓞 K) :
    shorten h (red K p n x) = red K p m x :=
  OKMod.lift_mk ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
