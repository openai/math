module

public import OAI.NumberTheory.Langlands.PNT.Basic

/-! Rational prime theorem interface, with no number field dependencies. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT

/-- Rational primes indexed by themselves. -/
def primes : Size Nat.Primes where
  q := Subtype.val
  two_le p := p.2.two_le
  finite n := (Set.finite_Iic n).preimage Subtype.val_injective.injOn

@[simp] theorem primes_q (p : Nat.Primes) : primes.q p = p := rfl

@[simp] theorem primes_L (p : Nat.Primes) : primes.L p = Real.log (p : ℕ) := rfl

/-- Interface for users needing only rational primes (unconditional). -/
class PrimeTheorem : Prop where
  asymptotic : HasPNT primes (fun _ => 1) (1 : ℝ)

/-- Interface for users needing only rational primes (sharp, via RH). -/
class SharpPrimeTheorem : Prop where
  sharp : HasSharpPNT primes (fun _ => 1) (1 : ℝ)

end OAI.NumberTheory.Langlands.PNT
