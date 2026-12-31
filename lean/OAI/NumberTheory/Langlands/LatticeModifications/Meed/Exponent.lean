module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-! # Common exponent -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed

/-- The number `E_n` for q = p^D. -/
def exponent (q n : ℕ) :=
  Nat.lcm (q^n-1) ((q-1)*(Finset.Ico 1 n).lcm (fun a => q^a - 1))

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
