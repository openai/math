module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- A product of unit pencils. -/
inductive Bundle : System k R → Prop
 | one : Bundle 1
 | unit (u : Rˣ) : Bundle (pencil k (u : R))
 | mul {X Y} : Bundle X → Bundle Y → Bundle (X * Y)

namespace Bundle

variable {X : System k R}

lemma one_le (h : X.Bundle) : 1 ≤ X := by
  induction h with
  | one => exact le_rfl
  | unit u => rw [pencil_unit]; exact le_sup_left
  | mul _ _ ih jh => exact one_le_mul ih jh

lemma one_mem (h : X.Bundle) : (1 : R) ∈ X.sub := X.one_le.mp h.one_le

lemma pow (h : X.Bundle) (n : ℕ) : (X ^ n).Bundle := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Bundle
end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System
