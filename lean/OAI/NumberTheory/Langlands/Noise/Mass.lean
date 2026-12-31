module

public import OAI.NumberTheory.Langlands.Noise.Setup
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.ArithmeticGeometry.Langlands.Word.More

/-! # Word entropy is positive linear -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open ArithmeticGeometry.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

def massUnit := mass K 1

lemma massUnit_pos : 0 < massUnit K := by
  unfold massUnit mass
  rw [Nat.card_eq_fintype_card]
  exact Real.log_pos (by exact_mod_cast Fintype.one_lt_card (α := Word K 1))

lemma mass_linear (k : ℕ) : mass K k = k * massUnit K := by
  simp only [massUnit, mass, Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, one_mul, mul_assoc]

end OAI.NumberTheory.Langlands.Noise
