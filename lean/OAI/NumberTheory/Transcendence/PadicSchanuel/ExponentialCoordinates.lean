module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc

/-!
# Coordinates for the p-adic exponential graph

A finite tuple `z` gives the paired coordinates `(exp z, 1 + z)` used in the
arithmetic approximation.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open NormedSpace

abbrev Coord (n : ℕ) := Fin n ⊕ Fin n

variable {p n : ℕ} [Fact p.Prime]

noncomputable def exponentialCoordinates (z : Fin n → ℂ_[p]) : Coord n → ℂ_[p] :=
  Sum.elim (exp ∘ z) (fun i => 1 + z i)

@[simp] theorem exponentialCoordinates_inl (z : Fin n → ℂ_[p]) (i : Fin n) :
    exponentialCoordinates z (.inl i) = exp (z i) := rfl

@[simp] theorem exponentialCoordinates_inr (z : Fin n → ℂ_[p]) (i : Fin n) :
    exponentialCoordinates z (.inr i) = 1 + z i := rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel
