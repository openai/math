module

public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Quotient exactness modulo negligible subobjects

Using an abstract length (possibly nonstandard). Compare `ExactMod`. Applications:
P4 §91.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Length

variable {C : Ac} [Abel C] {G : Type*} [AddCommMonoid G] [PartialOrder G]
variable (ℓ : Length C G)

/-- Subobjects agree modulo negligible length (in an ordered group). -/
def SameSb {X : C} (U V : Sb X) : Prop :=
  ℓ.sb (U ⊔ V) = ℓ.sb (U ⊓ V)

/-- The arrows `d` induce an exact chain on the quotients by `U`, modulo negligible length. -/
structure NExactMod {X : ℕ → C} (d : ∀ i, Mor (X i) (X (i + 1))) (U : ∀ i, Sb (X i)) :
    Prop where
  zero : ℓ.SameSb ((d 0).pull (U 1)) (U 0)
  succ (i : ℕ) : ℓ.SameSb ((d (i + 1)).pull (U (i + 2))) ((d i).range ⊔ U (i + 1))

end OAI.NumberTheory.Langlands.Length
