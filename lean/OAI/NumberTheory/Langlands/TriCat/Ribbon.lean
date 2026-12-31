module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Postnikov ribbons

A way to witness derived exactness of a complex by triangles, used with Koszul
complexes in P4 §91.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits

variable {C : TriCat} {X : ℕ → C}

/-- A chain decomposed into successive triangles. -/
structure Ribbon (d : ∀ i, X i ⟶ X (i + 1)) where
  Z : ℕ → C
  f (i : ℕ) : Z i ⟶ X i
  g (i : ℕ) : X i ⟶ Z (i + 1)
  tri (i : ℕ) : C.tri (f i) (g i)
  comp (i : ℕ) : g i ≫ f (i + 1) = d i
  zero : IsZero (Z 0)

/-- There is a ribbon with right boundary after the term `X n`. -/
def Resolved (d : ∀ i, X i ⟶ X (i + 1)) (n : ℕ) : Prop :=
  ∃ R : Ribbon d, ∀ i > n, IsZero (R.Z i)

end OAI.NumberTheory.Langlands.TriCat
