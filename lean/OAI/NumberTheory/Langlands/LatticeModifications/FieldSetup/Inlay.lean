module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol

/-!
# Integral splitter charts

At a scope, the square used in placing a chart into the local
frame ring.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable (S : FieldSetup F) {A : Type} [CommRing A]

def Velvet {p : Nat.Primes} (l : S.Scope p) (e : A →+* S.E) : Prop :=
  ∀ x, l.v.val.toPlace.abv (e x) ≤ 1

variable {p : Nat.Primes}

/-- Integral upstairs; cast in agreement with the scope. -/
structure Inlay (l : S.Scope p) (e : A →+* S.E) (f : A →+* AinfC p) : Prop where
  velvet : S.Velvet l e
  square : ∃ g, l.Compatible g ∧ ∀ x,
    algebraMap (AinfC p) (FrameC p) (f x) = Viol.coeffMap g (e x)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
