module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Stability of a morphism

Predicate-arrow test using shear, akin to linear equations on scalar windows
of P1 realization Q.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) {A B : Row C}

/-- Stability: informally f takes x into y; formally, the elementary
shear with entry f stabilizes x ⊕ y. -/
def Stable (h : A.Same B) (x : S A) (f : Mor A.obj B.obj) (y : S B) : Prop :=
  S.act (.shear h f) (S.sum h x y) = S.sum h x y

end OAI.NumberTheory.Langlands.LMS
