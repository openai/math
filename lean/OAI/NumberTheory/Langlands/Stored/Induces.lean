module

public import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Intertwining an active storage move

A convenient predicate on active arrows to express among other things the
innerness condition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Stored

open scoped Ac

variable {S : Store} {N C : Ac} [Tensor N] {F : AF N C} {A : Active F}
variable (D : Stored S A) {E : N}

/-- The arrow `s` intertwines all active arrows with their moves by `m`. -/
def Induces (m : S.Move) (s : Mor (F E) (F E)) : Prop :=
  ∀ ⦃X Y : N⦄ (f : Mor (F X) (F Y)),
    A.wr f E ≫ₐ A.wl Y s = A.wl X s ≫ₐ A.wr (D.move m f) E

theorem exists_induces {r : S.Region} {m : S.Move} (ht : S.Tiny r) (hm : S.Agree rᶜ m 1) :
    ∃ u : IsoA (F (tUnit N)) (F (tUnit N)), D.Supports r u.hom ∧ D.Induces m u.hom :=
  D.inner ht hm

end OAI.NumberTheory.Langlands.Stored
