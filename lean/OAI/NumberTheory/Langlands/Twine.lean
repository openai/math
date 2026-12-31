module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Products on separate carriers

A syntax of composites in a Book; each letter contributes independently.
Products are bracketed; equality only literal. Used to make entire rails
out of movements minted locally on individual letters (and their payloads).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications
open scoped Ac

variable {N : Ac.{0}} [Tensor N]

/-- Pair of multipliers on independent carriers. -/
def Spigot.twine {X Y Z : N} (f : Mor (X ⊗ₒ Y) Z)
    (x : Spigot X) (y : Spigot Y) : Spigot Z where
  carrier := x.carrier ⊗ₒ y.carrier
  val := x.val ⊗ₐ y.val ≫ₐ Palet.swim f _ _

namespace LatticeModifications.Book

variable {α : Type} [DecidableEq α]
variable (b : Book N α)

abbrev Authorization := ∀ A, Spigot (b.v A) → Prop

/-- Product of n multipliers, each authorized. -/
inductive Twisted (p : b.Authorization) : ℕ → ∀ A, Spigot (b.v A) → Prop
  | atom {A x} : p A x → Twisted p 1 A x
  | pair {A B C} {m n x y} :
    CatWords A B C → Twisted p m A x → Twisted p n B y →
    Twisted p (m+n) C (Spigot.twine (b.mul A B C) x y)

namespace Twisted

variable {b} {p q : b.Authorization} {A n x}

theorem pos (h : b.Twisted p n A x) : 0 < n := by
  induction h <;> omega

theorem mono_on (h : b.Twisted p n A x)
    (hall : ∀ B ⊆ A, ∀ y, p B y → q B y) : b.Twisted q n A x := by
  induction h with
  | atom hx => exact .atom (hall _ (fun _ h => h) _ hx)
  | pair e _ _ u v =>
    cases e.eq
    exact .pair e (u fun _ l => hall _ fun _ h => Finset.mem_union_left _ (l h))
      (v fun _ l => hall _ fun _ h => Finset.mem_union_right _ (l h))

theorem mono (h : b.Twisted p n A x) (hall : ∀ B y, p B y → q B y) : b.Twisted q n A x :=
  h.mono_on fun B _ => hall B

theorem flatten {m : ℕ} (h : b.Twisted (b.Twisted p m) n A x) : b.Twisted p (m*n) A x := by
  induction h with
  | atom hx => rwa [Nat.mul_one]
  | pair e _ _ u v =>
    rw [Nat.mul_add]
    exact .pair e u v

end Twisted
end LatticeModifications.Book
end OAI.NumberTheory.Langlands
