module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
Macroscopic squares of products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts]

theorem Growth.LimitState.sq_packPi {ι : Type*} {B : ScaledFamily ι} {J : Type} [Fintype J]
    {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)] [∀ j i, Alphabet (X j i)]
    (x y : ∀ j, LimitState B (X j)) :
    sq (packPi x) (packPi y) = ∑ j, sq (x j) (y j) := by
  rw [← (packPi_represents x).sq_eq (packPi_represents y), StateFamily.sq_packPi]
  simp only [sq_rep]

namespace Register

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ}

theorem sq_conj {α : Type} [Finite α] (x y : Register B n α) :
    sq (conj x) (conj y) = sq x y :=
  sq_relabel (.addEquiv _) _ _

theorem sq_reindex {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
    (x y : Register B n α) :
    sq (reindex e x) (reindex e y) = sq x y := by
  unfold reindex
  rw [sq_relabel (.addEquiv _)]

theorem sq_pair {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
    (x₁ y₁ : Register B n α₁) (x₂ y₂ : Register B n α₂) :
    sq (pair x₁ x₂) (pair y₁ y₂) = sq x₁ y₁ + sq x₂ y₂ := by
  unfold pair
  rw [sq_relabel (.addEquiv _), sq_pack]

theorem sq_deck {J : Type} [Fintype J] {α : J → Type} [∀ j, Finite (α j)]
    (x y : ∀ j, Register B n (α j)) :
    sq (deck x) (deck y) = ∑ j, sq (x j) (y j) := by
  unfold deck
  rw [sq_relabel (.addEquiv _), sq_packPi]

theorem sq_lineup {J : Type} [Fintype J]
    (x y : J → Register B n Unit) :
    sq (lineup x) (lineup y) = ∑ j, sq (x j) (y j) := by
  unfold lineup
  rw [sq_relabel (.addEquiv _), sq_packPi]

end Register
end OAI.NumberTheory.Transcendence.Schanuel
