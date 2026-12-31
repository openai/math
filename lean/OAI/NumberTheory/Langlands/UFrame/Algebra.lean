module

public import OAI.NumberTheory.Langlands.UFrame.OrderedRing
public import OAI.NumberTheory.Langlands.UFrame.Module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Algebra on germs

This file imports the algebra and order instances up through ordered fields and modules,
and gives rules for sums and products.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {X : I → Type*} {α : Type*} {ι : Type*}

@[ultra_rule]
lemma cls_prod [∀ i, CommMonoid (X i)] (s : Finset ι) (x : ι → ∀ i, X i) :
    ∏ j ∈ s, U.cls (x j) = U.cls fun i => ∏ j ∈ s, x j i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert j s h ih =>
    simp only [Finset.prod_insert h, ih]
    rfl

@[simp]
lemma std_prod [CommMonoid α] (s : Finset ι) (a : ι → α) :
    U.std (∏ j ∈ s, a j) = ∏ j ∈ s, U.std (a j) :=
  (U.cls_prod s (fun j _ => a j)).symm

@[ultra_rule]
lemma cls_sum [∀ i, AddCommMonoid (X i)] (s : Finset ι) (x : ι → ∀ i, X i) :
    ∑ j ∈ s, U.cls (x j) = U.cls fun i => ∑ j ∈ s, x j i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert j s h ih =>
    simp only [Finset.sum_insert h, ih]
    rfl

@[simp]
lemma std_sum [AddCommMonoid α] (s : Finset ι) (a : ι → α) :
    U.std (∑ j ∈ s, a j) = ∑ j ∈ s, U.std (a j) :=
  (U.cls_sum s (fun j _ => a j)).symm

end OAI.NumberTheory.Langlands.UFrame
