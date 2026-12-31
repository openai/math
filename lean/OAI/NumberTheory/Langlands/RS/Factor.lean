module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Finset.Piecewise

/-!
# A factorization lemma on a restricted product

A function on a product whose one-variable restrictions are all
proportional decomposes multiplicatively on each restricted product.
Used for the Whittaker coefficient of a family of automorphic forms.
-/

public section

open Filter Function

namespace OAI.NumberTheory.Langlands.RS

theorem eq_mul_finprod {ι M : Type*} [DecidableEq ι] [CommMonoid M] {X : ι → Type*}
    {f : ((i : ι) → X i) → M} {L : (i : ι) → X i → M}
    {x y : (i : ι) → X i}
    (hf : ∀ z i t, f (update z i t) = f (update z i (y i)) * L i t)
    (hL : ∀ i, L i (y i) = 1) (h : ∀ᶠ i in cofinite, x i = y i) :
    f x = f y * ∏ᶠ i, L i (x i) := by
  have key (s : Finset ι) : f (s.piecewise x y) = f y * ∏ i ∈ s, L i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hh : update (s.piecewise x y) i (y i) = s.piecewise x y := by simp [hi]
      rw [Finset.piecewise_insert, hf, hh, ih, mul_assoc, Finset.prod_insert hi]
      rw [mul_comm (L i _)]
  let s := (show {i | x i ≠ y i}.Finite from h).toFinset
  have hxy (i) (hi : i ∉ s) : x i = y i := by simpa [s] using hi
  have hs : s.piecewise x y = x := by
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, hxy i hi]
  have hs' : mulSupport (fun i => L i (x i)) ⊆ ↑s := by
    intro i hi
    by_contra hc
    exact hi (by simpa [hxy i hc] using hL i)
  rw [finprod_eq_prod_of_mulSupport_subset _ hs', ← key s, hs]

end OAI.NumberTheory.Langlands.RS
