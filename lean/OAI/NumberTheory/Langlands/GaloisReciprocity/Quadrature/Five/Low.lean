module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Five.Stamp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sharp quadrature: Laurent minors

For a matrix of powers with exponents a_i b_j, one determinant
term has uniquely lowest exponent, by strict rearrangement.
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


namespace Five
open Equiv

variable {J : Type} [Fintype J] {a b : J → ℤ}

private def weight (a b : J → ℤ) (σ : Perm J) :=
  ∑ j, a (σ j) * b j

private theorem reverse {σ : Perm J} (ha : Injective a)
    (h : ∀ τ, weight a b σ ≤ weight a b τ)
    {i j} (lt : b i < b j) :
    a (σ j) < a (σ i) := by
  classical
  have ne : i ≠ j := fun e => lt.ne (congrArg _ e)
  have cost := sub_nonneg.mpr (h (σ * Equiv.swap i j))
  let d := a (σ i) - a (σ j)
  have step (k) :
      a ((σ * Equiv.swap i j) k) * b k - a (σ k) * b k =
        (if k = j then d * b j else 0) - (if k = i then d * b i else 0) := by
    by_cases ki : k = i
    · subst k; simp [d,ne]; ring
    by_cases kj : k = j
    · subst k; simp [d,Ne.symm ne]; ring
    simp [ki,kj,swap_apply_of_ne_of_ne ki kj]
  unfold weight at cost
  rw [← Finset.sum_sub_distrib] at cost
  simp only [step, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← mul_sub] at cost
  have le : 0 ≤ d := nonneg_of_mul_nonneg_left cost (sub_pos.mpr lt)
  exact (sub_nonneg.mp le).lt_of_ne fun e => ne (σ.injective (ha e.symm))

private theorem lowest [DecidableEq J] (ha : Injective a) (hb : Injective b) :
    ∃ σ, ∀ τ : Perm J, τ ≠ σ → weight a b σ < weight a b τ := by
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ (weight a b) Finset.univ_nonempty
  refine ⟨σ,fun τ ne => ?_⟩
  have lo π := hs π (Finset.mem_univ _)
  by_contra! bad
  have low π := bad.trans (lo π)
  have hne : ∃ j, σ j ≠ τ j := by
    by_contra! eq
    exact ne (Equiv.ext eq).symm
  have nonempty : ({j | σ j ≠ τ j} : Finset J).Nonempty := by
    obtain ⟨j,hj⟩ := hne
    exact ⟨j,by simpa⟩
  obtain ⟨j,hj,min⟩ := Finset.exists_min_image _ b nonempty
  simp at hj min
  obtain ⟨k,hk⟩ := σ.surjective (τ j)
  obtain ⟨l,hl⟩ := τ.surjective (σ j)
  have jk : j ≠ k := by rintro rfl; contradiction
  have jl : j ≠ l := by rintro rfl; exact hj hl.symm
  have above := reverse ha low ((min l (hl ▸ fun e => jl (σ.injective e.symm))).lt_of_ne
    (fun e => jl (hb e)))
  have below := reverse ha lo ((min k (hk ▸ fun e => jk (τ.injective e))).lt_of_ne
    (fun e => jk (hb e)))
  rw [hl] at above
  rw [hk] at below
  exact above.not_gt below

def table (a b : J → ℤ) : Matrix J J ℂ :=
  Matrix.of fun i j => (u:ℂ) ^ (a i * b j)

private theorem det_term (σ : Perm J) :
    ∏ j, table a b (σ j) j = (u:ℂ) ^ weight a b σ := by
  unfold weight
  generalize (Finset.univ : Finset J) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add₀ u.coe_ne_zero]
    rfl

theorem minor [DecidableEq J] (ha : Injective a) (hb : Injective b) :
    (table a b).det ≠ 0 := by
  obtain ⟨σ,h⟩ := lowest ha hb
  simp only [Matrix.det_apply',det_term]
  exact unique_low _ (fun τ => τ.sign) σ h (by
    rcases Int.units_eq_one_or (σ.sign) with e|e <;> simp [e])

end Five

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
