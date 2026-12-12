module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The bases (charts) on the vector space of sum-zero tuples are obtained
by omitting one entry. This file records:

* summation/product formulas bookkeeping an omitted coordinate;
* integral transition matrices giving the reference coordinates (all
  but last) from any such tuple;
* an alternating-map identity to compare wedges.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc

variable {n : ℕ}

/-- Indexing the subtuple with `k` omitted: the last entry is used to
fill the hole. -/
@[expose] def skip (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  Equiv.swap k (Fin.last n) i.castSucc

lemma skip_last : skip (Fin.last n) = Fin.castSucc := by
  funext
  simp [skip]

lemma skip_castSucc (k : Fin n) : skip k.castSucc k = Fin.last n :=
  Equiv.swap_apply_left _ _

lemma skip_castSucc_ne {i k : Fin n} (h : i ≠ k) : skip k.castSucc i = i.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (by simpa using h) i.castSucc_ne_last

@[to_additive]
lemma prod_skip {R : Type} [CommMonoid R] (a : Fin (n + 1) → R) (k : Fin (n + 1)) :
    (∏ i, a (skip k i)) * a k = ∏ i, a i := by
  have h := Equiv.prod_comp (Equiv.swap k (Fin.last n)) a
  rw [Fin.prod_univ_castSucc, Equiv.swap_apply_right] at h
  exact h

open Matrix

lemma transition (k : Fin (n + 1)) :
    ∃ M : (Matrix (Fin n) (Fin n) ℤ)ˣ,
      ∀ (R : Type) [CommRing R] (a : Fin (n + 1) → R),
        ∑ j, a j = 0 →
          M.val.map (Int.castRingHom R) *ᵥ (a ∘ skip k) = a ∘ Fin.castSucc := by
  induction k using Fin.lastCases with
  | last =>
      refine ⟨1, fun R _ a _ => ?_⟩
      simp [skip_last]
  | cast i =>
      let I : Matrix (Fin n) (Fin n) ℤ := 1
      let M := I.updateRow i (fun _ => -1)
      have hm : IsUnit M := by
        rw [isUnit_iff_isUnit_det]
        have row : (fun _ : Fin n => (-1 : ℤ)) = ∑ k, (-1 : ℤ) • I k := by
          funext j
          simp [I, Matrix.one_apply]
        dsimp only [M]
        rw [row, det_updateRow_sum I i (fun _ => -1)]
        simp [I]
      refine ⟨hm.unit, fun R _ a h => ?_⟩
      let J : Matrix (Fin n) (Fin n) R := 1
      have m : hm.unit.val.map (Int.castRingHom R) = J.updateRow i (fun _ => -1) := by
        ext r s
        rw [hm.unit_spec]
        simp only [M, I, J, Matrix.map_apply, updateRow_apply, one_apply]
        split_ifs <;> simp
      rw [m, updateRow_mulVec, show J = 1 from rfl, one_mulVec]
      funext j
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        simp only [dotProduct, Function.comp_apply, neg_mul, one_mul, Finset.sum_neg_distrib]
        exact neg_eq_of_add_eq_zero_right ((sum_skip a i.castSucc).trans h)
      · rw [Function.update_of_ne e]
        simp only [Function.comp_apply, skip_castSucc_ne e]

lemma alt_skip {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (A : M [⋀^Fin n]→ₗ[R] R) (v : Fin (n + 1) → M) (hsum : ∑ i, v i = 0)
    (k : Fin (n + 1)) :
    A (v ∘ skip k) =
      if k = Fin.last n then A (v ∘ Fin.castSucc) else -A (v ∘ Fin.castSucc) := by
  induction k using Fin.lastCases with
  | last => simp only [skip_last, ite_true]
  | cast i =>
      rw [ite_eq_right i.castSucc_ne_last]
      let b : Fin n → M := v ∘ Fin.castSucc
      have eq : v ∘ skip i.castSucc = Function.update b i (-(∑ j, b j)) := by
        funext j
        by_cases h : j = i
        · rw [h, Function.comp_apply, skip_castSucc, Function.update_self]
          rw [Fin.sum_univ_castSucc] at hsum
          exact (neg_eq_of_add_eq_zero_right hsum).symm
        · rw [Function.update_of_ne h, Function.comp_apply, skip_castSucc_ne h]
          rfl
      rw [eq, A.map_update_neg, A.map_update_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [Function.update_eq_self]
      · exact fun _ _ ne => A.map_update_self _ ne.symm

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
