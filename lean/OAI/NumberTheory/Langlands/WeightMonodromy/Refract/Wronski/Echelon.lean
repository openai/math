module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Echelon form for the Wronskian calculation (two:p:rank)

For a matrix P of full column rank we find combinations of the columns
having distinct last pivot rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

private theorem minor {K I J : Type} [CommRing K] [Fintype I] [Fintype J] [DecidableEq J]
    (P : Matrix I J K) (L : Matrix J I K) (h : (L * P).det ≠ 0) :
    ∃ e : J → I, (P.submatrix e id).det ≠ 0 := by
  let d := (detRowAlternating (n := J) (R := K)).toMultilinearMap
  by_contra! H
  apply h
  change d (fun j => (L * P) j) = 0
  have expand : (fun j => (L * P) j) = (fun j => ∑ i, L j i • P i) := by
    funext j k
    simp [mul_apply, Finset.sum_apply]
  rw [expand, d.map_sum (α := fun _ => I) (fun j i => L j i • P i)]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [d.map_smul_univ (fun j => L j (e j)) (fun j => P (e j))]
  have hz : d (fun j => P (e j)) = 0 := H e
  rw [hz, smul_zero]

variable {b r : ℕ}

/-- Normalize against a nonsingular minor maximizing the sum of row indices. -/
theorem echelon {K : Type} [Field K] (P : Matrix (Fin r) (Fin b) K)
    (L : Matrix (Fin b) (Fin r) K) (h : (L * P).det ≠ 0) :
    ∃ (H : Matrix (Fin b) (Fin b) K) (e : Fin b → Fin r),
      Function.Injective e ∧
      (∀ j, (P * H) (e j) j = 1) ∧
      (∀ j i, e j < i → (P * H) i j = 0) := by
  classical
  let s := Finset.univ.filter (fun e : Fin b → Fin r => (P.submatrix e id).det ≠ 0)
  have mem (e) : e ∈ s ↔ (P.submatrix e id).det ≠ 0 := by simp [s]
  have ne : s.Nonempty := by
    obtain ⟨e, he⟩ := minor P L h
    exact ⟨e, (mem e).mpr he⟩
  obtain ⟨e, he, max⟩ := s.exists_max_image (fun e => ∑ j, (e j).val) ne
  let A := P.submatrix e id
  have ha : A.det ≠ 0 := (mem e).mp he
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr ha
  refine ⟨A⁻¹, e, ?_, ?_, ?_⟩
  · intro j k eq
    by_contra ne
    exact ha (det_zero_of_row_eq ne (congrArg P eq))
  · intro j
    change (A * A⁻¹) j j = 1
    rw [mul_nonsing_inv A unit, one_apply_eq]
  · intro j i lt
    let f := Function.update e j i
    -- Substituting a higher row must yield singular minor.
    have zero : (P.submatrix f id).det = 0 := by
      by_contra nz
      apply (max f ((mem f).mpr nz)).not_gt
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases eq : k = j
        · subst k; simpa [f] using lt.le
        · simp [f, eq]
      · simpa [f] using lt
    have upd : A.updateRow j (P i) = P.submatrix f id := by
      ext k m
      by_cases eq : k = j
      · subst k; simp [f]
      · simp [A, f, eq]
    rw [← upd] at zero
    have eq := congrFun (det_smul_inv_vecMul_eq_cramer_transpose A (P i) unit) j
    rw [cramer_apply, updateCol_transpose, det_transpose, zero] at eq
    exact (mul_eq_zero.mp (show A.det * _ = 0 from eq)).resolve_left ha

/-- Upper bound for the sum of pivot indices. -/
theorem sum_bound (e : Fin b → Fin r) (he : Function.Injective e) :
    ∑ j, (e j).val ≤ (∑ j : Fin b, j.val) + b * (r - b) := by
  let f := e ∘ Tuple.sort e
  have hf : StrictMono f :=
    (Tuple.monotone_sort e).strictMono_of_injective (he.comp (Tuple.sort e).injective)
  calc
    _ = ∑ j, (f j).val := (Equiv.sum_comp (Tuple.sort e) (fun j => (e j).val)).symm
    _ ≤ ∑ j : Fin b, (j.val + (r - b)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have le : (Finset.Ioi j).card ≤ (Finset.Ioi (f j)).card :=
        Finset.card_le_card_of_injOn f
          (fun _ hk => Finset.mem_Ioi.mpr (hf (Finset.mem_Ioi.mp hk)))
          hf.injective.injOn
      rw [Fin.card_Ioi, Fin.card_Ioi] at le
      omega
    _ = _ := by simp [Finset.sum_add_distrib]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
