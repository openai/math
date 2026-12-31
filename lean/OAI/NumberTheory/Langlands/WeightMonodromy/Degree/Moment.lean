module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Values
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counting distinct eigenvalues
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

/-- Matrix of power traces. -/
def moments (X : FRep k G) (n : ℕ) (g : G) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => X.char (g ^ (i.val+j.val))

variable [IsAlgClosed k] {g : G}

open Matrix

set_option backward.isDefEq.respectTransparency.types false in
private theorem factor [DecidableEq k] {m : ℕ} (e : Fin m ≃ values X g) (n : ℕ) :
    let v : Matrix (Fin m) (Fin n) k := Matrix.of fun i j => (e i).val ^ j.val
    moments X n g = v.transpose * diagonal (fun i => ((X.roots g).count (e i).val : k)) * v := by
  ext i j
  simp only [moments,of_apply]
  rw [mul_apply, ← sum_roots, roots_pow, Finset.sum_multiset_map_count]
  refine Finset.sum_bij (fun x hx => e.symm ⟨x, Multiset.mem_toFinset.mp hx⟩)
    (by simp) (by simp) ?_ ?_
  · intro i _
    exact ⟨(e i).val, Multiset.mem_toFinset.mpr (e i).property, e.symm_apply_apply _⟩
  · intro x hx
    simp [pow_add]
    ring

theorem moments_full [CharZero k] :
    (moments X (Nat.card (values X g)) g).det ≠ 0 := by
  classical
  let e := (Finite.equivFin (values X g)).symm
  rw [factor e, det_mul, det_mul, det_transpose, det_diagonal]
  have h := det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective)
  refine mul_ne_zero (mul_ne_zero h (Finset.prod_ne_zero_iff.mpr ?_)) h
  exact fun i _ => Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr (e i).property).ne'

theorem le_values_of_moments {n : ℕ} (h : (moments X n g).det ≠ 0) :
    n ≤ Nat.card (values X g) := by
  classical
  have r := rank_of_isUnit (moments X n g)
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  rw [Fintype.card_fin, factor (Finite.equivFin _).symm] at r
  exact (le_of_eq r.symm).trans ((rank_mul_le_right ..).trans
    ((rank_le_card_height _).trans_eq (Fintype.card_fin _)))
