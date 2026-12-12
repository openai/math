module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearSyntax
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
open Matrix

variable {ι : Type} {I : ι → Type}
  [d : DecidableEq ι] [∀ i, Fintype (I i)]

def integralShear (hot rev : Bool) (M : Blocks I ℤ) : Matrix (AllReal I) (AllReal I) ℤ :=
  blockDiagonal fun _ : Bool => -(barb hot (blockDiagonal' (stop rev M)))

section

variable [Fintype ι] [∀ i, DecidableEq (I i)]

-- Modified from PadicLogarithms/Gross/X/Product.det_blockDiagonal'
private lemma det_blks (M : Blocks I ℤ) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let : DecidableEq ι := d
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype (β := I) i).symm]
  congr 1
  ext j k
  exact blockDiagonal'_apply_eq ..

lemma det_integralShear (hot rev : Bool) (M : Blocks I ℤ) :
    (integralShear hot rev M).det = (∏ i, (M i).det) ^ 2 := by
  have h (A : Matrix (Sigma I) (Sigma I) ℤ) :
      (-(barb hot A)).det ^ 2 = A.det ^ 2 := by
    have : (barb hot A).det = A.det := by cases hot <;> simp
    rw [det_neg, mul_pow, pow_right_comm (-1), this]
    simp
  rw [integralShear, det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_bool, h, det_blks, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases rev
  · rfl
  · change (-M i).det ^ 2 = _
    rw [det_neg, mul_pow, pow_right_comm (-1)]
    simp

lemma det_integralShear_pos (hot rev : Bool) {M : Blocks I ℤ} (h : ∀ i, (M i).det ≠ 0) :
    0 < (integralShear hot rev M).det := by
  rw [det_integralShear]
  exact sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h i)

variable (I) in
def bassBound (D : ℕ) : ℕ :=
  (∏ i, (Fintype.card (I i)).factorial * D ^ Fintype.card (I i)) ^ 2

lemma det_integralShear_le (hot rev : Bool) {M : Blocks I ℤ} {D : ℕ}
    (h : ∀ i j k, (M i j k).natAbs ≤ D) :
    (integralShear hot rev M).det.natAbs ≤ bassBound I D := by
  rw [← Int.ofNat_le, Int.natCast_natAbs, det_integralShear, bassBound, abs_pow,
    Finset.abs_prod]
  push_cast
  refine pow_le_pow_left₀ (by positivity) (Finset.prod_le_prod₀ (by intros; positivity)
    fun i _ => ?_) _
  rw [← nsmul_eq_mul]
  exact Matrix.det_le (abv := AbsoluteValue.abs) fun j k =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.mpr (h i j k))

end

section
variable [Digit] {K : Region} {X Y C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  (e : Rack I K X Y C)

omit d in
lemma soloist_inv (σ : Equiv.Perm X) (hot : Bool) (M : Blocks I ℤ) :
    e.soloist σ hot true M = (e.soloist σ hot false M)⁻¹ := by
  simp only [soloist, stop, Bool.false_eq_true, ↓reduceIte, sweep_neg]
  rfl

variable [Fintype ι]

lemma integralShear_mv (hot rev : Bool) (M : Blocks I ℤ) (x : AllReal I → Word K) :
    mv (integralShear hot rev M) x = -tip hot (blockDiagonal' (stop rev M)) x := by
  funext ⟨a,b⟩
  change mv _ _ _ = -mv _ (fun i => x (i,b)) a
  -- Modified from One/F/Protocol.mv_blockDiagonal
  simp [integralShear, mv_apply, Fintype.sum_prod_type, blockDiagonal_apply, ite_smul]

theorem soloist_false (σ : Equiv.Perm X) (rev : Bool) (M : Blocks I ℤ) (x : X) (y : Y) :
    e.soloist σ false rev M (x,y) =
      (x, e.flat.symm (e.flat y + mv (integralShear false rev M) (e.tabulate σ x).1)) := by
  simp [soloist, sweep_false, integralShear_mv, tabulate, sub_eq_add_neg]

theorem soloist_true (σ : Equiv.Perm X) (rev : Bool) (M : Blocks I ℤ) (x : X) (y : Y) :
    e.soloist σ true rev M (x,y) =
      ((e.tabulate σ).symm ((e.tabulate σ x).1 + mv (integralShear true rev M) (e.flat y),
        (e.tabulate σ x).2), y) := by
  simp [soloist, sweep_true, integralShear_mv, tabulate]
  apply e.mainFlat.injective
  simp [Prod.ext_iff, sub_eq_add_neg]

end
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
