module

public import OAI.Analysis.TensorNorm
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectCore
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.CompositeRecipe


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

open Equiv CompositeHeights
open Matrix hiding mul_inv_rev
open scoped Kronecker

variable {M E S : Type}

lemma translate_mul (g g' : Perm M) :
    (translate (g * g') : Perm (Page M E S)) = translate g * translate g' :=
  rfl

lemma translate_pre (g : Perm M) (side : Bool) :
    Commute (translate g : Perm (Page M E S)) (pre side) := by
  cases side <;> rfl

lemma translate_post {d g g' : Perm M} (h : d * g = g' * d) (side : Bool) :
    (translate d : Perm (Page M E S)) * post g side = post g' side * translate d := by
  cases side with
  | false => rfl
  | true =>
    change (translate (d * g) : Perm (Page M E S)) * swap = _
    rw [h]
    rfl

variable [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]

section Algebra
variable {R : Type*} [CommRing R]

lemma pm_translate (d : Perm M) :
    pm R (translate d : Perm (Page M E S)) = Groups.glTens (pm R (turn d), 1) := by
  apply Units.ext
  simp [translate, pm_val, pmat_prodCongr]

lemma op_change {u v : GL (Ax M E S) R} {d g g' : Perm M}
    (hg : d * g = g' * d) (hu : pm R (turn d) * u = v * pm R (turn d))
    (side : Bool) :
    pm R (translate d) * op u g side = op v g' side * pm R (translate d) := by
  simp only [op, ← mul_assoc]
  rw [← map_mul, translate_post hg, map_mul]
  have h : pm R (translate d : Perm (Page M E S)) * Groups.glTens (u, 1) =
      Groups.glTens (v, 1) * pm R (translate d) := by
    rw [pm_translate, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext hu rfl)
  rw [mul_assoc _ (pm R (translate d)) _, h, ← mul_assoc _ _ (pm R (translate d)),
    mul_assoc _ (pm R (translate d)) _, ((translate_pre d side).map (pm R)).eq, ← mul_assoc]

variable (u : GL (Ax M E S) R) (g : Perm M) (side : Bool)

lemma op_val :
    (op u g side).val =
      (u.val ⊗ₖ 1).submatrix (post g side).symm (pre side) := by
  simp only [op, Units.val_mul, pm_val, pmat_mul, mul_pmat]
  rfl

lemma op_val_apply (i j : Page M E S) :
    (op u g side).val i j =
    u.val ((post g side).symm i).1 (pre side j).1 *
      (1 : Matrix _ _ R) ((post g side).symm i).2 (pre side j).2 := by
  rw [op_val]
  rfl

lemma op_inv_val :
    (op u g side)⁻¹.val =
      (u⁻¹.val ⊗ₖ 1).submatrix (pre side) (post g side).symm := by
  rw [op, mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv (pm R), ← mul_assoc]
  simp only [Units.val_mul, pm_val, pmat_mul, mul_pmat, Groups.glTens_inv_val,
    inv_one, Units.val_one]
  rfl

lemma op_inv_val_apply (i j : Page M E S) :
    (op u g side)⁻¹.val i j =
    u⁻¹.val (pre side i).1 ((post g side).symm j).1 *
      (1 : Matrix _ _ R) (pre side i).2 ((post g side).symm j).2 := by
  rw [op_inv_val]
  rfl

lemma op_det :
    (op u g side).val.det =
    (u.val.det * (Perm.sign (turn (cond side g 1) : Perm (Ax M E S)) : ℤ)) ^
      Fintype.card (E × S) := by
  have hf : (post g side * pre side : Perm (Page M E S)) =
      translate (cond side g 1) := by cases side <;> rfl
  rw [op, Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm _ (Groups.glTens _).val.det,
    mul_assoc, ← det_mul, ← Units.val_mul, ← map_mul, hf, pm_translate]
  simp only [Groups.glTens_val, Units.val_one, det_kronecker, det_one, one_pow, mul_one, pm_val,
    det_pmat, mul_pow]

lemma op_det_one (h : u.val.det = 1) (he : Even (Fintype.card (E × S))) :
    (op u g side).val.det = 1 := by
  rw [op_det, h, one_mul]
  rcases Int.units_eq_one_or (Perm.sign (turn (cond side g 1) : Perm (Ax M E S))) with e|e
  · rw [e]; simp
  · rw [e]; simpa using he.neg_one_pow (α := R)

end Algebra

section Splice

variable {R : Type} [CommRing R] {P : Leaves R} {n : ℕ}

lemma splice_pm (p : Perm M) : Splice P n (pm R p) :=
  ⟨Knot.perm _, by rw [← map_inv]; exact Knot.perm _⟩

lemma op_splice {u : GL (Ax M E S) R} (h : Splice P n u) (g : Perm M) (side : Bool) :
    Splice P (n+3) (op u g side) := by
  refine ((splice_pm _).mul ?_).mul (splice_pm _)
  constructor
  · exact h.1.kron Knot.one
  · rw [Groups.glTens_inv_val]
    simp only [inv_one, Units.val_one]
    exact h.2.kron Knot.one

end Splice

section Norm

open scoped Matrix.Norms.L2Operator

variable (u v : GL (Ax M E S) ℂ) (g : Perm M) (side : Bool)

lemma op_det_norm : ‖(op u g side).val.det‖ = ‖u.val.det‖ ^ Fintype.card (E × S) := by
  rw [op_det, norm_pow, norm_mul]
  rcases Int.units_eq_one_or (Perm.sign (turn (cond side g 1) : Perm (Ax M E S))) with e|e <;>
    rw [e] <;> simp

variable [Nonempty E] [Nonempty S]

lemma op_norm : ‖(op u g side).val‖ = ‖u.val‖ := by
  rw [op_val, l2_opNorm_submatrix_equiv, OAI.Analysis.TensorNorm.l2_opNorm_kronecker, norm_one, mul_one]

lemma op_inv_norm : ‖(op u g side)⁻¹.val‖ = ‖u⁻¹.val‖ := by
  rw [op_inv_val, l2_opNorm_submatrix_equiv, OAI.Analysis.TensorNorm.l2_opNorm_kronecker, norm_one, mul_one]

lemma op_sub_norm : ‖(op u g side).val - (op v g side).val‖ = ‖u.val - v.val‖ := by
  have eq : (op u g side).val - (op v g side).val =
      ((u.val - v.val) ⊗ₖ 1).submatrix (post g side).symm (pre side) := by
    ext i j
    rw [Matrix.sub_apply, op_val_apply, op_val_apply, ← sub_mul]
    rfl
  rw [eq, l2_opNorm_submatrix_equiv, OAI.Analysis.TensorNorm.l2_opNorm_kronecker, norm_one, mul_one]

end Norm

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect
