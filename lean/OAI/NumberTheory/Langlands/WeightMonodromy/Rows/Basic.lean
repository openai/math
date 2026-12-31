module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Defs
public import OAI.LinearAlgebra.Langlands.Vector
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Elementary properties of rows

Row and (inverse frame) column bases, isometric actions and continuity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open LinearAlgebra.Langlands

open Module Submodule

variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K] (R : Rows G K)

theorem row_ext {V : Type*} [AddCommMonoid V] [Module K V]
    {f g : (R.ι → K) →ₗ[K] V} (h : ∀ a, f (R.row a) = g (R.row a)) : f = g :=
  (Pi.basisFun K R.ι).ext fun i ↦ by rw [← R.row_frame, h]

theorem span_row : span K (Set.range R.row) = ⊤ := by
  refine top_unique ?_
  rw [← (Pi.basisFun K R.ι).span_eq]
  exact span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨_, R.row_frame i⟩)

/-- Basis of columns, using inverses of the labels of the row frame. -/
def colBasis : Basis R.ι K (R.ι → K) := (Pi.basisFun K R.ι).map R.gram

theorem col_frame_inv (i : R.ι) : R.col (R.frame i)⁻¹ = R.colBasis i := by
  rw [col, inv_inv, R.row_frame, colBasis, Basis.map_apply]

theorem span_col : span K (Set.range R.col) = ⊤ := by
  refine top_unique ?_
  rw [← R.colBasis.span_eq]
  exact span_mono (Set.range_subset_iff.mpr fun i ↦ ⟨_, R.col_frame_inv i⟩)

theorem colBasis_equivFun (g : G) : R.colBasis.equivFun (R.col g) = R.row g⁻¹ := by
  simp [colBasis, col]

theorem right_one : R.right 1 = 1 :=
  R.row_ext fun g ↦ by rw [R.right_row, mul_one, End.one_apply]

theorem right_mul (g h : G) : R.right (g * h) = R.right h * R.right g :=
  R.row_ext fun x ↦ by rw [End.mul_apply, R.right_row, R.right_row, R.right_row, mul_assoc]

theorem commute (g h : G) : Commute (R.act g) (R.right h) :=
  R.row_ext fun x ↦ by
    rw [End.mul_apply, End.mul_apply, R.right_row, R.act_row, R.act_row, R.right_row, mul_assoc]

theorem act_basisFun (g : G) (i : R.ι) :
    R.act g (Pi.basisFun K R.ι i) = R.row (g * R.frame i) := by
  rw [← R.row_frame, R.act_row]

theorem dotAdj_act_col (g h : G) : dotAdj (R.act g) (R.col h) = R.col (g⁻¹ * h) := by
  funext i
  rw [dotAdj_apply, R.act_basisFun, R.dot, R.col_apply, mul_assoc, R.coeff_comm g,
    mul_inv_rev, inv_inv, mul_assoc]

theorem norm_col_le (g : G) : ‖R.col g‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [R.col_apply]
  exact R.norm_coeff_le _

instance : Nonempty R.ι := by
  by_contra! h
  obtain ⟨g, hg⟩ := R.exists_norm_coeff
  have hm := R.dot g 1
  simp only [inv_one, mul_one, dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at hm
  rw [← hm, norm_zero] at hg
  exact zero_ne_one hg

section Ultra

variable [IsUltrametricDist K]

theorem norm_row (g : G) : ‖R.row g‖ = 1 := by
  apply (R.norm_row_le g).antisymm
  obtain ⟨x, hx⟩ := R.exists_norm_coeff
  have h := norm_dotProduct_le (R.row g) (R.col (x⁻¹ * g))
  rw [R.dot, mul_inv_rev, inv_inv, mul_inv_cancel_left, hx] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (R.norm_col_le _))

theorem norm_col (g : G) : ‖R.col g‖ = 1 := by
  apply (R.norm_col_le g).antisymm
  obtain ⟨x, hx⟩ := R.exists_norm_coeff
  have h := norm_dotProduct_le (R.row (x * g)) (R.col g)
  rwa [R.dot, mul_inv_cancel_right, hx, R.norm_row, one_mul] at h

theorem norm_act (g : G) (x : R.ι → K) : ‖R.act g x‖ = ‖x‖ := by
  have h (a : G) := norm_map_le_of_basisFun (R.act a)
    (fun i ↦ by rw [R.act_basisFun]; exact R.norm_row_le _)
  apply (h g x).antisymm
  simpa only [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply] using
    h g⁻¹ (R.act g x)

theorem norm_right (g : G) (x : R.ι → K) : ‖R.right g x‖ = ‖x‖ := by
  have h (a : G) := norm_map_le_of_basisFun (R.right a)
    (fun i ↦ by rw [← R.row_frame, R.right_row]; exact R.norm_row_le _)
  apply (h g x).antisymm
  simpa only [← End.mul_apply, ← R.right_mul, mul_inv_cancel, R.right_one, End.one_apply] using
    h g⁻¹ (R.right g x)

theorem norm_gram_le (x : R.ι → K) : ‖R.gram x‖ ≤ ‖x‖ := by
  refine norm_map_le_of_basisFun R.gram.toLinearMap (fun i ↦ ?_) x
  rw [LinearEquiv.coe_coe, ← R.row_frame]
  simpa only [col, inv_inv] using R.norm_col_le (R.frame i)⁻¹

end Ultra

theorem continuous_coeff : Continuous R.coeff := by
  have h : R.coeff = fun g ↦ R.row g ⬝ᵥ R.col 1 := by
    ext g
    rw [R.dot, inv_one, mul_one]
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp R.continuous_row).mul continuous_const

theorem continuous_col [IsTopologicalGroup G] : Continuous R.col := by
  apply continuous_pi
  intro i
  simp_rw [R.col_apply]
  exact R.continuous_coeff.comp (continuous_const.mul continuous_inv)

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
