module

public import OAI.NumberTheory.ShaFiniteness.Op.Support

/-!
# Inverses and subgroup support

The group algebra is graded by left cosets. Right or left inverse
calculations can be truncated to a subgroup.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Classical

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {K G : Type} [Field K] [Group G]

variable {S : Obj.{0}} [HIdx S] {A B : Op S K G} {H : Subgroup G}

@[internal] private def project (H : Subgroup G) (A : Op S K G) : Op S K G :=
  ★(A.map fun m => MonoidAlgebra.ofCoeff (m.coeff.filter (· ∈ H)))

private lemma project_one (H : Subgroup G) : project H (1 : Op S K G) = 1 := by
  standardize
  ext i j g
  rw [Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  by_cases hg : g ∈ H
  · exact ite_eq_left hg
  have hg' : 1 ≠ g := by rintro rfl; exact hg H.one_mem
  rw [ite_eq_right hg, Matrix.one_apply]
  split <;> simp [MonoidAlgebra.one_def, hg']

private lemma project_mul (h : A.Supported H) (B : Op S K G) :
    A * project H B = project H (A * B) := by
  standardize with h
  ext i j g
  rw [Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
  simp only [Matrix.mul_apply, Matrix.map_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.filter_apply]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun l _ => Finsupp.sum_congr fun x hx => ?_
    have hx := h i l x (Finsupp.mem_support_iff.mp hx)
    rw [ite_eq_left (H.mul_mem (H.inv_mem hx) hg)]
  · unfold Finsupp.sum
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun x hx => ?_
    have hx := h i l x (Finsupp.mem_support_iff.mp hx)
    dsimp only
    rw [ite_eq_right, mul_zero]
    exact fun hx' => hg (by simpa using H.mul_mem hx hx')

lemma Supported.inverse (h : A.Supported H) : (Ring.inverse A).Supported H := by
  by_cases hu : IsUnit A
  · rw [show Ring.inverse A = project H (Ring.inverse A) by
      apply hu.mul_left_cancel; rw [project_mul h, Ring.mul_inverse_cancel _ hu, project_one]]
    generalize Ring.inverse A = X
    standardize
    intro i j g
    rw [Matrix.map_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
    exact fun h => of_not_not fun e => h (ite_eq_right e)
  rw [Ring.inverse_non_unit _ hu]
  exact supported_zero _

lemma Pure.inverse (h : A.Pure) : (Ring.inverse A).Pure :=
  Supported.inverse (H := ⊥) h

lemma Supported.mul_subgroup (h : A.Supported H) (h' : B.Supported H) :
    (A * B).Supported H := (h.mul h').mono (by rintro _ ⟨_, ha, _, hb, rfl⟩; exact H.mul_mem ha hb)

lemma Pure.supported_subgroup (h : A.Pure) (H : Subgroup G) : A.Supported H :=
  Supported.mono h (Set.singleton_subset_iff.mpr H.one_mem)

def ofMatrixHom : (HMatrix S S K) →+* Op S K G where
  toFun := ofMatrix
  map_add' := ofMatrix_add
  map_mul' := ofMatrix_mul
  map_one' := ofMatrix_one
  map_zero' := ofMatrix_zero

lemma Pure.isUnit_matrix (hp : A.Pure) (h : IsUnit A) : IsUnit A.matrix := by
  refine isUnit_iff_exists.mpr ⟨(Ring.inverse A).matrix, ?_, ?_⟩
  · rw [← hp.matrix_mul hp.inverse, Ring.mul_inverse_cancel _ h,
      ← ofMatrix_one, matrix_ofMatrix]
  · rw [← hp.inverse.matrix_mul hp, Ring.inverse_mul_cancel _ h,
      ← ofMatrix_one, matrix_ofMatrix]

lemma isUnit_ofMatrix {M : HMatrix S S K} :
    IsUnit (ofMatrix M : Op S K G) ↔ IsUnit M := by
  constructor
  · intro h
    simpa using (pure_ofMatrix _).isUnit_matrix h
  · exact fun h => h.map ofMatrixHom

lemma _root_.Matrix.isUnit_iff_rank_card {S : Type*} [Fintype S] [DecidableEq S]
    {F : Type*} [Field F] (M : Matrix S S F) :
    IsUnit M ↔ M.rank = Nat.card S := by
  rw [Nat.card_eq_fintype_card]
  refine ⟨Matrix.rank_of_isUnit M, fun h => Matrix.mulVec_surjective_iff_isUnit.mp ?_⟩
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact h

lemma Pure.isUnit_iff (hp : A.Pure) : IsUnit A ↔ A.rawRank = hcard S := by
  have h : IsUnit A.matrix ↔ A.rawRank = hcard S := by
    rw [isUnit_iff_exists]
    standardize
    exact isUnit_iff_exists.symm.trans (Matrix.isUnit_iff_rank_card _)
  rw [← h, ← isUnit_ofMatrix (G := G), hp.ofMatrix_matrix]

lemma Pure.rank_one [hs : Nonempty S] (hp : A.Pure) (h : IsUnit A) : A.rank = 1 := by
  rw [rank, hp.isUnit_iff.mp h, div_self, HasSt.one.sts_eq]
  have : HFinite S := inferInstance
  standardize with hs this
  exact_mod_cast (Nat.card_pos (α := S)).ne'

end OAI.NumberTheory.ShaFiniteness.Op
