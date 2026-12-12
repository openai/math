module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Comparison
public import OAI.NumberTheory.Transcendence.Shared.Compound

/-!
# Tensor and exterior powers within a comparison family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical Kronecker
open NumberField

variable {K n m : Type} [Field K] [Fintype n] [Fintype m]

/-! ### Reindexing -/

def Comparison.reindex (e : n ≃ m) (c : Comparison K n) : Comparison K m :=
  .ofUnit (fun v => (c.mat v).submatrix e.symm e.symm)
    (fun v => (Matrix.isUnit_submatrix_equiv _ _).mpr (c.unit v))

@[simp] lemma Comparison.mat_reindex (e : n ≃ m) (c : Comparison K n) (v) :
    (c.reindex e).mat v = (c.mat v).submatrix e.symm e.symm := rfl

def Projection.reindex (e : n ≃ m) (c : Comparison K n) : Projection c (c.reindex e) where
  mat := (1 : Matrix n n ℚ).submatrix e.symm (Equiv.refl n)
  surjective := by
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨(1 : Matrix n n ℚ).submatrix (Equiv.refl n) e.symm, ?_⟩
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one _ e.symm.injective]
  intertwine v := by
    rw [← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _),
      Comparison.mat_reindex, Matrix.submatrix_mul_equiv]
    nth_rw 1 [show c.mat v = (c.mat v).submatrix (Equiv.refl n) (Equiv.refl n) from rfl]
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]

lemma CmpFamily.reindex (A : CmpFamily K) (e : n ≃ m) {c : Comparison K n}
    (h : A.mem c) : A.mem (c.reindex e) :=
  A.quot (.reindex e c) h

/-! ### Tensor powers -/

def Comparison.tensorPow (c : Comparison K n) : (k : ℕ) → Comparison K (Fin k → n)
  | 0 => 1
  | k+1 => (c.prod (c.tensorPow k)).reindex (Fin.consEquiv _)

lemma CmpFamily.tensorPow (A : CmpFamily K) (k : ℕ) {c : Comparison K n}
    (h : A.mem c) : A.mem (c.tensorPow k) := by
  induction k with
  | zero => rw [Comparison.tensorPow]; exact A.one
  | succ k ih =>
    rw [Comparison.tensorPow]
    exact A.reindex _ (A.prod h ih)

lemma Comparison.mat_tensorPow_apply (c : Comparison K n) (k : ℕ)
    (v) (x y : Fin k → n) :
    (c.tensorPow k).mat v x y = ∏ i, c.mat v (x i) (y i) := by
  induction k with
  | zero =>
    rw [Comparison.tensorPow, Comparison.mat_one, Matrix.one_apply,
      ite_eq_left (Subsingleton.elim x y), Fin.prod_univ_zero]
  | succ k ih =>
    rw [Comparison.tensorPow, Comparison.mat_reindex, Comparison.mat_prod,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ih, Fin.prod_univ_succ]
    rfl

lemma Comparison.mat_tensorPow (c : Comparison K n) (k : ℕ) (v) :
    (c.tensorPow k).mat v = Matrix.of fun x y => ∏ i, c.mat v (x i) (y i) := by
  ext
  exact c.mat_tensorPow_apply ..

/-! ### Exterior powers -/

def Comparison.compound (k : ℕ) (c : Comparison K n) :
    Comparison K (Set.powersetCard n k) :=
  .ofUnit (fun v => (c.mat v).compound k) (fun v => Matrix.compound_isUnit _ (c.unit v))

@[simp] lemma Comparison.mat_compound (k : ℕ) (c : Comparison K n) (v) :
    (c.compound k).mat v = (c.mat v).compound k := rfl

@[simp] lemma Comparison.compound_one (k : ℕ) :
    (1 : Comparison K n).compound k = 1 :=
  Comparison.ext _ _ fun v => by simp

def Projection.exterior [DecidableEq n] (k : ℕ) (c : Comparison K n) :
    Projection (c.tensorPow k) (c.compound k) where
  mat := Matrix.exteriorQuot n k ℚ
  surjective := Matrix.exteriorQuot_surjective
  intertwine v := by
    rw [Matrix.exteriorQuot_map, Comparison.mat_tensorPow, Comparison.mat_compound,
      Matrix.compound_times_exteriorQuot]

lemma CmpFamily.compound (A : CmpFamily K) (k : ℕ) {c : Comparison K n}
    (h : A.mem c) : A.mem (c.compound k) :=
  A.quot (.exterior k c) (A.tensorPow k h)

end OAI.NumberTheory.Transcendence.CurvePeriods
