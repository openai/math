module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

/-- Bundle index types. Unlike `FintypeCat`, remembers both instances, so that
e.g. square matrices have definitionally the expected "one" and multiplication.
Use for quantification/packaging; ordinary declarations can just use unbundled
`(n : Type) [DecidableEq n] [Fintype n]`. -/
structure FI where
  α : Type
  [dec : DecidableEq α]
  [fin : Fintype α]

attribute [instance] FI.dec FI.fin

instance : CoeSort FI Type := ⟨FI.α⟩

/-- Bundle up. -/
abbrev FI.of (n : Type) [DecidableEq n] [Fintype n] : FI := ⟨n⟩

/-- Formal tensor expressions, using a variable, the unit, direct sum, tensor product,
and dual. -/
inductive TensorExpr
  | x
  | one
  | plus (e f : TensorExpr)
  | tens (e f : TensorExpr)
  | dual (e : TensorExpr)

namespace TensorExpr

/-- Bundled index type. Written with the recursor so all reductions are easy definitional
equalities. -/
abbrev idxFI (e : TensorExpr) (n : FI) : FI :=
  TensorExpr.rec (motive := fun _ => FI) n (.of Unit)
    (fun _ _ i j => .of (i ⊕ j)) (fun _ _ i j => .of (i × j)) (fun _ i => i) e

/-- Type of coordinate indices after interpreting the expression in coordinates indexed by
`n`. Reduces definitionally to `n`, `Unit`, `Sum`, `Prod`, or unchanged, respectively,
in the five cases. Instances for an unknown expression are inferred through `FI`. -/
abbrev idx (e : TensorExpr) (n : Type) [DecidableEq n] [Fintype n] : Type :=
  e.idxFI (.of n)

end TensorExpr

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Direct sum of invertible matrices. -/
def glSum : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := fun x y ↦ by simp [fromBlocks_multiply] }

@[simp]
lemma glSum_val (x : GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val := rfl

@[simp]
lemma glSum_inv_val (x : GL m R × GL n R) :
    ((glSum x)⁻¹).val = fromBlocks (x.1⁻¹).val 0 0 (x.2⁻¹).val := rfl

lemma glSum_injective : Function.Injective (glSum (m := m) (n := n) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glSum_val, glSum_val, fromBlocks_inj] at h
  exact Prod.ext (Units.ext h.1) (Units.ext h.2.2.2)

/-- Kronecker product of invertible matrices. -/
def glTens : GL m R × GL n R →* GL (m × n) R where
  toFun x := x.1.kronecker x.2
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)

@[simp]
lemma glTens_val (x : GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val := rfl

@[simp]
lemma glTens_inv_val (x : GL m R × GL n R) :
    ((glTens x)⁻¹).val = (x.1⁻¹).val ⊗ₖ (x.2⁻¹).val := rfl

/-- Contragredient. -/
def glDual : GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ (x⁻¹).valᵀ
      map_one' := transpose_one
      map_mul' := fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }

@[simp]
lemma glDual_val (x : GL n R) : (glDual x).val = (x⁻¹).valᵀ := rfl

@[simp]
lemma glDual_inv_val (x : GL n R) : ((glDual x)⁻¹).val = x.valᵀ := rfl

@[simp]
lemma glDual_glDual (x : GL n R) : glDual (glDual x) = x := rfl

/-- Reindexing. -/
def glReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

@[simp]
lemma glReindex_symm (e : m ≃ n) : (glReindex (R := R) e).symm = glReindex e.symm := rfl

@[simp]
lemma glReindex_val (e : m ≃ n) (x : GL m R) :
    (glReindex e x).val = reindex e e x.val := rfl

@[simp]
lemma glReindex_inv_val (e : m ≃ n) (x : GL m R) :
    ((glReindex e x)⁻¹).val = reindex e e (x⁻¹).val := rfl

lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ

lemma map_glTens (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glTens (x, y)) =
      glTens (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  exact map_mul σ _ _

lemma map_glDual (σ : R →+* S) (x : GL n R) :
    GeneralLinearGroup.map σ (glDual x) = glDual (GeneralLinearGroup.map σ x) :=
  rfl

lemma map_glReindex (σ : R →+* S) (e : m ≃ n) (x : GL m R) :
    GeneralLinearGroup.map σ (glReindex e x) = glReindex e (GeneralLinearGroup.map σ x) :=
  rfl

/-- Invertible matrices vs linear automorphisms of column vectors. -/
def glLinear : GL n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ..)

lemma glLinear_apply (x : GL n R) (v : n → R) :
    glLinear x v = x.val *ᵥ v := rfl

lemma glLinear_eq_smul (x : GL n R) (v : n → R) :
    glLinear x v = x • v := rfl

lemma glLinear_toLinearMap (x : GL n R) :
    (glLinear x).toLinearMap = x.val.toLin' := rfl

lemma glLinear_symm_val (e : (n → R) ≃ₗ[R] (n → R)) :
    (glLinear.symm e).val = LinearMap.toMatrix' e.toLinearMap := rfl

@[simp]
lemma glLinear_symm_mulVec (e : (n → R) ≃ₗ[R] (n → R)) (v : n → R) :
    (glLinear.symm e).val *ᵥ v = e v :=
  congrArg (fun e => DFunLike.coe e v) (glLinear.apply_symm_apply e)

end linear

namespace TensorExpr

variable {n : Type} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate a formal tensor expression on invertible matrices. -/
def eval (e : TensorExpr) : GL n R →* GL (e.idx n) R :=
  TensorExpr.rec (motive := fun e => GL n R →* GL (e.idx n) R)
    (.id _) 1 (fun _ _ g h => glSum.comp (g.prod h)) (fun _ _ g h => glTens.comp (g.prod h))
    (fun _ g => glDual.comp g) e

lemma eval_x (g : GL n R) : x.eval g = g := rfl
lemma eval_one (g : GL n R) : one.eval g = 1 := rfl
lemma eval_plus (e f : TensorExpr) (g : GL n R) :
    (plus e f).eval g = glSum (e.eval g, f.eval g) := rfl
lemma eval_tens (e f : TensorExpr) (g : GL n R) :
    (tens e f).eval g = glTens (e.eval g, f.eval g) := rfl
lemma eval_dual (e : TensorExpr) (g : GL n R) : e.dual.eval g = glDual (e.eval g) := rfl

lemma map_eval (σ : R →+* S) (e : TensorExpr) (g : GL n R) :
    GeneralLinearGroup.map σ (e.eval g) = e.eval (GeneralLinearGroup.map σ g) := by
  induction e with
  | x => rfl
  | one => exact map_one (GeneralLinearGroup.map σ)
  | plus _ _ ih jh => rw [eval_plus, eval_plus, map_glSum, ih, jh]
  | tens _ _ ih jh => rw [eval_tens, eval_tens, map_glTens, ih, jh]
  | dual _ ih => rw [eval_dual, eval_dual, map_glDual, ih]

end TensorExpr

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

variable {m n m' n' R : Type*} [CommRing R]

section sum

variable (m n R) in
/-- Column vectors and direct sum. In this direction it's `Sum.elim`. -/
def vecSumEquiv : ((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm

@[simp]
lemma vecSumEquiv_apply (p : (m → R) × (n → R)) :
    vecSumEquiv m n R p = Sum.elim p.1 p.2 := rfl

@[simp]
lemma vecSumEquiv_symm_apply (v : m ⊕ n → R) :
    (vecSumEquiv m n R).symm v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl

variable [Fintype m] [Fintype n]

lemma fromBlocks_mulVec_sumElim
    (A : Matrix m' m R) (B : Matrix m' n R) (C : Matrix n' m R) (D : Matrix n' n R)
    (x : m → R) (y : n → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..

lemma fromBlocks_mulVec_sumElim_diag
    (A : Matrix m' m R) (D : Matrix n' n R) (x : m → R) (y : n → R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y) := by
  rw [fromBlocks_mulVec_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]

lemma fromBlocks_mulVec_vecSumEquiv
    (A : Matrix m' m R) (D : Matrix n' n R) (p : (m → R) × (n → R)) :
    fromBlocks A 0 0 D *ᵥ vecSumEquiv m n R p =
      vecSumEquiv m' n' R ((A.mulVecLin.prodMap D.mulVecLin) p) :=
  fromBlocks_mulVec_sumElim_diag ..

end sum

section tensor

/-- Pure tensors in columns. -/
def vecTensor : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)

@[simp]
lemma vecTensor_apply (x : m → R) (y : n → R) (i : m × n) :
    vecTensor x y i = x i.1 * y i.2 := rfl

lemma vecTensor_add_left (x x' : m → R) (y : n → R) :
    vecTensor (x + x') y = vecTensor x y + vecTensor x' y := by
  rw [map_add, LinearMap.add_apply]

lemma vecTensor_smul_left (r : R) (x : m → R) (y : n → R) :
    vecTensor (r • x) y = r • vecTensor x y := by
  rw [map_smul, LinearMap.smul_apply]

lemma vecTensor_single_single [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    vecTensor (Pi.single i a) (Pi.single j b) = Pi.single (i, j) (a * b) := by
  funext ⟨k, l⟩
  by_cases h : l = j <;> simp [Pi.single_apply, h, ite_mul]

section equivalence

variable [Finite m] [Finite n]

variable (m n R) in
/-- Columns with product indexing realize the tensor product of column spaces. -/
def vecTensorEquiv : (m → R) ⊗[R] (n → R) ≃ₗ[R] (m × n → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun

@[simp]
lemma vecTensorEquiv_tmul (x : m → R) (y : n → R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y := by
  funext ⟨i, j⟩
  rw [vecTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr]
  exact _root_.mul_comm ..

@[simp]
lemma vecTensorEquiv_symm_vecTensor (x : m → R) (y : n → R) :
    (vecTensorEquiv m n R).symm (vecTensor x y) = x ⊗ₜ[R] y := by
  rw [← vecTensorEquiv_tmul, LinearEquiv.symm_apply_apply]

/-- Induct on column vectors using pure tensors. -/
@[elab_as_elim]
lemma vecTensor_induction {motive : (m × n → R) → Prop} (v : m × n → R)
    (tmul : ∀ x y, motive (vecTensor x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive v := by
  obtain ⟨t, rfl⟩ := (vecTensorEquiv m n R).surjective v
  induction t with
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh

end equivalence

variable [Fintype m] [Fintype n]

lemma dotProduct_vecTensor_vecTensor (x : m → R) (y : n → R) (x' : m → R) (y' : n → R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma kronecker_mulVec_vecTensor
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y

lemma kronecker_mulVec_vecTensorEquiv [Finite m'] [Finite n']
    (A : Matrix m' m R) (B : Matrix n' n R) (t : (m → R) ⊗[R] (n → R)) :
    (A ⊗ₖ B) *ᵥ vecTensorEquiv m n R t =
      vecTensorEquiv m' n' R (TensorProduct.map A.mulVecLin B.mulVecLin t) := by
  induction t with
  | tmul x y =>
    rw [vecTensorEquiv_tmul, TensorProduct.map_tmul, vecTensorEquiv_tmul]
    exact kronecker_mulVec_vecTensor ..
  | add x y ih jh => rw [map_add, mulVec_add, map_add, map_add, ih, jh]

end tensor

section dual

variable [Fintype m] [Fintype n]

lemma transpose_mulVec_dotProduct (A : Matrix m n R) (x : m → R) (y : n → R) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_mulVec]

variable [DecidableEq m] [DecidableEq n]

lemma dotProductEquiv_transpose_mulVec (A : Matrix m n R) (x : m → R) :
    dotProductEquiv R n (Aᵀ *ᵥ x) =
      A.mulVecLin.dualMap (dotProductEquiv R m x) :=
  LinearMap.ext fun _ => transpose_mulVec_dotProduct ..

lemma dotProduct_glDual_mulVec (g : GL n R) (x y : n → R) :
    ((glDual g).val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = x ⬝ᵥ y := by
  rw [glDual_val, transpose_mulVec_dotProduct, mulVec_mulVec, Units.inv_mul, one_mulVec]

end dual

end OAI.NumberTheory.Transcendence.Groups
