module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison
public import OAI.NumberTheory.Langlands.WDOps
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Operations on comparison frames
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

open Module Filter

variable {k G W S : Type} [Field k] [CommRing S] [Algebra k S] [Group G] [Group W]

open scoped Kronecker TensorProduct Matrix

section Kronecker

variable {U V U' V' : Type} [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup U'] [AddCommGroup V'] [Module k U] [Module k V]
  [Module k U'] [Module k V'] {m n m' n' : Type}

theorem map_kron {R : Type} [CommRing R] {F : Type}
    [FunLike F R S] [RingHomClass F R S] (φ : F)
    (A : Matrix m n R) (B : Matrix m' n' R) :
    (A ⊗ₖ B).map φ = A.map φ ⊗ₖ B.map φ := by
  ext
  exact map_mul φ _ _

theorem deriv_kron (δ : Derivation k S S) (A : Matrix m n S) (B : Matrix m' n' S) :
    (A ⊗ₖ B).map δ = A.map δ ⊗ₖ B + A ⊗ₖ B.map δ := by
  ext
  change δ (_ * _) = δ _ * _ + _ * δ _
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm]

variable [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m] [DecidableEq m']

theorem mat_tensor (b : Basis m k U) (c : Basis n k V)
    (b' : Basis m' k U') (c' : Basis n' k V')
    (f : U →ₗ[k] V) (f' : U' →ₗ[k] V') :
    mat S (b.tensorProduct b') (c.tensorProduct c') (TensorProduct.map f f') =
      mat S b c f ⊗ₖ mat S b' c' f' := by
  change (LinearMap.toMatrix _ _ _).map _ = _
  rw [TensorProduct.toMatrix_map, map_kron]
  rfl

variable [DecidableEq n] [DecidableEq n']

theorem MatInv.kron {A : Matrix m n S} {B : Matrix m' n' S}
    (h : MatInv A) (k' : MatInv B) : MatInv (A ⊗ₖ B) := by
  refine ⟨h.inv ⊗ₖ k'.inv, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, h.mul_inv, k'.mul_inv, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, h.inv_mul, k'.inv_mul, Matrix.one_kronecker_one]

theorem mat_dual (b : Basis m k U) (c : Basis n k V) (f : U →ₗ[k] V) :
    mat S c.dualBasis b.dualBasis f.dualMap = (mat S b c f)ᵀ := by
  change (LinearMap.toMatrix _ _ _).map _ = _
  rw [LinearMap.dualMap_def, LinearMap.toMatrix_transpose]
  rfl

end Kronecker

section Action

variable {m m' : Type} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']
  (X X' : FRep k G) (b : Basis m k X) (b' : Basis m' k X')

private theorem tensor_action (g : G) :
    mat S (b.tensorProduct b') (b.tensorProduct b') ((X.tensor X').ρ g) =
      mat S b b (X.ρ g) ⊗ₖ mat S b' b' (X'.ρ g) :=
  mat_tensor ..

private theorem dual_action (g : G) :
    mat S b.dualBasis b.dualBasis (X.dual.ρ g) = (mat S b b (X.ρ g⁻¹))ᵀ :=
  mat_dual ..

theorem mat_action_mul (g h : G) :
    mat S b b (X.ρ g) * mat S b b (X.ρ h) = mat S b b (X.ρ (g * h)) := by
  rw [map_mul, ← mat_comp]
  rfl

theorem mat_action_inv (g : G) :
    mat S b b (X.ρ g) * mat S b b (X.ρ g⁻¹) = 1 := by
  rw [mat_action_mul, mul_inv_cancel, map_one]
  exact mat_id b

theorem mat_inv_action (g : G) :
    mat S b b (X.ρ g⁻¹) * mat S b b (X.ρ g) = 1 := by
  rw [mat_action_mul, inv_mul_cancel, map_one]
  exact mat_id b

end Action

namespace Comparison.Frame

variable [CharZero k] [TopologicalSpace W] [WeilDegree W]
  {C : Comparison k G W S}
  {X X' : FRep k G} {D D' : WD k W}
  (F : C.Frame X D) (F' : C.Frame X' D')

def tensor : C.Frame (X.tensor X') (D.tensor D') where
  m := F.m × F'.m
  n := F.n × F'.n
  b := F.b.tensorProduct F'.b
  c := F.c.tensorProduct F'.c
  Y := F.Y ⊗ₖ F'.Y
  inv := F.inv.kron F'.inv
  smooth := by
    filter_upwards [F.smooth, F'.smooth] with j hj hj'
    rw [tensor_action, map_kron, ← Matrix.mul_kronecker_mul, hj, hj']
  weil w := by
    change _ = (F.Y ⊗ₖ F'.Y) * mat S (F.c.tensorProduct F'.c) (F.c.tensorProduct F'.c)
      ((D.r.tensor D'.r).ρ w)
    rw [tensor_action, tensor_action, map_kron,
      ← Matrix.mul_kronecker_mul, F.weil, F'.weil, Matrix.mul_kronecker_mul]
  mono := by
    change _ = (F.Y ⊗ₖ F'.Y) * mat S (F.c.tensorProduct F'.c) (F.c.tensorProduct F'.c)
      (TensorProduct.map D.N LinearMap.id + TensorProduct.map LinearMap.id D'.N)
    rw [map_add, mat_tensor, mat_tensor, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mat_id, mat_id,
      Matrix.mul_one, Matrix.mul_one, deriv_kron, F.mono, F'.mono]

theorem inverse_smooth :
    ∀ᶠ j in C.small,
      F.inv.inv.map (C.t j) = F.inv.inv * mat S F.b F.b (X.ρ (C.τ j)) := by
  filter_upwards [F.smooth] with j hj
  apply (F.inv.map (C.t j)).cancel_right
  rw [Matrix.mul_assoc, hj, ← Matrix.map_mul, F.inv.inv_mul, map_one_mat]

theorem inverse_weil (w : W) :
    mat S F.c F.c (D.r.ρ w) * F.inv.inv.map (C.s w) =
      F.inv.inv * mat S F.b F.b (X.ρ (C.π w)) := by
  apply (F.inv.map (C.s w)).cancel_right
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.weil, ← Matrix.map_mul, F.inv.inv_mul,
    map_one_mat, Matrix.mul_one, ← Matrix.mul_assoc, F.inv.inv_mul, Matrix.one_mul]

theorem inverse_mono :
    F.inv.inv.map C.d = -(mat S F.c F.c D.N * F.inv.inv) := by
  apply F.inv.cancel_left
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← F.mono, eq_neg_iff_add_eq_zero, add_comm,
    ← deriv_mul, F.inv.mul_inv]
  rw [← mat_id F.b, deriv_mat]

def dual : C.Frame X.dual D.dual where
  m := F.m
  n := F.n
  b := F.b.dualBasis
  c := F.c.dualBasis
  Y := F.inv.invᵀ
  inv := F.inv.symm.transpose
  smooth := by
    filter_upwards [F.inverse_smooth] with j hj
    rw [dual_action, Matrix.transpose_map, ← Matrix.transpose_mul, hj,
      Matrix.mul_assoc, mat_action_inv, Matrix.mul_one]
  weil w := by
    change _ = F.inv.invᵀ * mat S F.c.dualBasis F.c.dualBasis (D.r.dual.ρ w)
    rw [dual_action, dual_action, Matrix.transpose_map, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul]
    congr 1
    calc
      _ = mat S F.c F.c (D.r.ρ w⁻¹) *
          (mat S F.c F.c (D.r.ρ w) * F.inv.inv.map (C.s w)) *
          mat S F.b F.b (X.ρ ((C.π w)⁻¹)) := by
            rw [← Matrix.mul_assoc _ (mat S F.c F.c _), mat_inv_action, Matrix.one_mul]
      _ = _ := by rw [F.inverse_weil, Matrix.mul_assoc, Matrix.mul_assoc, mat_action_inv,
        Matrix.mul_one]
  mono := by
    change _ = F.inv.invᵀ * mat S F.c.dualBasis F.c.dualBasis (-D.N.dualMap)
    rw [map_neg (mat S F.c.dualBasis F.c.dualBasis) D.N.dualMap, mat_dual, Matrix.transpose_map,
      F.inverse_mono, Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_mul]

/-- Change the bases of a frame. -/
@[instance_reducible]
def rebase {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (b : Basis m k X) (c : Basis n k D) : C.Frame X D where
  m := m
  n := n
  b := b
  c := c
  Y := mat S F.b b LinearMap.id * F.Y * mat S c F.c LinearMap.id
  inv :=
    ((mat_inv (LinearEquiv.refl ..)).mul F.inv).mul (mat_inv (LinearEquiv.refl ..))
  smooth := by
    filter_upwards [F.smooth] with j hj
    rw [Matrix.map_mul, Matrix.map_mul, map_mat, map_mat, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← mat_comp, LinearMap.comp_id]
    rw [← LinearMap.id_comp (X.ρ _), mat_comp F.b, Matrix.mul_assoc _ _ (F.Y.map _), hj]
  weil w := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mat, map_mat, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← mat_comp, LinearMap.comp_id]
    rw [← LinearMap.id_comp (X.ρ _), mat_comp F.b, Matrix.mul_assoc _ _ (F.Y.map _), F.weil]
    simp only [Matrix.mul_assoc, ← mat_comp, LinearMap.id_comp, LinearMap.comp_id]
  mono := by
    simp only [deriv_mul, deriv_mat, F.mono, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc, ← mat_comp, LinearMap.id_comp, LinearMap.comp_id]

variable (C X) in
/-- For representations already smooth (relative to the comparison ring). -/
def ofSmooth (π : W →* G) (he : C.π = π)
    (hs : ∀ᶠ j in C.small, X.ρ (C.τ j) = 1) (ho : (X.comp π).OpenKer) :
    C.Frame X (.ofZero (X.comp π) ho) where
  m := Fin (finrank k X)
  n := Fin (finrank k X)
  b := finBasis k X
  c := finBasis k X
  Y := 1
  inv := ⟨1, Matrix.one_mul _, Matrix.one_mul _⟩
  smooth := by
    filter_upwards [hs] with j hj
    rw [map_one_mat, Matrix.mul_one, hj]
    exact mat_id _
  weil w := by rw [he, map_one_mat, Matrix.mul_one, Matrix.one_mul]; rfl
  mono := by
    change _ = 1 * mat S (finBasis k X) (finBasis k X) 0
    rw [map_zero, Matrix.one_mul, ← mat_id (finBasis k X), deriv_mat]

end Comparison.Frame

end OAI.NumberTheory.Langlands.LocalWD
