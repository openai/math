module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Euclidean coordinates and the standard inner product in finite dimension. -/

namespace OAI

/-! The Euclidean n-space model, with wrapped instances. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe

open scoped RealInnerProductSpace

/-- Euclidean n-space with orthonormal coordinates. -/
def Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
deriving NormedAddCommGroup, InnerProductSpace ℝ, MeasurableSpace, BorelSpace

namespace Rn

variable {n : ℕ}

instance : FiniteDimensional ℝ (Rn n) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))

instance [NeZero n] : Nontrivial (Rn n) := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin n)))

/-- Identification with Mathlib Euclidean n-space. -/
def vec (n : ℕ) : Rn n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.refl ℝ (Rn n)

/-- Coordinate. -/
def coord (x : Rn n) (i : Fin n) : ℝ := (vec n x) i

instance : CoeFun (Rn n) (fun _ => Fin n → ℝ) := ⟨coord⟩

@[ext] theorem ext {x y : Rn n} (h : ∀ i, x i = y i) : x = y := by
  apply (vec n).injective; ext i; exact h i

@[simp] theorem vec_apply (x : Rn n) (i : Fin n) : vec n x i = x i := rfl

@[simp] theorem vec_symm_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (vec n).symm x i = x i := rfl

@[simp] theorem zero_apply (i : Fin n) : (0 : Rn n) i = 0 := rfl
@[simp] theorem add_apply (x y : Rn n) (i : Fin n) : (x + y) i = x i + y i := rfl
@[simp] theorem neg_apply (x : Rn n) (i : Fin n) : (-x) i = -x i := rfl
@[simp] theorem sub_apply (x y : Rn n) (i : Fin n) : (x - y) i = x i - y i := rfl
@[simp] theorem smul_apply (r : ℝ) (x : Rn n) (i : Fin n) : (r • x) i = r * x i := rfl

/-- Construct from coordinates. -/
def ofFun (x : Fin n → ℝ) : Rn n := WithLp.toLp 2 x

@[simp] theorem ofFun_apply (x : Fin n → ℝ) (i : Fin n) : ofFun x i = x i := rfl

@[simp] theorem ofFun_coord (x : Rn n) : ofFun x = x := rfl

/-- Coordinate projection. -/
def proj (i : Fin n) : Rn n →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem proj_apply (i : Fin n) (x : Rn n) : proj i x = x i := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Rn n) (i : Fin n) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, (f j) i :=
  map_sum (proj i) f s

/-- Continuous linear equivalence with tuples. -/
def equiv (n : ℕ) : Rn n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ

@[simp] theorem equiv_apply (x : Rn n) : equiv n x = x := rfl
@[simp] theorem equiv_symm_apply (x : Fin n → ℝ) : (equiv n).symm x = ofFun x := rfl

/-- Standard basis. -/
def basis (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Rn n) := EuclideanSpace.basisFun (Fin n) ℝ

@[simp] theorem basis_apply (i j : Fin n) : basis n i j = if j = i then 1 else 0 := by
  change EuclideanSpace.basisFun _ ℝ i j = _
  rw [EuclideanSpace.basisFun_apply]; exact PiLp.single_apply _ _ _ _ _

@[simp] theorem basis_repr : (basis n).repr = vec n := rfl

@[simp] theorem basis_inner (i : Fin n) (x : Rn n) : ⟪basis n i, x⟫ = x i :=
  ((basis n).repr_apply_apply _ _).symm

@[simp] theorem inner_basis (x : Rn n) (i : Fin n) : ⟪x, basis n i⟫ = x i := by
  rw [real_inner_comm, basis_inner]

theorem inner_eq_sum (x y : Rn n) : ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [← (vec n).inner_map_map, PiLp.inner_apply]
  simp [mul_comm]

theorem norm_sq_eq_sum (x : Rn n) : ‖x‖^2 = ∑ i, (x i)^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp [sq]

theorem norm_apply_le (x : Rn n) (i : Fin n) : ‖x i‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le (vec n x) i

@[simp] theorem sum_smul_basis (x : Rn n) : ∑ i, x i • basis n i = x :=
  (basis n).sum_repr x

@[simp] theorem finrank : Module.finrank ℝ (Rn n) = n :=
  finrank_euclideanSpace_fin

end Rn

abbrev E4 := Rn 4

namespace E4

@[simp] abbrev vec := Rn.vec 4
@[simp] abbrev basis := Rn.basis 4
@[simp] abbrev equiv := Rn.equiv 4
@[simp] abbrev ofFun := @Rn.ofFun 4
@[simp] abbrev proj := @Rn.proj 4
export Rn (ext vec_apply vec_symm_apply zero_apply add_apply neg_apply sub_apply smul_apply
  ofFun_apply ofFun_coord proj_apply sum_apply equiv_apply equiv_symm_apply basis_apply basis_repr
  basis_inner inner_basis inner_eq_sum norm_sq_eq_sum norm_apply_le sum_smul_basis finrank)

/-- Construct from coordinates. -/
def mk (x0 x1 x2 x3 : ℝ) : E4 := ofFun ![x0,x1,x2,x3]

@[simp] theorem mk_apply (x0 x1 x2 x3 : ℝ) (i : Fin 4) :
    mk x0 x1 x2 x3 i = ![x0,x1,x2,x3] i := rfl

@[simp] theorem mk_coord (x : E4) : mk (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

@[simp] abbrev e0 := basis 0
@[simp] abbrev e1 := basis 1
@[simp] abbrev e2 := basis 2
@[simp] abbrev e3 := basis 3

end E4
end Yamabe

end

end OAI
