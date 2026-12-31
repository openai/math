module

public import Mathlib.Data.Matrix.Composition
public import OAI.NumberTheory.Langlands.PadicLocalField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Integral coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

/-- Coordinates identifying valuation lattice with standard lattice. -/
structure Crate (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] where
  s : ℕ
  [nz : NeZero s]
  b : Module.Basis (Fin s) ℚ_[p] K
  unit (x : K) : ‖x‖ ≤ 1 ↔ ∀ i, ‖b.equivFun x i‖ ≤ 1

attribute [instance] Crate.nz

open Matrix

namespace Crate

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [LocalFld K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (C : Crate p K)

abbrev I := Fin C.s

/-- Integral coordinates. -/
def v : integers K ≃+ (C.I → ℤ_[p]) where
  toFun x i := ⟨C.b.equivFun x i, (C.unit _).mp x.2 i⟩
  invFun y := ⟨C.b.equivFun.symm (fun i => y i),
    (C.unit _).mpr (by simp only [LinearEquiv.apply_symm_apply]; exact fun i => (y i).2)⟩
  map_add' x y := funext fun i => Subtype.ext (congrFun (map_add C.b.equivFun (x : K) (y : K)) i)
  left_inv x := Subtype.ext (C.b.equivFun.symm_apply_apply _)
  right_inv y := funext fun i => Subtype.ext (congrFun (C.b.equivFun.apply_symm_apply _) i)

def e (i : C.I) : integers K :=
  ⟨C.b i, (C.unit _).mpr fun j => by
    rw [Module.Basis.equivFun_self]
    split <;> simp⟩

def tab (x : integers K) : Matrix C.I C.I ℤ_[p] :=
  of fun i j => C.v (x * C.e j) i

theorem tab_map (x : integers K) :
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (C.tab x) = Algebra.leftMulMatrix C.b x := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem injective_mapMatrix : Function.Injective
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := C.I)) :=
  fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) h)

/-- Integral matrix of multiplication. -/
def σ : integers K →+* Matrix C.I C.I ℤ_[p] where
  toFun := C.tab
  map_zero' := C.injective_mapMatrix (by simp [tab_map, -RingHom.mapMatrix_apply])
  map_add' x y := C.injective_mapMatrix (by simp [tab_map, -RingHom.mapMatrix_apply])
  map_one' := C.injective_mapMatrix (by simp [tab_map, -RingHom.mapMatrix_apply])
  map_mul' x y := C.injective_mapMatrix (by simp [tab_map, -RingHom.mapMatrix_apply])

theorem σ_map (x : integers K) :
    (C.σ x).map (algebraMap ℤ_[p] ℚ_[p]) = Algebra.leftMulMatrix C.b x := C.tab_map x

theorem σ_mulVec (x y : integers K) : C.σ x *ᵥ C.v y = C.v (x * y) := by
  funext i
  apply Subtype.ext
  change algebraMap ℤ_[p] ℚ_[p] _ = _
  rw [RingHom.map_mulVec, σ_map]
  exact congrFun (Algebra.leftMulMatrix_mulVec_repr C.b x y) i

theorem continuous_v (i : C.I) : Continuous (fun x => C.v x i) := by
  have := LocalFld.finiteDimensional ℚ_[p] K
  exact (continuous_apply i |>.comp
    (C.b.equivFun.continuous_of_finiteDimensional.comp continuous_subtype_val)).subtype_mk _

theorem continuous_σ (i j : C.I) : Continuous (fun x => C.σ x i j) :=
  (C.continuous_v i).comp (continuous_id.mul continuous_const)

/-- Entrywise first-digit congruence. -/
theorem σ_close {x y : integers K} (h : (p : integers K) ∣ x - y) (i j : C.I) :
    (p : ℤ_[p]) ∣ C.σ x i j - C.σ y i j := by
  obtain ⟨w, hw⟩ := h
  rw [← Matrix.sub_apply, ← map_sub, hw, ← nsmul_eq_mul, map_nsmul, Matrix.smul_apply,
    nsmul_eq_mul]
  exact dvd_mul_right ..

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Integral block matrix by restriction of scalars. -/
def blocks : Matrix n n (integers K) →+* Matrix (n × C.I) (n × C.I) ℤ_[p] :=
  (compRingEquiv _ _ _).toRingHom.comp C.σ.mapMatrix

theorem blocks_apply (A : Matrix n n (integers K)) (x y : n × C.I) :
    C.blocks A x y = C.σ (A x.1 y.1) x.2 y.2 := rfl

/-- Flatten coordinates. -/
def mesh : (n → K) ≃ₗ[ℚ_[p]] (n × C.I → ℚ_[p]) :=
  (LinearEquiv.piCongrRight fun _ => C.b.equivFun).trans
    { __ := (Equiv.curry _ _ _).symm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem mesh_mulVec (A : Matrix n n (integers K)) (v : n → K) :
    C.mesh (A.map (integers K).subtype *ᵥ v) =
      (C.blocks A).map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ C.mesh v := by
  funext x
  change C.b.equivFun (∑ i, (A x.1 i : K) * v i) x.2 = _
  rw [map_sum, Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ((C.σ (A x.1 i)).map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ C.b.equivFun (v i)) x.2
  rw [σ_map]
  exact (congrFun (Algebra.leftMulMatrix_mulVec_repr C.b (A x.1 i) (v i)) x.2).symm

end Crate

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
