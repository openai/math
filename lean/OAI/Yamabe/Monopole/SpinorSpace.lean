module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import OAI.Yamabe.Monopole.TorusWeights
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OAI

/-!
The spinor representation has twenty complex weight coordinates.
-/

public noncomputable section

namespace Yamabe.Monopole

/-- The coefficient representation space. -/
def Spinor : Type := EuclideanSpace ℂ Weight

namespace Spinor

@[no_expose] instance : NormedAddCommGroup Spinor :=
  (inferInstance : NormedAddCommGroup (EuclideanSpace ℂ Weight))
@[no_expose] instance : InnerProductSpace ℂ Spinor :=
  (inferInstance : InnerProductSpace ℂ (EuclideanSpace ℂ Weight))

instance : InnerProductSpace ℝ Spinor := InnerProductSpace.complexToReal

instance : FiniteDimensional ℂ Spinor :=
  (inferInstance : FiniteDimensional ℂ (EuclideanSpace ℂ Weight))
instance : FiniteDimensional ℝ Spinor := Module.Finite.trans ℂ Spinor
instance : CompleteSpace Spinor := by infer_instance
instance : Nontrivial Spinor :=
  (inferInstance : Nontrivial (EuclideanSpace ℂ Weight))

instance : MeasurableSpace Spinor := borel _
instance : BorelSpace Spinor := ⟨rfl⟩

def vec : Spinor ≃ₗᵢ[ℂ] EuclideanSpace ℂ Weight :=
  LinearIsometryEquiv.refl _ _

def coeff (v : Spinor) (i : Weight) : ℂ := vec v i

instance : CoeFun Spinor (fun _ => Weight → ℂ) :=
  ⟨coeff⟩

def mk (f : Weight → ℂ) : Spinor :=
  vec.symm (WithLp.toLp 2 f)

@[simp] theorem vec_apply (v : Spinor) (i : Weight) : vec v i = v i := by rfl

@[simp] theorem mk_apply (f : Weight → ℂ) (i : Weight) : mk f i = f i := by rfl

@[ext] theorem ext {v w : Spinor} (h : ∀ i, v i = w i) : v = w := by
  apply vec.injective
  exact WithLp.ofLp_injective 2 (funext h)

@[simp] theorem mk_eta (v : Spinor) : mk v = v := by rfl

@[simp] theorem zero_apply (i : Weight) : (0 : Spinor) i = 0 := by rfl

@[simp] theorem add_apply (v w : Spinor) (i : Weight) :
    (v + w) i = v i + w i := by rfl

@[simp] theorem neg_apply (v : Spinor) (i : Weight) : (-v) i = - v i := by rfl

@[simp] theorem sub_apply (v w : Spinor) (i : Weight) :
    (v - w) i = v i - w i := by rfl

@[simp] theorem smul_apply (z : ℂ) (v : Spinor) (i : Weight) : (z • v) i = z * v i := by rfl

@[simp] theorem smul_real_apply (r : ℝ) (v : Spinor) (i : Weight) :
    (r • v) i = (r : ℂ) * v i := by rfl

/-- A coordinate functional. -/
def proj (i : Weight) : Spinor →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp vec.toLinearIsometry.toContinuousLinearMap

@[simp] theorem proj_apply (i : Weight) (v : Spinor) : proj i v = v i := by rfl

@[simp] theorem sum_apply {α : Type*} (s : Finset α) (f : α → Spinor) (i : Weight) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := map_sum (proj i) f s

open scoped ComplexConjugate

theorem inner_eq (v w : Spinor) : inner ℂ v w = ∑ i, conj (v i) * w i := by
  rw [← vec.inner_map_map, PiLp.inner_apply]
  simp only [RCLike.inner_apply', vec_apply]

theorem real_inner_eq (v w : Spinor) : inner ℝ v w = (inner ℂ v w).re := by rfl

theorem norm_sq_eq (v : Spinor) : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (vec v)

theorem finrank : Module.finrank ℂ Spinor = 20 := by
  rw [vec.toLinearEquiv.finrank_eq, finrank_euclideanSpace]
  simp [Weight]

theorem finrank_real : Module.finrank ℝ Spinor = 40 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, finrank, Complex.finrank_real_complex]

def basis : OrthonormalBasis Weight ℂ Spinor :=
  (EuclideanSpace.basisFun Weight ℂ).map vec.symm

@[simp] theorem basis_repr (v : Spinor) : basis.repr v = vec v := by rfl

@[simp] theorem basis_apply (i k : Weight) : basis i k = if i = k then 1 else 0 := by
  simp [basis, ← vec_apply, eq_comm]

end Spinor
end Yamabe.Monopole

end

end OAI
