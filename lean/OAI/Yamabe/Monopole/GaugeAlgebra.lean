module

public import OAI.Yamabe.Monopole.GaugeAxis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-- Coordinate Euclidean model for the Lie algebra of the gauge group. -/
def GaugeAlgebra := EuclideanSpace ℝ Axis

namespace GaugeAlgebra

instance : NormedAddCommGroup GaugeAlgebra :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ Axis))

instance : InnerProductSpace ℝ GaugeAlgebra :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ Axis))

instance : FiniteDimensional ℝ GaugeAlgebra :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ Axis))

instance : Nontrivial GaugeAlgebra := inferInstanceAs (Nontrivial (EuclideanSpace ℝ Axis))

instance : MeasurableSpace GaugeAlgebra :=
  inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ Axis))
instance : BorelSpace GaugeAlgebra :=
  inferInstanceAs (BorelSpace (EuclideanSpace ℝ Axis))

def vec : GaugeAlgebra ≃ₗᵢ[ℝ] EuclideanSpace ℝ Axis :=
  LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ Axis)

@[coe] def toFun (x : GaugeAlgebra) : Axis → ℝ := (vec x).ofLp
instance : CoeFun GaugeAlgebra (fun _ => Axis → ℝ) := ⟨toFun⟩

def ofFun (f : Axis → ℝ) : GaugeAlgebra := WithLp.toLp 2 f

@[simp] theorem ofFun_apply (f : Axis → ℝ) (a : Axis) : ofFun f a = f a := rfl
@[simp] theorem ofFun_toFun (x : GaugeAlgebra) : ofFun x = x := rfl

@[ext] theorem ext {x y : GaugeAlgebra} (h : ∀ a, x a = y a) : x = y :=
  congrArg ofFun (funext h)

@[simp] theorem vec_apply (x : GaugeAlgebra) (a : Axis) : vec x a = x a := rfl
@[simp] theorem vec_symm_apply (x : EuclideanSpace ℝ Axis) (a : Axis) :
    vec.symm x a = x a := rfl

def equivPi : GaugeAlgebra ≃L[ℝ] (Axis → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Axis → ℝ) |>.toContinuousLinearEquiv

@[simp] theorem equivPi_apply (x : GaugeAlgebra) : equivPi x = (x : Axis → ℝ) := rfl
@[simp] theorem equivPi_symm_apply (x : Axis → ℝ) : equivPi.symm x = ofFun x := rfl

def coord (a : Axis) : GaugeAlgebra →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Axis => ℝ) a

@[simp] theorem coord_apply (a : Axis) (x : GaugeAlgebra) : coord a x = x a := rfl

@[simp] theorem zero_apply (a : Axis) : (0 : GaugeAlgebra) a = 0 := rfl
@[simp] theorem add_apply (x y : GaugeAlgebra) (a : Axis) : (x + y) a = x a + y a := rfl
@[simp] theorem neg_apply (x : GaugeAlgebra) (a : Axis) : (-x) a = - x a := rfl
@[simp] theorem sub_apply (x y : GaugeAlgebra) (a : Axis) : (x - y) a = x a - y a := rfl
@[simp] theorem smul_apply (r : ℝ) (x : GaugeAlgebra) (a : Axis) : (r • x) a = r * x a := rfl
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (x : ι → GaugeAlgebra) (a : Axis) :
    (∑ i ∈ s, x i) a = ∑ i ∈ s, x i a := map_sum (coord a) x s

open scoped RealInnerProductSpace

theorem inner_eq (x y : GaugeAlgebra) : ⟪x, y⟫ = ∑ a, x a * y a := by
  rw [← vec.inner_map_map, PiLp.inner_apply]
  simp [mul_comm]

def basis : OrthonormalBasis Axis ℝ GaugeAlgebra :=
  EuclideanSpace.basisFun Axis ℝ

@[simp] theorem basis_repr : basis.repr = vec := rfl

@[simp] theorem inner_basis_left (a : Axis) (x : GaugeAlgebra) : ⟪basis a, x⟫ = x a :=
  (basis.repr_apply_apply x a).symm
@[simp] theorem inner_basis_right (a : Axis) (x : GaugeAlgebra) : ⟪x, basis a⟫ = x a := by
  rw [real_inner_comm, inner_basis_left]
@[simp] theorem basis_apply (a b : Axis) : basis a b = if b = a then 1 else 0 := by
  rw [← inner_basis_left]
  exact orthonormal_iff_ite.mp basis.orthonormal b a

theorem finrank : Module.finrank ℝ GaugeAlgebra = 10 := by
  rw [Module.finrank_eq_card_basis basis.toBasis]
  simp [Axis]

/-- Projection to one gauge node. -/
def node (i : Node) : GaugeAlgebra →L[ℝ] GaugeAlgebra :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ofFun (fun a => if Axis.node a = i then x a else 0)
    map_add' := by
      intro x y; ext a; simp; split <;> simp_all
    map_smul' := by
      intro r x; ext a; simp
  }

@[simp] theorem node_apply (i : Node) (x : GaugeAlgebra) (a : Axis) :
    node i x a = if Axis.node a = i then x a else 0 := rfl

@[simp] theorem node_node (i j : Node) (x : GaugeAlgebra) :
    node i (node j x) = if i = j then node i x else 0 := by
  split
  · subst j
    ext a
    by_cases h : Axis.node a = i <;> simp [h]
  · rename_i hij
    ext a
    simp
    grind

theorem node_basis (i : Node) (a : Axis) :
    node i (basis a) = if Axis.node a = i then basis a else 0 := by
  ext b
  by_cases h : b = a
  · subst b; split <;> simp_all
  · split <;> simp [h]

theorem inner_node (i : Node) (x y : GaugeAlgebra) :
    ⟪node i x, y⟫ = ⟪x, node i y⟫ := by
  rw [inner_eq, inner_eq]
  exact Finset.sum_congr rfl (fun a _ => by
    rw [node_apply, node_apply]; split <;> simp)

theorem sum_node (x : GaugeAlgebra) : ∑ i, node i x = x := by
  ext a
  rcases a with a | ⟨⟩ <;> simp

theorem inner_nodes (x y : GaugeAlgebra) :
    ∑ i, ⟪node i x, node i y⟫ = ⟪x, y⟫ := by
  simp only [inner_node, node_node, ↓reduceIte]
  rw [← inner_sum, sum_node]

theorem norm_sq_nodes (x : GaugeAlgebra) : ∑ i, ‖node i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_nodes x x

theorem norm_node_le (i : Node) (x : GaugeAlgebra) : ‖node i x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← norm_sq_nodes x]
  exact Finset.single_le_sum (f := fun j => ‖node j x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def last : GaugeAlgebra →L[ℝ] ℝ := coord (.inr ())
theorem last_def (x : GaugeAlgebra) : last x = x (.inr ()) := rfl

def circle : ℝ →L[ℝ] GaugeAlgebra :=
  ContinuousLinearMap.toSpanSingleton ℝ (basis (.inr ()))

theorem circle_def (r : ℝ) : circle r = r • basis (.inr ()) := rfl

@[simp] theorem circle_inr (r : ℝ) (u : Unit) : circle r (.inr u) = r := by
  cases u; simp [circle_def]
@[simp] theorem circle_inl (r : ℝ) (p : Fin 3 × Fin 3) : circle r (.inl p) = 0 := by
  simp [circle_def]
@[simp] theorem last_circle (r : ℝ) : last (circle r) = r := circle_inr _ _

theorem circle_last (x : GaugeAlgebra) : circle (last x) = node none x := by
  ext a; rcases a with a | ⟨⟩ <;> simp [last_def]

@[simp] theorem inner_circle_left (r : ℝ) (x : GaugeAlgebra) :
    ⟪circle r, x⟫ = r * last x := by
  rw [circle_def, real_inner_smul_left, inner_basis_left, last_def]

@[simp] theorem inner_circle_right (r : ℝ) (x : GaugeAlgebra) :
    ⟪x, circle r⟫ = last x * r := by
  rw [real_inner_comm, inner_circle_left, mul_comm]

@[simp] theorem norm_circle (r : ℝ) : ‖circle r‖ = ‖r‖ := by
  rw [circle_def, norm_smul, basis.orthonormal.norm_eq_one, mul_one]

@[simp] theorem last_node (i : Node) (x : GaugeAlgebra) :
    last (node i x) = if i = none then last x else 0 := by
  cases i <;> simp [last_def]

@[simp] theorem node_circle (i : Node) (r : ℝ) :
    node i (circle r) = if i = none then circle r else 0 := by
  ext a; cases i <;> rcases a with a | ⟨⟩ <;> simp

end GaugeAlgebra

end Yamabe.Monopole

end

end

end OAI
