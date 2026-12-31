module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Via
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Star.Unitary

/-!
# Matrices on Hilbert-valued columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Via

/-- Hilbert norm columns. -/
abbrev Col (ι H : Type*) := PiLp 2 (fun _ : ι => H)


variable {ι A H K : Type*}

section Algebraic
variable [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
variable [Semiring A] [Algebra ℂ A]

/-- Apply a map coordinatewise. -/
def cols (f : H →ₗ[ℂ] K) : Col ι H →ₗ[ℂ] Col ι K where
  toFun x := WithLp.toLp 2 (fun i => f (x i))
  map_add' := fun _ _ => PiLp.ext (fun _ => map_add f _ _)
  map_smul' := fun _ _ => PiLp.ext (fun _ => map_smul f _ _)

theorem cols_apply (f : H →ₗ[ℂ] K) (x : Col ι H) (i) : cols f x i = f (x i) := rfl

variable [Fintype ι]

/-- Matrix action. -/
def mv₂ (a : A →ₐ[ℂ] Module.End ℂ H) (u : Matrix ι ι A) :
    Col ι H →ₗ[ℂ] Col ι H where
  toFun x := WithLp.toLp 2 (mv a u x.ofLp)
  map_add' x y := congrArg (WithLp.toLp 2) (map_add (mv a u) x.ofLp y.ofLp)
  map_smul' t x := congrArg (WithLp.toLp 2) (map_smul (mv a u) t x.ofLp)

variable (a : A →ₐ[ℂ] Module.End ℂ H)

theorem mv₂_apply (u : Matrix ι ι A) (x : Col ι H) (r) :
    mv₂ a u x r = ∑ c, a (u r c) (x c) := rfl

theorem mv₂_one [DecidableEq ι] (x : Col ι H) : mv₂ a 1 x = x :=
  congrArg (WithLp.toLp 2) (mv_one a x.ofLp)

theorem mv₂_mul (u v : Matrix ι ι A) (x : Col ι H) :
    mv₂ a (u*v) x = mv₂ a u (mv₂ a v x) :=
  congrArg (WithLp.toLp 2) (mv_mul a u v x.ofLp)

theorem cols_mv₂ {B : Type*} [Semiring B] [Algebra ℂ B] (b : B →ₐ[ℂ] Module.End ℂ K)
    (f : H →ₗ[ℂ] K) (g : A → B) (h : ∀ z x, f (a z x) = b (g z) (f x))
    (u : Matrix ι ι A) (x : Col ι H) :
    cols f (mv₂ a u x) = mv₂ b (u.map g) (cols f x) :=
  PiLp.ext fun r => natural a b f g h u x.ofLp r

end Algebraic

/-- Group of unitary gauges. -/
abbrev Gauge (ι A : Type*) [Semiring A] [StarRing A] [Fintype ι] [DecidableEq ι] :=
  ↥(unitary (Matrix ι ι A))

variable [Semiring A] [StarRing A] [Algebra ℂ A]

def gmap [Fintype ι] [DecidableEq ι] {B : Type*} [Semiring B] [StarRing B] [Algebra ℂ B]
    (f : A →⋆ₐ[ℂ] B) : Gauge ι A →⋆* Gauge ι B :=
  Unitary.map
    { f.toAlgHom.mapMatrix.toMonoidHom with
      map_star' := fun m => Matrix.ext fun i j => map_star f (m j i) }

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def weak : (H →L[ℂ] H) →ₐ[ℂ] Module.End ℂ H where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [CompleteSpace H] (a : A →⋆ₐ[ℂ] H →L[ℂ] H)

/-- Weaken an action to algebraic. -/
def alg := weak.comp a.toAlgHom

variable [Fintype ι]

open scoped InnerProductSpace

theorem inner_mv₂ (u : Matrix ι ι A) (x y) :
    ⟪mv₂ (alg a) u x, y⟫_ℂ = ⟪x, mv₂ (alg a) (star u) y⟫_ℂ := by
  simp only [PiLp.inner_apply, mv₂_apply, Matrix.star_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  change ⟪a _ _, _⟫_ℂ = ⟪_, a _ _⟫_ℂ
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem norm_mv₂ [DecidableEq ι] (u : Gauge ι A) (x) :
    ‖mv₂ (alg a) u.val x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mv₂, ← mv₂_mul, u.property.1, mv₂_one,
      inner_self_eq_norm_sq]

variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

omit [CompleteSpace H] in
theorem cols_bound (f : H →ₗ[ℂ] K) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (x : Col ι H) :
    ‖cols f x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (hf _) _

def isoCols (f : H →ₗᵢ[ℂ] K) : Col ι H →ₗᵢ[ℂ] Col ι K :=
  ⟨cols f.toLinearMap, fun x => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (f.norm_map _)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Via
