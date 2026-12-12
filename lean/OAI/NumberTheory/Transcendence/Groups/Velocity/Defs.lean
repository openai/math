module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.MatrixField
public import OAI.NumberTheory.Transcendence.Shared.CDer

/-!
# Velocity of a comparison system

Given an abstract derivation of ℂ, differentiate the period matrix.
We use the left logarithmic velocity, a matrix in Betti coordinates;
also the right logarithmic velocity, in de Rham coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

def velocity : CDer →ₗ[ℂ] Matrix n n ℂ where
  toFun D := (X.P⁻¹).val * X.P.val.map D
  map_add' D E := (mul_add (X.P⁻¹).val (X.P.val.map D) (X.P.val.map E))
  map_smul' c D := mul_smul_comm c _ (X.P.val.map D)

def velocityR : CDer →ₗ[ℂ] Matrix n n ℂ where
  toFun D := X.P.val.map D * (X.P⁻¹).val
  map_add' D E := add_mul (X.P.val.map D) (X.P.val.map E) _
  map_smul' c D := smul_mul_assoc c (X.P.val.map D) _

variable (D : CDer)

theorem velocity_eq :
    X.velocity D = (X.P⁻¹).val * X.P.val.map D := rfl

theorem velocityR_eq :
    X.velocityR D = X.P.val.map D * (X.P⁻¹).val := rfl

theorem P_mul_velocity : X.P.val * X.velocity D = X.P.val.map D := by
  rw [velocity_eq, ← mul_assoc, Units.mul_inv, one_mul]

theorem velocityR_mul_P : X.velocityR D * X.P.val = X.P.val.map D := by
  rw [velocityR_eq, mul_assoc, Units.inv_mul, mul_one]

theorem dR_velocity : X.dR X (X.velocity D) = X.velocityR D := by
  rw [dR, P_mul_velocity, velocityR_eq]

theorem velocity_zero_iff :
    X.velocity D = 0 ↔ matrixField qbar X.P ≤ D.constField := by
  rw [matrixField_le_iff]
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · show X.P.val.map D i j = 0
    rw [← P_mul_velocity, h, Matrix.mul_zero]
    rfl
  · rw [velocity_eq, show X.P.val.map D = 0 from Matrix.ext h, Matrix.mul_zero]

theorem velocityR_zero_iff :
    X.velocityR D = 0 ↔ matrixField qbar X.P ≤ D.constField := by
  rw [← velocity_zero_iff]
  constructor
  · intro h
    rw [velocity_eq, ← velocityR_mul_P, h, Matrix.zero_mul, Matrix.mul_zero]
  · intro h
    rw [← dR_velocity, h, dR, Matrix.mul_zero, Matrix.zero_mul]

theorem velocity_sum :
    (X.sum Y).velocity D = fromBlocks (X.velocity D) 0 0 (Y.velocity D) := by
  rw [velocity_eq, sum_P, ← map_inv, glSum_val, glSum_val]
  simp [fromBlocks_map, fromBlocks_multiply, velocity_eq]

theorem velocityR_sum :
    (X.sum Y).velocityR D = fromBlocks (X.velocityR D) 0 0 (Y.velocityR D) := by
  rw [velocityR_eq, sum_P, ← map_inv, glSum_val, glSum_val]
  simp [fromBlocks_map, fromBlocks_multiply, velocityR_eq]

variable {ι : Type*}

theorem velocity_combine (f : (ι → ℂ) →ₗ[ℂ] ℂ) (d : ι → CDer) (i j : n) :
    X.velocity (CDer.combine f d) i j = f (fun t => X.velocity (d t) i j) := by
  simp only [velocity_eq, Matrix.mul_apply, map_apply, CDer.combine_apply]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum]
  exact congrArg f (funext fun t => Finset.sum_apply ..)

theorem velocityR_combine (f : (ι → ℂ) →ₗ[ℂ] ℂ) (d : ι → CDer) (i j : n) :
    X.velocityR (CDer.combine f d) i j = f (fun t => X.velocityR (d t) i j) := by
  simp only [velocityR_eq, Matrix.mul_apply, map_apply, CDer.combine_apply]
  simp_rw [mul_comm _ ((X.P⁻¹).val _ j), ← smul_eq_mul, ← map_smul, ← map_sum]
  exact congrArg f (funext fun t => Finset.sum_apply ..)

/-- Genericity on a class of systems over a subfield of algebraic numbers,
closed under sums. -/
structure Pred.IsGeneric (p : Pred K I) : Prop where
  alg : K ≤ qbar
  sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : RSys K I n} {Y : RSys K I m} : p X → p Y → p (X.sum Y)
  generic {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} : p X → X.Generic

end OAI.NumberTheory.Transcendence.Groups.RSys
