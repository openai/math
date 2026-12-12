module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Maxwell
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Isometries
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Dilation

/-!
# Phase invariance of the orbit average

Unitary diagonalization reduces the phase action on copies of a graded string to a rotation of
the averaging circle on each copy.
-/

public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix
open scoped Kronecker

local notation "Mat" I:max => Matrix I I ℂ

variable {d : ℕ}

section Phase

variable {α : Type} [Fintype α] [DecidableEq α]

open scoped Matrix.Norms.Operator in
theorem exp_rowBlockDiagonal {β : Type} [Fintype β] [DecidableEq β] (F : α → Mat β) :
    NormedSpace.exp (rowBlockDiagonal F) =
      rowBlockDiagonal (fun i => NormedSpace.exp (F i)) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm β α)
  exact (NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional _).symm.trans
    (congrArg e ((Matrix.exp_blockDiagonal F).trans
      (congrArg _ (funext (Pi.coe_exp F)))))

private theorem exp_string (u : α → ℂ) (z : ℂ) :
    NormedSpace.exp (z • (diagonal u ⊗ₖ stem d)) =
      rowBlockDiagonal (fun i => vine d (z * u i)) := by
  simp only [vine_exp]
  rw [← exp_rowBlockDiagonal]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.smul_apply, kroneckerMap_apply, diagonal_apply, rowBlockDiagonal_apply]
  split <;> simp [mul_assoc]

end Phase

variable (m : Microstates) [StateSpace.Facts] [Ready] [GLAction]

omit [Ready] [GLAction] in
theorem OrbitDisk.prod {α β : Type} [Finite α] [Finite β]
    {f : Circle → α → m.Pad β} {y : α → m.Pad β}
    (h : ∀ i, OrbitDisk (fun v => f v i) (y i)) :
    OrbitDisk (fun v => m.tensorRows (f v)) (m.tensorRows y) := by
  refine ⟨m.continuous_tensorRows (fun i => (h i).continuous), ?_⟩
  conv_rhs => rw [← funext (fun i => (h i).eqn)]
  exact (m.tensorRows_wCenter _ _ (fun _ => rfl)).symm

omit [StateSpace.Facts] [Ready] [GLAction] in
theorem vine_inv (d : ℕ) (z : ℂ) : InversePair (vine d z) (vine d z)⁻¹ :=
  .of_isUnit (vine_isUnit ..)

@[expose] section

/-- String orbit action. -/
def reel (d : ℕ) : IsometricOrbit (m.Pad (Fin d)) where
  act z := m.gl (vine d z)
  cont _ := continuous_iff_continuousAt.mpr fun _ =>
    m.tendsto_gl (vine_inv ..) ((vine_continuous d).tendsto _) tendsto_const_nhds
  iso _ := m.isometry_gl (vine_inv ..)
  walk _ := m.wMap_gl (vine_inv ..)
  rule z w x := by rw [vine_add, m.gl_mul (vine_inv ..) (vine_inv ..)]
  base x := by rw [vine_zero, m.gl_one]

variable {m}

/-- Parallel kinetics on α copies of the string. -/
def parallel (α : Type) [Finite α] (x : m.Pad (Fin d)) (δ : ℝ) (n : ℕ) :=
  m.tensorRows (fun _ : α => (reel m d).frame x δ n)

end

variable {m} {x : m.Pad (Fin d)} {α : Type} [Fintype α]

theorem frame_maxwell (hx : Maxwell x) (δ : ℝ) (n : ℕ) :
    Maxwell ((reel m d).frame x δ n) := by
  induction n with
  | zero => rw [IsometricOrbit.frame]; exact hx
  | succ n ih =>
    rw [IsometricOrbit.frame]
    exact Maxwell.wCenter fun _ => ih.gl (vine_inv ..)

theorem parallel_near {δ η r : ℝ} {n : ℕ}
    (h : (reel m d).Almost x r η) (hr : 0 < r) (hn : n * δ^2 ≤ r^2 / 16) :
    dist (parallel α x δ n) (m.tensorRows (fun _ => x)) ≤
      √(Fintype.card α) * (3*η) := by
  have e := congrArg Real.sqrt (m.dist_sq_power ((reel m d).frame x δ n) x α)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq dist_nonneg] at e
  exact e.le.trans (mul_le_mul_of_nonneg_left (h.slow hr hn) (by positivity))

variable [DecidableEq α]

private theorem diagonal_step (u : α → Circle) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => m.gl (NormedSpace.exp (((δ : ℂ)*v) •
        (diagonal (fun i => (u i : ℂ)) ⊗ₖ stem d))) (parallel α x δ n))
      (parallel α x δ (n+1)) := by
  apply (OrbitDisk.prod m (fun i => ((reel m d).update x δ n).rotate (u i))).congr
  intro v
  rw [exp_string, parallel, m.gl_tensorRows (fun _ => vine_inv ..)]
  simp only [mul_assoc, Circle.coe_mul]
  rfl

theorem parallel_step (hx : Maxwell x) {S : Mat α} (hs : Phase S) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => m.gl (NormedSpace.exp (((δ : ℂ)*v) • (S ⊗ₖ stem d))) (parallel α x δ n))
      (parallel α x δ (n+1)) := by
  obtain ⟨P,u,hS⟩ := hs
  have hP : InversePair P.val P.valᴴ := ⟨P.property.2,P.property.1⟩
  let J := P.val ⊗ₖ (1 : Mat (Fin d))
  have hJ : InversePair J _ := hP.kronecker .one
  have fixed (k : ℕ) : m.gl J (parallel α x δ k) = parallel α x δ k :=
    (frame_maxwell hx δ k).fixed hP
  have h := (diagonal_step (x := x) u δ n).map (m.wMap_gl hJ)
  rw [fixed] at h
  apply h.congr
  intro v
  conv_rhs => rw [← fixed n]
  rw [← m.gl_mul hJ (.of_isUnit (Matrix.isUnit_exp _)),
    ← m.gl_mul (.of_isUnit (Matrix.isUnit_exp _)) hJ, through_exp]
  unfold J
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    mul_one, one_mul, hS, mul_assoc, P.property.1, mul_one]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
