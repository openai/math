module

import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local unitary completion

A unitary matrix near the identity can realize small entries prescribed strictly below the block
diagonal. Exponentiating a skew-Hermitian perturbation gives a spectral decomposition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "Mat" => Matrix α α ℂ

@[expose]
def Phase (S : Mat) : Prop :=
  ∃ (P : unitary Mat) (u : α → Circle),
    S = P.val * diagonal (fun j => (u j : ℂ)) * star P.val

private theorem phase_exp_H {H : Mat} (h : H.IsHermitian) :
    Phase (NormedSpace.exp (Complex.I • H)) := by
  obtain ⟨P,d,e⟩ : ∃ (P : unitary Mat) (d : α → ℝ),
      H = P.val * diagonal (fun j => (d j : ℂ)) * star P.val :=
    ⟨h.eigenvectorUnitary, h.eigenvalues, h.spectral_theorem⟩
  refine ⟨P, fun j => Circle.exp (d j), ?_⟩
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  refine (NormedSpace.exp_units_conj (Unitary.toUnits P) _).trans ?_
  have he : NormedSpace.exp (Complex.I • (fun j => (d j : ℂ))) =
      fun j => (Circle.exp (d j) : ℂ) := by
    funext j
    simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, mul_comm]
  exact congrArg (fun w => P.val * w * star P.val)
    ((Matrix.exp_diagonal _).trans (congrArg _ he))

variable {D : Type*} [LinearOrder D] (deg : α → D)

private def low (A : Mat) : Mat :=
  Matrix.of fun i j => if deg j < deg i then A i j else 0

private def skew : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => low deg A - (low deg A)ᴴ
    map_add' := by
      intro A B
      have e : low deg (A+B) = low deg A + low deg B := by
        ext; simp only [low, of_apply, Matrix.add_apply]; split <;> simp
      rw [e, conjTranspose_add]; abel
    map_smul' := by
      intro t A
      have e : low deg (t • A) = t • low deg A := by
        ext; simp only [low, of_apply, Matrix.smul_apply]; split <;> simp
      simp [e, smul_sub]
  }

private theorem phase_skew (A : Mat) : Phase (NormedSpace.exp (skew deg A)) := by
  have h : (-Complex.I • skew deg A).IsHermitian := by
    change IsHermitian (-Complex.I • (low deg A - (low deg A)ᴴ))
    simp [IsHermitian, smul_sub, add_comm]
  simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using phase_exp_H h

/-- Local unitary completion strictly below a block diagonal. -/
theorem completion :
    ∀ᶠ A : Mat in 𝓝 0, ∃ S : Mat,
      ‖S - 1‖ ≤ 1 ∧ Phase S ∧ ∀ i j, deg j < deg i → S i j = A i j := by
  let e (X : Mat) := NormedSpace.exp (skew deg X)
  let f (X : Mat) := e X - 1 - skew deg X + X
  have he : HasStrictFDerivAt e (skew deg) 0 := by
    have h : HasStrictFDerivAt NormedSpace.exp (1 : Mat →L[ℝ] Mat) (skew deg 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact h.comp 0 (skew deg).hasStrictFDerivAt
  have hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ _) 0 := by
    have h := ((he.sub_const 1).sub (skew deg).hasStrictFDerivAt).add (hasStrictFDerivAt_id _)
    erw [sub_self, zero_add] at h
    exact h
  have e0 : e 0 = 1 := by simp [e]
  have f0 : f 0 = 0 := by simp [f,e0]
  have hmap : Filter.map f (𝓝 0) = 𝓝 0 := by
    exact (hf.map_nhds_eq_of_surj (by simp)).trans (congrArg _ f0)
  have hb : ∀ᶠ X in 𝓝 0, ‖e X - 1‖ ≤ 1 :=
    (he.continuousAt.sub continuousAt_const).norm.tendsto.eventually
      (ge_mem_nhds (by simp [e0]))
  rw [← hmap, eventually_map]
  filter_upwards [hb] with X hX
  refine ⟨e X, hX, phase_skew deg X, fun i j h => ?_⟩
  have v : skew deg X i j = X i j := by
    change (low deg X - (low deg X)ᴴ) i j = _
    simp [low, h, h.not_gt]
  simp [f, v, ne_of_apply_ne deg h.ne']
