module

public import OAI.NumberTheory.Transcendence.Shared.Grid.Remez
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Polynomial curves of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix

variable {ι κ ν : Type*}

def MatDeg (d : ℕ) (F : ℝ → Matrix ι κ ℝ) : Prop :=
  ∀ i j, UniDeg d (fun t => F t i j)

variable {d e : ℕ} {f : ℝ → ℝ} {F G : ℝ → Matrix ι κ ℝ}

theorem UniDeg.continuous (hf : UniDeg d f) : Continuous f := by
  obtain ⟨p, _, rfl⟩ := hf
  exact p.differentiable.continuous

theorem MatDeg.continuous (hF : MatDeg d F) : Continuous F :=
  continuous_matrix fun i j => (hF i j).continuous

theorem MatDeg.mono (hF : MatDeg d F) (h : d ≤ e) : MatDeg e F :=
  fun i j => (hF i j).mono h

theorem MatDeg.const (A : Matrix ι κ ℝ) : MatDeg d (fun _ => A) :=
  fun _ _ => .const _

theorem MatDeg.comp (hF : MatDeg d F) (hf : UniDeg e f) :
    MatDeg (d * e) (fun t => F (f t)) := fun i j => (hF i j).comp hf

theorem MatDeg.comp_affine (hF : MatDeg d F) (hf : UniDeg 1 f) :
    MatDeg d (fun t => F (f t)) := fun i j => (hF i j).comp_affine hf

theorem MatDeg.add (hF : MatDeg d F) (hG : MatDeg d G) :
    MatDeg d (fun t => F t + G t) := fun i j => (hF i j).add (hG i j)

theorem MatDeg.const_smul (hF : MatDeg d F) (c : ℝ) :
    MatDeg d (fun t => c • F t) := fun i j => (hF i j).const_mul c

section
variable [Fintype κ]

theorem MatDeg.mul (hF : MatDeg d F) {A : ℝ → Matrix κ ν ℝ} (hA : MatDeg e A) :
    MatDeg (d + e) (fun t => F t * A t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact UniDeg.sum fun k _ => (hF i k).mul (hA k j)

theorem MatDeg.mul_const (hF : MatDeg d F) (A : Matrix κ ν ℝ) :
    MatDeg d (fun t => F t * A) :=
  hF.mul (e := 0) (.const A)

theorem MatDeg.const_mul {A : ℝ → Matrix κ ν ℝ} (hA : MatDeg d A) (M : Matrix ι κ ℝ) :
    MatDeg d (fun t => M * A t) :=
  ((MatDeg.const (d := 0) M).mul hA).mono (Nat.zero_add _).le

theorem MatDeg.mulVec (hF : MatDeg d F) (v : κ → ℝ) (i : ι) :
    UniDeg d (fun t => (F t *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact UniDeg.sum fun k _ => (hF i k).mul_const _

end

theorem exp_of_pow_zero (K : Type*) {A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [TopologicalSpace A] [IsTopologicalRing A] {x : A} (h : x ^ d = 0) :
    NormedSpace.exp x = ∑ n ∈ range d, (n.factorial : K)⁻¹ • x ^ n := by
  rw [NormedSpace.exp_eq_tsum K]
  apply tsum_eq_sum
  intro n hn
  rw [pow_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hn)) h, smul_zero]

/-- Nilpotent exponential has bounded degree. For a uniform d from nilpotence,
use `OAI.NumberTheory.Transcendence.Groups.isNilpotent_iff_pow_card` in `Groups.Structure.NilExp`. -/
theorem MatDeg.exp [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ} (hX : X ^ d = 0) :
    MatDeg d (fun t => NormedSpace.exp (t • X)) := by
  have h (t : ℝ) : (t • X) ^ d = 0 := by rw [smul_pow, hX, smul_zero]
  intro i j
  simp only [exp_of_pow_zero ℝ (h _), smul_pow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply UniDeg.sum
  intro k hk
  exact (((UniDeg.var.pow k).mul_const _).const_mul _).mono (by
    rw [one_mul]
    exact (mem_range.mp hk).le)

end OAI.NumberTheory.Transcendence.Grid
