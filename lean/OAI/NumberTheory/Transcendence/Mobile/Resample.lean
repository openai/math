module

public import OAI.NumberTheory.Transcendence.Shared.Grid.Mv
import OAI.NumberTheory.Transcendence.Compiler.Samples

/-!
# Cartesian resampling as a restriction

The diagonal family evaluating polynomials at grid points. Lagrange
interpolation gives a simultaneous two-sided restriction from one such
family to another, when the source grid has room for the target
interpolation degrees plus the input degree (per axis).

Used in amplifying the grid signal despite low-rank errors: left and right
multiplication does not inflate rank. The norm cost can be large, but
logarithmically it depends only linearly on bit-separation of nodes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix Grid MatrixApprox MvPolynomial

variable {B : Type} [Fintype B]
variable {D d : ℕ} {h : ℝ}
variable {x : B → Fin D → ℂ} {y : B → Fin d → ℂ}

/-- Reconstruct from `x` and sample on `y`. -/
private def kernel (x : B → Fin D → ℂ) (y : B → Fin d → ℂ) :
    Matrix (B → Fin d) (B → Fin D) ℂ :=
  .of fun i j => eval (fun b => y b (i b)) (mvL x j)

private lemma equation [DecidableEq B]
    (hx : ∀ b, Function.Injective (x b)) (hy : ∀ b, Function.Injective (y b))
    (f : MvPolynomial B ℂ) (hf : f.totalDegree + d ≤ D) (i j : B → Fin d) :
    ∑ t : B → Fin D, kernel x y i t * eval (fun b => x b (t b)) f * kernel y x t j
      = if i = j then eval (fun b => y b (i b)) f else 0 := by
  have deg (b : B) : degreeOf b (f * mvL y j) < Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    apply (degreeOf_mul_le ..).trans_lt
    refine lt_of_lt_of_le ?_ hf
    apply add_lt_add_of_le_of_lt (degreeOf_le_totalDegree ..)
    simpa only [Fintype.card_fin] using degreeOf_mvL y j b
  have H := eval_mvL_interp hx deg (fun b => y b (i b))
  simp only [map_mul, eval_mvL_grid _ hy, mul_ite, mul_one, mul_zero] at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro t _
  simp only [kernel, of_apply]
  ac_rfl

private lemma kernel_small {A : ℕ} (ha : 2 ≤ A) (hb : Fintype.card B ≤ A)
    (hh : 1 ≤ h) (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) (hD : D ≤ A) :
    MatSmall ((A : ℝ)^6 * h) (kernel x y) := by
  have hn : 0 ≤ h := zero_le_one.trans hh
  intro i j
  refine (norm_eval_mvL hx hn (fun b => (hy b).norm_le (i b)) j).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin]
  calc
    _ ≤ A * ((A:ℝ) * (4*h) + (A:ℝ)*h) := by
      gcongr
      · linarith only [hh]
      · omega
    _ = (A:ℝ)^2 * 5 * h := by ring
    _ ≤ (A:ℝ)^2 * (A:ℝ)^4 * h := by
      have : (5:ℝ) ≤ (A:ℝ)^4 := (show (5:ℝ) ≤ 2^4 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha) _)
      gcongr
    _ = _ := by ring

/-- Simultaneous two-sided restriction transforming grid `x` evaluations
to grid `y` evaluations for all inputs up to half degree. -/
public theorem resample [DecidableEq B]
    (hD : 2 ≤ D) (hb : Fintype.card B ≤ D) (hh : 1 ≤ h) (hd : d + d ≤ D)
    (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) :
    ∃ (L : Matrix (B → Fin d) (B → Fin D) ℂ) (R : Matrix (B → Fin D) (B → Fin d) ℂ),
      MatSmall ((D : ℝ)^6 * h) L ∧ MatSmall ((D : ℝ)^6 * h) R ∧
      ∀ f : MvPolynomial B ℂ, f.totalDegree ≤ D / 2 → ∀ i j,
        ∑ t : B → Fin D, L i t * eval (fun b => x b (t b)) f * R t j
          = if i = j then eval (fun b => y b (i b)) f else 0 := by
  refine ⟨_, _, kernel_small hD hb hh hx hy le_rfl,
    kernel_small hD hb hh hy hx (by omega), fun f hf =>
    equation (fun b => (hx b).injective) (fun b => (hy b).injective) f (by omega)⟩

end OAI.NumberTheory.Transcendence.Mobile
