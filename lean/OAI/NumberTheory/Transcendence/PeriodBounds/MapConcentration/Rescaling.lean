module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.RingTheory.MvPolynomial.Tower
import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds

/-!
# Zooms

Coordinate rescaling by one scalar and translation. See also
Shared.MvPolynomial.Hasse (translate), OAI.NumberTheory.Transcendence.PeriodRelations.TinyW.Scale (affine,
private); analogous/adapted. Estimates via Shared.PolyAction.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

@[expose] public section

variable {ι E : Type} [NormedField E] (a : ι → E) (r : E)

/-- Rescale by r and translate by a. -/
def shift : MvPolynomial ι E →ₐ[E] MvPolynomial ι E :=
  bind₁ (fun i => C (a i) + C r * X i)

/-- Likewise, starting with integer coefficients. -/
def zoom : MvPolynomial ι ℤ →+* MvPolynomial ι E :=
  (shift a r).toRingHom.comp (map (algebraMap ℤ E))

theorem zoom_apply (p) :
    zoom a r p = shift a r (map (algebraMap ℤ E) p) := rfl

theorem shift_X (i : ι) : shift a r (X i) = C (a i) + C r * X i := by simp [shift]

theorem shift_C (x : E) : shift a r (C x) = C x := by simp [shift]

theorem zoom_X (i : ι) : zoom a r (X i) = C (a i) + C r * X i := by
  rw [zoom_apply, map_X, shift_X]

section
variable {G : Type} [CommRing G] [Algebra E G]

/-- Coordinate change for points. -/
def point (x : ι → G) (i : ι) : G := algebraMap E G (a i) + algebraMap E G r * x i

theorem aeval_shift (x : ι → G) (p) :
    aeval x (shift a r p) = aeval (point a r x) p := by
  unfold point
  simp [shift, aeval_bind₁]

theorem aeval_zoom (x : ι → G) (p) :
    aeval x (zoom a r p) = aeval (point a r x) p := by
  rw [zoom_apply, aeval_shift, aeval_map_algebraMap]

end

theorem deg_C_mul {R : Type} [CommSemiring R] (c : R) (p : MvPolynomial ι R) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul ..).trans (by simp)

theorem deg_shift (p) :
    (shift a r p).totalDegree ≤ p.totalDegree := by
  apply (totalDegree_bind₁_le (n := 1) ?_ p).trans (by simp)
  intro i
  exact (totalDegree_add ..).trans (max_le (by simp) ((deg_C_mul ..).trans (by simp)))

theorem deg_zoom (p) :
    (zoom a r p).totalDegree ≤ p.totalDegree :=
  (deg_shift ..).trans (OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..)

variable {a r} {p : MvPolynomial ι E} {M : ℝ} {d : ℕ}

theorem norm_cell (h : ∀ i, ‖a i‖ + ‖r‖ ≤ M) (i : ι) :
    ‖C (a i) + C r * X i‖ ≤ M := by
  refine (norm_add_le ..).trans <| (add_le_add le_rfl (norm_mul_le ..)).trans ?_
  simpa using h i

theorem norm_shift (h : ∀ i, ‖a i‖ + ‖r‖ ≤ 1) (p : MvPolynomial ι E) :
    ‖shift a r p‖ ≤ ‖p‖ := norm_bind₁_le (norm_cell h) p

theorem norm_shift_pow (hM : 1 ≤ M) (h : ∀ i, ‖a i‖ + ‖r‖ ≤ M)
    (hp : p.totalDegree ≤ d) :
    ‖shift a r p‖ ≤ ‖p‖ * M ^ d :=
  (norm_bind₁_le_pow hM (norm_cell h) p).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hp) (norm_nonneg _))

theorem norm_zoom_pow (hM : 1 ≤ M) (h : ∀ i, ‖a i‖ + ‖r‖ ≤ M)
    {q : MvPolynomial ι ℤ} (hq : q.totalDegree ≤ d) :
    ‖zoom a r q‖ ≤ ‖q‖ * M ^ d := by
  refine (norm_shift_pow hM h
    ((OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..).trans hq)).trans ?_
  refine mul_le_mul_of_nonneg_right (MvPolynomial.norm_map_le ?_ _) (by positivity)
  intro z
  simpa using norm_zsmul_le z (1 : E)

theorem norm_shift_tiny (h : ∀ i, ‖a i‖ + ‖r‖ ≤ 1) (hp : p.totalDegree ≤ d) :
    ‖shift a r p - C (eval a p)‖ ≤ ‖p‖ * d * ‖r‖ := by
  have low (i) : ‖(C (a i) : MvPolynomial ι E)‖ ≤ 1 := by
    rw [norm_C]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h i)
  have diff (i) : ‖C (a i) + C r * X i - C (a i)‖ ≤ ‖r‖ := by
    rw [add_sub_cancel_left]
    exact (norm_mul_le ..).trans (by simp)
  have e : C (eval a p) = bind₁ (fun i => C (a i) : ι → MvPolynomial ι E) p := by
    rw [← aeval_eq_eval]
    exact (aeval_algebraMap_apply (MvPolynomial ι E) a p).symm
  rw [e]
  exact (norm_bind₁_sub_le_pow le_rfl (norm_nonneg _) (norm_cell h) low diff hp).trans
    (by simp)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
