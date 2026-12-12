module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits

import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RComparison
import Mathlib.Analysis.Matrix.PosDef

/-!
# Hodge length estimates for nilpotent orbits

A coordinate Cauchy–Schwarz bound converts small Hodge length into
coordinate decay. Arbitrarily high polynomial decay persists after applying
the exponential of the nilpotent monodromy logarithm.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Asymptotics Filter MumfordTate.Spec
open NormedSpace (exp)
open Complex (I)
open scoped Topology Matrix.Norms.Operator ComplexOrder


variable {n : Type} [DecidableEq n] [Fintype n]
    {B : Pairing n} {N : Mat n} {F : Fil n}

/-! ## Very small errors remain small under untwisting -/

omit [DecidableEq n] in
lemma norm_pairing_sq_le {M : Mat n} (h : M.PosSemidef) (x y : n → ℂ) :
    ‖star x ⬝ᵥ M *ᵥ y‖ ^ 2 ≤ ‖star x ⬝ᵥ M *ᵥ x‖ * ‖star y ⬝ᵥ M *ᵥ y‖ := by
  let := M.toSeminormedAddCommGroup h
  let := M.toInnerProductSpace h
  have e (x y) : star x ⬝ᵥ M *ᵥ y = inner ℂ x y := dotProduct_comm ..
  rw [e, e, e, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) _

lemma norm_polarization_sq_le (hp : B.Positive F) (x y : n → ℂ) :
    ‖star x ⬝ᵥ B.Q *ᵥ y‖ ^ 2 ≤ B.lengthSq F x * B.lengthSq F y := by
  have a : B.H F * B.C F = B.Q := by rw [Pairing.H, mul_assoc, hp.C_sq, mul_one]
  have v := norm_pairing_sq_le hp.posDef.posSemidef x (B.C F *ᵥ y)
  rw [mulVec_mulVec, a, adjoint_dot, mulVec_mulVec, hp.C_self] at v
  exact v

lemma exists_coord_bound (B : Pairing n) (i : n) :
    ∃ x, ∀ {F}, B.Positive F → ∀ y, ‖y i‖ ^ 2 ≤ B.lengthSq F x * B.lengthSq F y := by
  obtain ⟨x,hx⟩ := mat_surj B.isUnit (Pi.single i 1)
  refine ⟨x, fun hp y => ?_⟩
  have := norm_polarization_sq_le hp x y
  conv_lhs at this =>
    rw [← B.herm.eq, ← adjoint_dot, hx]
  simpa using this

lemma tendsto_zero_of_hodgeLength_decay {g : ℝ → Fil n} {y : ℝ → n → ℂ} {b k : ℤ}
    (hp : ∀ᶠ t in atTop, B.Positive (g t))
    (grow : ∀ x, (fun t => B.lengthSq (g t) x) =O[atTop] fun t => t ^ b)
    (h : ∀ᶠ t in atTop, B.lengthSq (g t) (y t) ≤ 2 * t ^ k)
    (j : ℕ) (hj : j+j+b+k < 0) :
    Tendsto (fun t : ℝ => (t : ℂ)^j • y t) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  obtain ⟨x,hx⟩ := exists_coord_bound B i
  obtain ⟨c,hc,bound⟩ := isBigO_iff'.mp (grow x)
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun t => Real.sqrt ((c*2) * t ^ ((j:ℤ)+j+b+k)))
  · filter_upwards [hp,h,bound,eventually_gt_atTop 0] with t hp hy hb ht
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < t ^ b)] at hb
    apply Real.le_sqrt_of_sq_le
    rw [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow]
    have step := (hx hp (y t)).trans (mul_le_mul ((le_abs_self _).trans hb) hy
      (norm_nonneg _) (by positivity))
    apply (mul_le_mul_of_nonneg_left step (sq_nonneg _)).trans
    simp only [zpow_add₀ ht.ne', zpow_natCast]; exact le_of_eq (by ring)
  · simpa using ((tendsto_zpow_atTop_zero hj).const_mul (c*2)).sqrt

lemma exists_decay_rate_for_exp {g : ℝ → Fil n} {b : ℤ}
    (hp : ∀ᶠ t in atTop, B.Positive (g t))
    (grow : ∀ x, (fun t => B.lengthSq (g t) x) =O[atTop] fun t => t ^ b)
    (nil : IsNilpotent N) :
    ∃ k : ℤ, ∀ y : ℝ → n → ℂ,
      (∀ᶠ t in atTop, B.lengthSq (g t) (y t) ≤ 2 * t ^ k) →
      Tendsto (fun t : ℝ => exp ((t : ℂ) • N) *ᵥ y t) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := nil
  have e t := Grid.exp_of_pow_zero ℂ
    (show ((t : ℂ) • N) ^ d = 0 by rw [smul_pow, hd, smul_zero])
  refine ⟨-(d+d+b), fun y hy => ?_⟩
  simp_rw [e, sum_mulVec, smul_pow, smul_mulVec]
  rw [← Finset.sum_const_zero (s := Finset.range d)]
  apply tendsto_finsetSum
  intro j hj
  rw [Finset.mem_range] at hj
  simpa [mulVec_smul] using (ODE.lim_mulVec (tendsto_const_nhds (x := N ^ j))
    (tendsto_zero_of_hodgeLength_decay hp grow hy j (by omega))).const_smul (j.factorial : ℂ)⁻¹

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
