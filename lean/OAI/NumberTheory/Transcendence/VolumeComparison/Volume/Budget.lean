module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth

/-!
# Comparison-delta

Budgets and units for comparison (*p-adic Schanuel* §8; also *Arithmetic estimates* §13, H).
At each rational place we use all embeddings of the given field
into its completed algebraic closure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Arith

structure Level where
  k : ℝ
  lam : ℝ
  R : ℝ
  k_ge : 2 ≤ k
  lam_pos : 0 < lam
  lam_le : lam ≤ 2 * (R / k)

namespace Level

variable (d : Level)

theorem k_pos : 0 < d.k := (by norm_num : (0:ℝ)<2).trans_le d.k_ge

theorem R_pos : 0 < d.R := by
  have : 0 < d.R / d.k := by linarith [d.lam_pos, d.lam_le]
  simpa using (lt_div_iff₀ d.k_pos).mp this

end Level

namespace Puiseux.GrowthBudget

open scoped BigOperators

variable {J K : Type} [Fintype J] [Field K] [NumberField K]
variable {e : J → ℕ+} (s : GrowthBudget K e)
variable (lam R : ℝ) (S : J → ℝ)
variable (v : Option Nat.Primes) (σ : K →+* completedAt v)

/-- Base error rate. Not scaled by charge ratio A. -/
def eta : ℝ :=
  lam * s.b v σ / R +
    ∑ j, (s.h v σ j + if v = none then 1 else 0) / S j

def delta : ℝ := ∑' v, 𝔼 τ, s.eta lam R S v τ

def pit : ℝ := depth e S s.m

def Good (S : J → ℝ) (A : ℝ) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : Prop :=
  ∀ j, A * s.h v σ j ≤ S j / 2

theorem eta_summable : Summable (fun v => 𝔼 τ, s.eta lam R S v τ) := by
  conv =>
    arg 1
    ext v
    unfold eta
    rw [Finset.expect_add_distrib, ← Finset.expect_div, ← Finset.mul_expect,
      Finset.expect_sum_comm]
    simp only [← Finset.expect_div]
  exact ((s.b_summable.mul_left lam).div_const _).add (summable_sum fun j _ =>
    (shift_sum (a := fun v τ => s.h v τ j) (s.h_summable j) 1).div_const (S j))

section Bounds

variable {lam R S v σ}

theorem b_le_eta (hS : 0 ≤ S) :
    lam * s.b v σ / R ≤ s.eta lam R S v σ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    div_nonneg (add_nonneg (s.h_nonneg v σ j) (by split <;> norm_num)) (hS j))

variable (hL : 0 ≤ lam) (hR : 0 ≤ R) (hS : 0 ≤ S)
include hL hR hS

theorem h_le_eta (j : J) :
    (s.h v σ j + if v = none then 1 else 0) / S j ≤ s.eta lam R S v σ :=
  (Finset.single_le_sum
    (f := fun i => (s.h v σ i + if v = none then 1 else 0) / S i)
    (fun i _ => div_nonneg (add_nonneg (s.h_nonneg v σ i) (by split <;> norm_num)) (hS i))
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left
      (div_nonneg (mul_nonneg hL (s.b_nonneg v σ)) hR))

theorem eta_nonneg : 0 ≤ s.eta lam R S v σ :=
  (div_nonneg (mul_nonneg hL (s.b_nonneg v σ)) hR).trans (s.b_le_eta hS)

theorem delta_nonneg : 0 ≤ s.delta lam R S :=
  tsum_nonneg fun _ => Finset.expect_nonneg fun _ _ => s.eta_nonneg hL hR hS

theorem eta_le_delta :
    𝔼 σ, s.eta lam R S v σ ≤ s.delta lam R S :=
  (s.eta_summable ..).le_tsum v fun _ _ =>
    Finset.expect_nonneg fun _ _ => s.eta_nonneg hL hR hS

theorem arch_inv_le_eta {τ : K →+* completedAt none} (j : J) :
    1 / S j ≤ s.eta lam R S none τ :=
  le_trans (div_le_div_of_nonneg_right (by simpa using s.h_nonneg none τ j) (hS j))
    (s.h_le_eta hL hR hS j)

theorem inv_le_delta (j : J) :
    1 / S j ≤ s.delta lam R S :=
  (Finset.le_expect Finset.univ_nonempty (fun _ _ => s.arch_inv_le_eta hL hR hS j)).trans
    (s.eta_le_delta hL hR hS)

omit hS in
theorem good_of_small (hS : ∀ j, 0 < S j)
    {A : ℝ} (hA : 0 ≤ A) (ha : A * s.eta lam R S v σ ≤ 1 / 2) : s.Good S A v σ := by
  intro j
  calc
    _ ≤ A * (s.h v σ j + if v = none then 1 else 0) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split <;> norm_num)) hA
    _ ≤ _ := by
      have z := (mul_le_mul_of_nonneg_left (s.h_le_eta hL hR (fun i => (hS i).le) j) hA).trans ha
      rw [← mul_div_assoc, div_le_iff₀ (hS j)] at z
      linarith

end Bounds

end Puiseux.GrowthBudget
end OAI.NumberTheory.Transcendence.VolumeComparison
