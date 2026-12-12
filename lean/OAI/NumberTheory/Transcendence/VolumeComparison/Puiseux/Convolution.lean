module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth

/-!
# Convolution without additional slope increase

Following *p-adic Schanuel* §8. Split from `Growth` (for joint separation).
Also the sum bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Arith Real
open scoped Kronecker

variable {J K X Y Z W : Type} [Field K]

open HahnSeries

variable [Fintype J] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
variable (e : J → ℕ+) (m : J → ℤ) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) (b : ℝ) (h : J → ℝ)
    (M : Matrix X Y (Puiseux J K))

variable {e m v σ b h M}

variable {ι : Type*}

omit [Fintype X] [Fintype Y] in
private theorem map_sum' {s : Finset ι} {A : ι → Matrix X Y K} :
    (∑ i ∈ s, A i).map σ = ∑ i ∈ s, (A i).map σ := by ext; simp [Matrix.sum_apply]

theorem bulk_sum {s : Finset ι} {A : ι → Matrix X Y (Puiseux J K)}
    (ha : ∀ a ∈ s, Bulk e m v σ b h (A a)) {d : ℝ}
    (arch : v = none → s.card * exp b ≤ exp d) (fin : v ≠ none → b ≤ d) :
    Bulk e m v σ d h (∑ a ∈ s, A a) := by
  by_cases hv : v = none
  · refine Bulk.of_range fun t => ?_
    calc
      _ ≤ ∑ i ∈ t, ∑ a ∈ s, fiberCost e m v σ h (A a) i := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold fiberCost
        rw [coeffM_sum, map_sum', ← Finset.sum_mul]
        gcongr
        exact opNorm_sum_le ..
      _ ≤ _ := by
        rw [Finset.sum_comm]
        exact (Finset.sum_le_card_nsmul _ _ _ (fun a h => (ha a h).range hv t)).trans
          (by simpa only [nsmul_eq_mul] using arch hv)
  · refine Guard.bulk_nonarch (fun i => ?_) hv
    rw [coeffM_sum, map_sum']
    exact ultra_sum_op hv (exp_pos _).le fun a h =>
      ((ha a h).guard i).trans (exp_le_exp.mpr (add_le_add (fin hv) le_rfl))

open Filter

variable {X' Y' : Type} [Fintype X'] [Fintype Y']

private theorem bulk_conv {n c} {N : Matrix Z W (Puiseux J K)}
    {R : Matrix X' Y' (Puiseux J K)}
    (hm : Bulk e m v σ b h M) (hn : Bulk e n v σ c h N)
    (f : (J → ℤ) → (J → ℤ) → Matrix X' Y' (completedAt v))
    (eqn : ∀ i, ∀ᶠ s : Finset (J → ℤ) in atTop,
      (coeffM R i).map σ = ∑ j ∈ s, f j (i-j))
    (sub : ∀ i j, opNorm v (f i j) ≤
      opNorm v ((coeffM M i).map σ) * opNorm v ((coeffM N j).map σ)) :
    Bulk e (m+n) v σ (b+c) h R := by
  classical
  have D (i j : J → ℤ) :
      depth e h (i + (m+n)) = depth e h (j+m) + depth e h (i-j+n) := by
    rw [← depth_add_right]
    congr 1
    abel
  by_cases hv : v = none
  · refine Bulk.of_range fun t => ?_
    obtain ⟨s, hs⟩ := ((eventually_all_finset t).mpr (fun i _ => eqn i)).exists
    calc
      _ ≤ ∑ i ∈ t, ∑ j ∈ s, fiberCost e m v σ h M j * fiberCost e n v σ h N (i-j) := by
        refine Finset.sum_le_sum fun i hi => ?_
        unfold fiberCost
        rw [hs i hi]
        refine (mul_le_mul_of_nonneg_right (opNorm_sum_le ..) (exp_pos _).le).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (mul_le_mul_of_nonneg_right (sub ..) (exp_pos _).le).trans ?_
        rw [D i j, neg_add, exp_add, mul_mul_mul_comm]
      _ ≤ _ := by
        rw [exp_add, Finset.sum_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm.range hv s) (exp_pos c).le)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (fiberCost_nonneg ..)
        simpa only [Finset.sum_image sub_left_injective.injOn]
          using hn.range hv (t.image (· - j))
  · refine Guard.bulk_nonarch (fun i => ?_) hv
    obtain ⟨s, hs⟩ := (eqn i).exists
    rw [hs]
    refine ultra_sum_op hv (exp_pos _).le fun j _ => (sub ..).trans ?_
    rw [D i j, add_add_add_comm, exp_add]
    exact mul_le_mul (hm.guard j) (hn.guard _) (opNorm_nonneg ..) (exp_pos _).le

theorem Bulk.mul {n c} {N : Matrix Y Z (Puiseux J K)}
    (hm : Bulk e m v σ b h M) (hn : Bulk e n v σ c h N) :
    Bulk e (m+n) v σ (b+c) h (M*N) := by
  refine bulk_conv hm hn
    (fun i j => (coeffM M i).map σ * (coeffM N j).map σ)
    (fun i => ?_) (fun _ _ => opNorm_mul_le ..)
  filter_upwards [eventually_coeffM_mul M N i] with s hs
  rw [hs, map_sum']
  simp_rw [Matrix.map_mul]

theorem Bulk.kron {n c} {N : Matrix Z W (Puiseux J K)}
    (hm : Bulk e m v σ b h M) (hn : Bulk e n v σ c h N) :
    Bulk e (m+n) v σ (b+c) h (M ⊗ₖ N) := by
  refine bulk_conv hm hn
    (fun i j => (coeffM M i).map σ ⊗ₖ (coeffM N j).map σ)
    (fun i => ?_) (fun _ _ => (opNorm_kron ..).le)
  filter_upwards [eventually_coeffM_kron M N i] with s hs
  rw [hs, map_sum']
  exact Finset.sum_congr rfl fun j _ => Matrix.ext fun _ _ => map_mul σ _ _

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
