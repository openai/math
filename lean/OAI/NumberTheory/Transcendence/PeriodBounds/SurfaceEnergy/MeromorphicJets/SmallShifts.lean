module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DiskPositions
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Tau
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Shifts at tiny displacements

The `skew_tail` estimate adapts OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy
(`shift_error`), to arbitrary parity and jet lengths ≤ half truncation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {κ : Type} {P : κ → Port S} {s : Seed S κ} {i j : κ}

open MatrixApprox
variable {m n : ℕ}

lemma skew_cost (m n : ℕ) (z : ℂ) :
    MatSmall (‖z‖*n) (translateMat m n z) := by
  intro i j
  rw [translateMat_apply,norm_mul,norm_pow,Complex.norm_natCast]
  by_cases h : i.val ≤ j.val
  · calc
      _ ≤ (1 + ‖z‖)^j.val := by
        rw [add_pow]
        simpa [mul_comm] using Finset.single_le_sum
          (f := fun k => 1^k * ‖z‖^(j.val-k) * ↑(j.val.choose k))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      _ ≤ _ := by
        rw [mul_comm, Real.exp_nat_mul]
        exact (pow_le_pow_right₀ (by simp) j.isLt.le).trans
          (pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (Real.add_one_le_exp _)) _)
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    positivity

lemma skew_tail {f : ℂ → ℂ} {b K : ℝ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ w ∈ sphere (0 : ℂ) 1, ‖f w‖ ≤ exp b)
    (hm : 2*m ≤ n) (hK : 0 ≤ K) (hz : ‖z‖ ≤ exp (-2*K-4)) (i : Fin m) :
    ‖PowerSeries.coeff i.val (taylorSeries z f) -
      ∑ j, translateMat m n z i j * PowerSeries.coeff j.val (taylorSeries 0 f)‖ ≤
        exp (b-K*n) * 2 := by
  have eq (x : ℂ) (j : ℕ) :
      PowerSeries.coeff j (taylorSeries x f) = tcoeff f x j := by
    rw [coeff_taylorSeries,tcoeff,smul_eq_mul,div_eq_inv_mul]
  have hmz : z ∈ ball 0 1 := by
    simpa using hz.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' n).mpr (hasSum_tcoeff_shift hf.1 hmz i)
  rw [sub_zero, ← Fin.sum_univ_eq_sum_range] at hs
  simp only [eq,translateMat_apply]
  have hg : HasSum (fun j => (1/2 : ℝ)^j) 2 := by
    convert! hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  refine hs.norm_le_of_bounded (hg.mul_left _) fun j => ?_
  have hc : ‖tcoeff f 0 (j+n)‖ ≤ exp b := by
    simpa using norm_tcoeff_le zero_lt_one hf hb (j+n)
  rw [norm_smul,norm_mul,norm_pow]
  refine le_trans (mul_le_mul (mul_le_mul (norm_natCast_choose_le ..)
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity))
    hc (by positivity) (by positivity)) ?_
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  calc
    _ ≤ exp (b-K*n) * exp (-1)^j := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,Nat.cast_add]
      have : (j:ℝ) + n ≤ 2 * ↑(j+n-i.val) := by exact_mod_cast (by omega)
      nlinarith only [this,hK,Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) n]
    _ ≤ _ := by gcongr

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
