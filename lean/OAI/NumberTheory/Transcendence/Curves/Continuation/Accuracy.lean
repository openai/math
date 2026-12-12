module

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Tau
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Accuracy of scalar continuation

Our fixed schedule loses a factor two in Taylor length per step. There is an
error exponent gain at each step which makes propagation straightforward.
The estimate is uniform even in the number of steps.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}

/-- Control for analytic data around a center. -/
structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h

theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this

private theorem shift_error (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • tcoeff f x j‖ ≤
      exp (h - 500*k*n) * 2 := by
  have hy : y ∈ ball x (exp (-k)) := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' (2*n)).mpr
    (hasSum_tcoeff_shift hf.diff.differentiableOn hy i)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [translateMat_apply]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (hneg.trans_lt (by norm_num))
  have hg' : (1 - exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine le_trans (hs.norm_le_of_bounded (hg.mul_left (exp (h - 500*k*n))) ?_)
    (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le)
  intro j
  have hi := i.isLt
  have hw : ‖y - x‖ ^ (j + 2*n - i) ≤ exp (-1000*k) ^ (j+n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [norm_smul, norm_mul, norm_pow]
  refine le_trans (mul_le_mul
    (mul_le_mul (norm_natCast_choose_le ..) hw (by positivity) (Real.exp_pos _).le)
    (hf.tcoeff _) (norm_nonneg _) (by positivity)) ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have hn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  linarith

private theorem shift_step (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) {v : Fin (2*n) → E}
    (hv : ∀ j, ‖tcoeff f x j.val - v j‖ ≤ exp (h - 100*k*(2*n : ℕ)))
    (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • v j‖ ≤
      exp (h - 100*k*n) := by
  have hmat := translateMat_small n (2*n) le_rfl
    (hd.trans (Real.exp_le_exp.mpr (show -1000*k ≤ 0 by linarith)))
  rw [add_zero, one_mul] at hmat
  let f₀ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • tcoeff f x j
  let f₁ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • v j
  have hh :
      ‖∑ j, f₀ j - ∑ j, f₁ j‖ ≤
        (2*n : ℕ) * (exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ))) := by
    have hj (j) : ‖f₀ j - f₁ j‖ ≤ exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ)) := by
      dsimp only [f₀, f₁]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hmat i j) (hv j) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Finset.sum_sub_distrib]
    simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [← sub_add_sub_cancel (tcoeff f y i) (∑ j, f₀ j)]
  refine (norm_add_le ..).trans ((add_le_add (shift_error hk hf hd i) hh).trans ?_)
  push_cast
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (h - 100*k*n - 1) + exp (h - 100*k*n - 1) := by
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
      · have hn' : (2 * n : ℝ) ≤ exp (2 * n) := by
          linarith only [Real.add_one_le_exp (2 * n)]
        refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
    _ ≤ _ := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sub_add_cancel]

/-- Holomorphic continuation along a sufficiently fine chain,
with growth bound `exp h`. -/
structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)

variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}

set_option backward.isDefEq.respectTransparency false in
theorem Trail.acc_of_input (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) {v : Fin (len m t) → E}
    (hv : ∀ j, ‖tcoeff (f 0) (z 0) j.val - v j‖ ≤ exp (h - 100*k*len m t))
    (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • v j‖ ≤
      exp (h - 100*k*m) := by
  induction t generalizing z f with
  | zero =>
    change ‖tcoeff (f 0) (z 0) i -
      ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j‖ ≤ _
    simpa [Matrix.one_apply, len] using hv i
  | succ t ih =>
    have hF : Trail k h t (fun j => z (j+1)) (fun j => f (j+1)) :=
      ⟨fun j hj => hf.disk _ (by omega), fun j hj => hf.step _ (by omega),
        fun j hj => hf.germ _ (by omega)⟩
    let w := fun j => ∑ l, translateMat (len m t) (len m (t+1)) (z 1-z 0) j l • v l
    have hw (j) : ‖tcoeff (f 1) (z 1) j.val - w j‖ ≤ exp (h - 100*k*len m t) := by
      rw [← tcoeff_congr (hf.germ 0 (by omega))]
      exact shift_step hk (hf.disk 0 (by omega)) (hf.step 0 (by omega)) hv j
    simp only [tau_succ, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    exact ih hF hw

theorem Trail.acc (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • tcoeff (f 0) (z 0) j‖ ≤
      exp (h - 100*k*m) :=
  hf.acc_of_input hk m (fun _ => by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) _

omit [CompleteSpace E] in
theorem Trail.monomial (hf : Trail k h t z f) (hk : 1 ≤ k)
    (a : ℂ) (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (j : ℕ) :
    Trail k (j * (k+1) + h) t z (fun i w => (w-a)^j • f i w) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, hf.step,
    fun i hi => (hf.germ i hi).mono fun _ he => congrArg (_ • ·) he⟩
  · exact ((differentiable_id.sub_const a).pow j).diffContOnCl.smul (hf.disk i hi).diff
  intro w hw
  have hwa : ‖w - a‖ ≤ exp (k+1) := by
    rw [← sub_add_sub_cancel w (z i) a]
    rw [mem_sphere, dist_eq_norm] at hw
    refine (norm_add_le ..).trans ((add_le_add
      (hw.le.trans (Real.exp_le_exp.mpr (show -k ≤ k by linarith))) (ha i hi)).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [norm_smul, norm_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwa _) ((hf.disk i hi).bound w hw)
    (norm_nonneg _) (by positivity)

end OAI.NumberTheory.Transcendence.Curves.Continuation
