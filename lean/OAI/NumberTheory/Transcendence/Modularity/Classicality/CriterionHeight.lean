module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionWords
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Archimedean height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

section
variable {m i j : ℕ} {f g : Series}

private def Cost (m i : ℕ) (f : Series) : Prop :=
  ∀ (g : Series) (H : ℝ), 0 ≤ H →
    (∀ n ≤ m^512, ‖g.coeff n‖ ≤ H) →
    ∀ n ≤ m^512, ‖(f*g).coeff n‖ ≤ (m : ℝ)^i * H

private theorem Cost.mul (hf : Cost m i f) (hg : Cost m j g) :
    Cost m (i+j) (f*g) := by
  intro h H hH he n hn
  rw [mul_assoc, pow_add, mul_assoc]
  exact hf _ _ (by positivity) (hg _ _ hH he) _ hn

private theorem Cost.pow (hf : Cost m i f) (k : ℕ) : Cost m (i*k) (f^k) := by
  induction k with
  | zero => simp [Cost]
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul hf

private theorem Cost.bound (hf : Cost m i f) {n} (hn : n ≤ m^512) :
    ‖f.coeff n‖ ≤ (m : ℝ)^i := by
  simpa using hf 1 1 zero_le_one (by intro i _; rw [PowerSeries.coeff_one]; split <;> simp) n hn

private theorem cost_of_big {k : ℕ}
    (h : (fun n => f.coeff n) =O[atTop] fun n => (n : ℝ)^k) :
    ∀ᶠ m : ℕ in atTop, Cost m (513 + (1 + 512*k)) f := by
  obtain ⟨C,hC,h⟩ := h.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.bound
  obtain ⟨D,hD⟩ := ((Set.finite_Iio N).image (fun n => ‖f.coeff n‖)).bddAbove
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max C D))] with m hm hCD
  have mh : (1 : ℝ) ≤ m := by exact_mod_cast show 1 ≤ m by omega
  have hf (i) (hi : i ≤ m^512) : ‖f.coeff i‖ ≤ (m : ℝ) ^ (1 + 512*k) := by
    rw [pow_add, pow_one, pow_mul]
    cases lt_or_ge i N with
    | inl hi =>
      exact (hD ⟨i,hi,rfl⟩).trans ((le_of_max_le_right hCD).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ mh))))
    | inr hn =>
      refine (hN i hn).trans ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (le_of_max_le_left hCD) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hi) _) (by positivity) (by positivity)
  intro g H hH hg n hn
  rw [PowerSeries.coeff_mul, pow_add, mul_assoc]
  have hc : n + 1 ≤ m^513 := by
    rw [show 513 = 512+1 by rfl, pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ hm)
    have : 0 < m^512 := pow_pos (by omega) _
    omega
  refine (norm_sum_le_of_le _ (n := fun _ => (m : ℝ)^(1 + 512*k) * H) ?_).trans ?_
  · intro a ha
    rw [norm_mul]
    rw [Finset.mem_antidiagonal] at ha
    exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (norm_nonneg _) (by positivity)
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end

private theorem big_mod (k : ℕ) (F : ModularForm 𝒮ℒ k) :
    (fun n => (qExpansion 1 F).coeff n) =O[atTop] fun n => (n : ℝ)^k := by
  simpa [Subgroup.strictWidthInfty_SL2Z] using ModularFormClass.qExpansion_isBigO (by omega) F

private theorem big_e :
    (fun n => qe.coeff n) =O[atTop] fun n => (n : ℝ)^2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨24, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [coeff_qe, ite_eq_right hn.ne', norm_mul, norm_neg, Complex.norm_natCast,
    Real.norm_of_nonneg (by positivity)]
  rw [Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n) (by positivity)

private theorem Cost.mono {m i j : ℕ} {f : Series} (hf : Cost m i f)
    (hm : (1 : ℝ) ≤ m) (h : i ≤ j) : Cost m j f :=
  fun _ _ hH hg _ hn => (hf _ _ hH hg _ hn).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm h) hH)

theorem arch_bound (B : ℕ) {f : Series}
    (growth : (fun n => f.coeff n) =o[atTop] fun n => (n : ℝ)) :
    ∃ K : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : Word, w.deg ≤ 8*m^19 →
      ∀ x ≤ m^513, ∀ n ≤ m^512,
        ‖(w.tag B (qd^B * f) x).coeff n‖ ≤ (m : ℝ) ^ (K*m^19) := by
  let C := 7000 * B + 7000
  refine ⟨(513 * (12+12*B) + C)*8, ?_⟩
  have big : (fun n => f.coeff n) =O[atTop] fun n => (n : ℝ)^1 := by simpa using growth.isBigO
  filter_upwards [eventually_ge_atTop 1, cost_of_big big, cost_of_big big_e,
    cost_of_big (f := qa) (big_mod 4 E₄),
    cost_of_big (f := qd) (big_mod 12 (CuspForm.discriminant : ModularForm 𝒮ℒ 12))]
    with m hm hf he ha hd w hw x hx n hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : Cost m (C * w.deg) (w.val (qd^B * f)) := by
    rw [Word.deg, mul_add, mul_add, mul_add]
    refine (((Cost.pow (he.mono hm' (by omega)) _).mul
      ((ha.mono hm' (by omega)).pow _)).mul ((hd.mono hm' (by omega)).pow _)).mul (Cost.pow ?_ _)
    exact ((hd.mono hm' (by decide)).pow _).mul (hf.mono hm' (by decide))
  rw [Word.tag, flag, map_smul, smul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have hx' : (x : ℝ) ≤ (m : ℝ)^513 := by exact_mod_cast hx
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hx' _) (hc.bound hn)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ hm'
  rw [mul_assoc _ 8]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hw)
  rw [add_mul (513 * _), mul_assoc]
  gcongr
  exact w.wt_le B

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
