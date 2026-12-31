module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Period
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Estimating periods on the circle

An interpolating period is a Frobenius eigenvector vanishing in two
directions. This forces it to be close to a rational multiple of a power of t on the circle.
The scalar input here is the fundamental exact sequence, upgraded to a
norm estimate by open mapping.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]

variable [Theory]

local notation "s" => t p (Cp p) Region.unit

namespace Estimate

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Frame

variable (p)

def eig (w : ℕ) : Submodule ℚ_[p] (Plus p) where
  carrier := {x | B.frob p _ x = p^w * x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hx, hy, mul_add]
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hx, mul_smul_comm]

def space (w : ℕ) : Submodule ℚ_[p] (Circle p) :=
  (eig p w).map circle.toLinearMap

variable {p} {w : ℕ}

lemma converge {x : ℕ → Plus p} (hx : ∀ n, x n ∈ eig p w)
    (h : Tendsto (fun n => circle (x n)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => B.gauss 1 (x n)) atTop (𝓝 0) := by
    have := tendsto_zero_iff_norm_tendsto_zero.mp h
    simpa only [B.norm_unit, circle, B.gauss_res (Region.mem_unit.mpr rfl)] using this
  rw [B.tendsto_zero_iff]
  intro r hr
  change 0 < r at hr
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1/r) (FF.one_lt_p p)
  rw [div_lt_iff₀' hr] at hk
  induction k generalizing r with
  | zero =>
    rw [pow_zero, mul_one] at hk
    exact squeeze_zero (fun _ => B.gauss_nonneg ..)
      (fun _ => B.gauss_antitone _ trivial (Region.mem_allPlus.mpr zero_lt_one) hr hk.le) h1
  | succ k ih =>
    rw [pow_succ', ← mul_assoc] at hk
    have ht := (ih _ (mul_pos hr (FF.p_pos p)) hk).const_mul ((p : ℝ) ^ w)
    rw [mul_zero] at ht
    refine ht.congr (fun n => ?_)
    have eq : B.frob p _ (x n) = p ^ w * x n := hx n
    have he : B.gauss r (B.frob p _ (x n)) = B.gauss (r * p) (x n) := by
      rw [B.frob_apply, B.gauss_phi (Region.mem_allPlus.mpr hr), zpow_one]
    rw [← he, eq, B.gauss_pow_p_mul, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (FF.p_pos p).ne', one_pow, one_mul]

lemma closed : IsClosed (space p w : Set (Circle p)) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  choose z hz e using hx
  change ∀ n, circle (z n) = x n at e
  have hd : CauchySeq z := by
    apply NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    refine converge (fun _ => (eig p w).sub_mem (hz _) (hz _)) ?_
    simpa only [map_sub, e, Function.comp_def, sub_self] using
      (hy.comp (tendsto_add_atTop_nat 1)).sub hy
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hd
  have hc : IsClosed (eig p w : Set (Plus p)) :=
    isClosed_eq B.continuous_frob (continuous_const.mul continuous_id)
  refine ⟨u, hc.mem_of_tendsto hu (.of_forall hz), ?_⟩
  exact tendsto_nhds_unique
    (((show Continuous circle from B.continuous_res).tendsto _).comp hu)
    (hy.congr (fun n => (e n).symm))

public theorem fundamental [Theta] [TLaws] [ScalarTheory] (p : ℕ) [Fact p.Prime] (w : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : Plus p, B.frob p _ x = p ^ w * x →
      ∀ y, t p (Cp p) .unit ^ w ∣ circle x - y →
      ∃ a : ℚ_[p], ‖circle x - a • t p (Cp p) .unit ^ w‖ ≤ C * ‖y‖ := by
  let t₀ := t p (Cp p) .unit ^ w
  let f : space p w × Circle p →L[ℚ_[p]] Circle p := {
    toFun z := z.1 + t₀ * z.2
    map_add' z v := by
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add]
      abel
    map_smul' r z := by simp
    cont := (continuous_subtype_val.comp continuous_fst).add
      (continuous_const.mul continuous_snd)
  }
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, z, hz⟩ := interpolate w y
    exact ⟨(⟨circle x, x, hx, rfl⟩, z), eq_add_of_sub_eq' hz |>.symm⟩
  let : CompleteSpace (space p w) := closed.completeSpace_coe
  obtain ⟨C, hC, h⟩ := f.exists_preimage_norm_le hs
  refine ⟨C, hC, fun x hx y hy => ?_⟩
  obtain ⟨⟨⟨_, z, hz, rfl⟩, u⟩, rfl, hm⟩ := h y
  change t₀ ∣ circle x - (circle z + t₀ * u) at hy
  have hd : t₀ ∣ circle (x-z) := by
    rw [← sub_sub] at hy
    rw [map_sub]
    simpa using dvd_add hy (dvd_mul_right t₀ u)
  obtain ⟨a, ha⟩ := interpolate_ker w (x-z) ((eig p w).sub_mem hx hz) hd
  refine ⟨a, ?_⟩
  have e : circle x - circle z = a • t p (Cp p) .unit ^ w := by
    rw [← map_sub, ha, map_smul, map_pow, circle, res_t]
  rw [← e, sub_sub_cancel]
  exact (le_max_left ..).trans hm

lemma pow_diff (a b : Circle p) {C : ℝ} (hC : 1 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (n : ℕ) :
    ‖a^n - b^n‖ ≤ C^n * ‖a-b‖ := by
  have hc := zero_le_one.trans hC
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ,
      show a^n*a - b^n*b = (a^n - b^n) * a + b^n * (a-b) by ring]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, mul_right_comm (C^n)]
      exact mul_le_mul ih ha (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hb n).trans
        (le_mul_of_one_le_right (by positivity) hC)) (norm_nonneg _)

variable [Theta] [TLaws]

lemma horizontal (a : Circle p) {C : ℝ} (hC : 1 ≤ C) (ha : ‖a‖ ≤ C) (n : ℕ) :
    ∃ x, s^n ∣ a^n - x ∧ ‖x‖ ≤ C^n * ‖theta p _ a‖ := by
  obtain ⟨z, e, hn⟩ := Twist.theta_strict (theta p _ a)
  have hd : s ∣ a-z := (theta_eq_zero_iff _).mp (by rw [map_sub, e, sub_self])
  have hz : ‖a-z‖ ≤ C := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha ?_)
    rw [norm_neg, hn]
    exact (norm_theta_le _).trans ha
  refine ⟨a^n - (a-z)^n, by simpa using pow_dvd_pow_of_dvd hd n, ?_⟩
  simpa only [sub_sub_cancel, hn] using pow_diff a (a-z) hC ha hz n

variable {Y : Type} [Nonempty Y] {S : Family p Y} {u : S.Path}

lemma joint {f : Y → Circle p} (hf : S.Joint u.param w f) :
    ∃ C ≥ (0 : ℝ), ∀ y, ∃ x, s^w ∣ f y - x ∧ ‖x‖ ≤ C * ‖theta p _ (u.param y)‖ := by
  induction w generalizing f with
  | zero => exact ⟨0, le_rfl, fun _ => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, h⟩ := hf.step
    obtain ⟨A, hA, h₁⟩ := ha.bound
    obtain ⟨B, hB, h₂⟩ := ih hb
    obtain ⟨R, hR, h₃⟩ := u.good_param.bound
    let C := max 1 R ^ (n+1)
    have hC : 0 ≤ C := by unfold C; positivity
    refine ⟨C * A + ‖s‖ * B, by positivity, fun y => ?_⟩
    obtain ⟨x, hx, nx⟩ := horizontal (u.param y) (le_max_left 1 R)
      ((h₃ y).trans (le_max_right ..)) (n+1)
    obtain ⟨z, hz, nz⟩ := h₂ y
    refine ⟨x * a y + s * z, ?_, ?_⟩
    · rw [h, add_sub_add_comm, ← sub_mul, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_left hx _) (by rw [pow_succ']; exact mul_dvd_mul_left _ hz)
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_right_comm C, mul_assoc ‖s‖]
    exact add_le_add
      (mul_le_mul nx (h₁ y) (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left nz (norm_nonneg _))

public lemma apply [ScalarTheory] {f : Y → Plus p} (hf : u.IsPeriod w f) :
    ∃ C ≥ (0 : ℝ), ∀ y, (u.g y).width < pExpRadius p →
      ∃ a : ℚ_[p], ‖circle (f y) - a • s^w‖ ≤ C * (u.g y).width := by
  obtain ⟨B, hB, hb⟩ := joint hf.joint
  obtain ⟨A, hA, ha⟩ := fundamental p w
  refine ⟨A * B, by positivity, fun y hy => ?_⟩
  obtain ⟨x, hx, nx⟩ := hb y
  obtain ⟨a, h⟩ := ha (f y) (hf.eigen y) x hx
  rw [mul_assoc, ← (u.g y).norm_obs_t hy]
  exact ⟨a, h.trans (mul_le_mul_of_nonneg_left nx hA.le)⟩

end Estimate
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
