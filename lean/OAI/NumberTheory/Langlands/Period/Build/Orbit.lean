module

public import OAI.NumberTheory.Langlands.PeriodRealization
import OAI.NumberTheory.Langlands.PeriodAux.ExtensionNA
import OAI.NumberTheory.Langlands.BdR.Filtration
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Continuous orbit tests

Use a nonarchimedean Hahn–Banach argument to choose a linear form on
BdR bounded by all scale constraints for representatives in the circle ring
modulo the first filtration step.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands

open BdR

variable [FF.Theory] [FF.Theta] [FF.TLaws] [PeriodRings] [PeriodRingModel] [PeriodRealization]
    {p : ℕ} [Fact p.Prime]

local notation "k" => ℚ_[p]
local notation "A" => FF.Bt p (Cp p) FF.Region.unit
local notation "f" => BdRPlus.ofCircle p
local notation "u" => FF.t p (Cp p) FF.Region.unit
local notation "F" => fil p 1
local notation "H" => BdRPlus.hull p

private def val (m : ℤ) : A →ₗ[k] BdR p :=
  (scale p m).comp (f).toLinearMap

private def test (m : ℤ) (x : BdR p) (r : ℝ) : Prop :=
  ∃ a : A, x - val m a ∈ F ∧ ‖u‖ ^ m * ‖a‖ ≤ r

private def bound (x : BdR p) (r : ℝ) : Prop :=
  ∃ m, test m x r

omit [FF.TLaws] in
private theorem val_shift (m : ℤ) (d : ℕ) (a : A) :
    val (m + d) a = val m (u ^ d * a) := by
  change scale p _ (f a) = scale p _ (f _)
  rw [map_mul, map_pow, BdRPlus.ofCircle_t, scale_add_nat]

omit [PeriodRings] [PeriodRingModel] [PeriodRealization] in
private theorem cost_shift (m : ℤ) (d : ℕ) (a : A) :
    ‖u‖ ^ (m + d) * ‖a‖ = ‖u‖ ^ m * ‖u ^ d * a‖ := by
  rw [norm_mul, norm_pow, zpow_add₀ (norm_ne_zero_iff.mpr FF.t_ne_zero), zpow_natCast, mul_assoc]

private theorem down {m n : ℤ} (h : m ≤ n) {x : BdR p} {r : ℝ} :
    test n x r → test m x r := by
  obtain ⟨d, rfl⟩ := Int.le.dest h
  rintro ⟨a, ha, hc⟩
  rw [val_shift] at ha
  rw [cost_shift] at hc
  exact ⟨_, ha, hc⟩

private theorem up {n : ℤ} (h : n ≤ 1) {x : BdR p} {r : ℝ}
    (hx : x ∈ fil p n) (hr : bound x r) : test n x r := by
  obtain ⟨m, hm⟩ := hr
  rcases le_total n m with he | he
  · exact down he hm
  obtain ⟨d, rfl⟩ := Int.le.dest he
  obtain ⟨a, ha, hc⟩ := hm
  have : val m a ∈ fil p (m + d) := by
    simpa using (fil p _).sub_mem hx (fil_anti p h ha)
  obtain ⟨z, hz⟩ := mem_fil.mp this
  rw [scale_add_nat] at hz
  have hd : f u ^ d ∣ f a := by
    rw [BdRPlus.ofCircle_t]
    exact ⟨z, scale_injective hz.symm⟩
  obtain ⟨b, rfl⟩ := ((H).pow_dvd_ι _ _).mp hd
  exact ⟨b, by rw [val_shift]; exact ha, by rw [cost_shift]; exact hc⟩

private theorem scalar (c : k) (r : ℝ) (h : bound (c • (1 : BdR p)) r) : ‖c‖ ≤ r := by
  obtain ⟨a, ha, hc⟩ := up zero_le_one ((fil p 0).smul_mem c one_mem_fil) h
  have he : coeff p 0 (c • (1 : BdR p) - scale p 0 (f a)) = 0 :=
    (coeff_eq_zero (fil_anti p zero_le_one ha)).mpr ha
  have h1 := coeff_t_zpow (p := p) 0
  rw [zpow_zero] at h1
  rw [map_sub, map_smul, h1, coeff_scale, BdRPlus.theta_ofCircle, sub_eq_zero] at he
  have := FF.norm_theta_le a
  rw [← he, norm_smul, norm_one, mul_one] at this
  exact this.trans (by simpa using hc)

omit [FF.TLaws] in
private theorem test_zero {x : BdR p} (hx : x ∈ F) : bound x 0 :=
  ⟨0, 0, by rwa [map_zero, sub_zero], by simp⟩

private theorem functional : ∃ L : BdR p →ₗ[k] k, L 1 = 1 ∧
    (∀ x ∈ F, L x = 0) ∧ ∀ m, Continuous (fun a => L (val m a)) := by
  refine (PeriodAux.exists_test bound (test_zero (Submodule.zero_mem _)) ?_ ?_ 1
    (scalar (p := p))).imp ?_
  · rintro c x r ⟨m, a, ha, hc⟩
    refine ⟨m, c • a, ?_, ?_⟩
    · rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha
    · rw [norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  · rintro x r y s ⟨m, hx⟩ ⟨n, hy⟩
    obtain ⟨a, ha, hc⟩ := down (min_le_left m n) hx
    obtain ⟨b, hb, hd⟩ := down (min_le_right m n) hy
    refine ⟨min m n, a-b, ?_, ?_⟩
    · rw [map_sub, sub_sub_sub_comm]
      exact Submodule.sub_mem _ ha hb
    · have hp := zpow_nonneg (norm_nonneg (u)) (min m n)
      have hs : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
        simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
      refine (mul_le_mul_of_nonneg_left hs hp).trans ?_
      rw [mul_max_of_nonneg _ _ hp]
      exact max_le_max hc hd
  · rintro L ⟨h1, hl⟩
    refine ⟨h1, fun _ hx => norm_le_zero_iff.mp (hl _ _ (test_zero hx)), fun m => ?_⟩
    exact ((L.comp (val m)).mkContinuous (‖u‖ ^ m) fun a =>
      hl _ _ ⟨m, a, by rw [sub_self]; exact Submodule.zero_mem _, le_rfl⟩).continuous

private theorem approx {x : BdR p} {m : ℤ} (hx : x ∈ fil p m) (n : ℤ) :
    ∃ a, x - val m a ∈ fil p n := by
  obtain ⟨z, rfl⟩ := mem_fil.mp hx
  let d := (n-m).toNat
  obtain ⟨a, ha⟩ := (H).approx z d
  change f u ^ d ∣ z - f a at ha
  rw [BdRPlus.ofCircle_t] at ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨a, fil_anti p (show n ≤ m + d by dsimp [d]; omega) ?_⟩
  change scale p m z - scale p m (f a) ∈ _
  rw [← map_sub, hb, ← scale_add_nat]
  exact scale_mem _ _

variable (p) in
public theorem orbit : ∃ L : BdR p →ₗ[k] k, L 1 = 1 ∧
    ∀ x y : BdR p, Continuous (fun g : Gp p => L (x * (g • y))) := by
  obtain ⟨L, h1, hl, hc⟩ := functional (p := p)
  refine ⟨L, h1, fun x y => ?_⟩
  obtain ⟨m, hx⟩ := exists_mem_fil x
  obtain ⟨n, hy⟩ := exists_mem_fil y
  obtain ⟨a, ha⟩ := approx hx (1-n)
  obtain ⟨b, hb⟩ := approx hy (1-m)
  have he (g : Gp p) : L (x * (g • y)) =
      cycloQ _ p g ^ n • L (val (m+n) (a * (g • b))) := by
    have hxm := mul_mem_fil ha (smul_mem_fil g hy)
    rw [sub_add_cancel, sub_mul] at hxm
    have hL := hl _ hxm
    rw [map_sub, sub_eq_zero] at hL
    have hva : val m a ∈ fil p m := scale_mem _ _
    have hyn := mul_mem_fil hva (smul_mem_fil g hb)
    rw [add_sub_cancel, smul_sub, mul_sub] at hyn
    have hL' := hl _ hyn
    rw [map_sub, sub_eq_zero] at hL'
    rw [hL, hL']
    change L (scale p m (f a) * (g • scale p n (f b))) = _
    rw [smul_scale, mul_smul_comm, map_smul, BdRPlus.smul_ofCircle, scale_mul, ← map_mul]
    rfl
  simp_rw [he]
  exact ((cycloQ k p).continuous.zpow₀ n (fun g => Or.inl (cycloQ_ne_zero p g))).smul
    ((hc _).comp (continuous_const.mul (continuous_id.smul continuous_const)))

end OAI.NumberTheory.Langlands.Period.Build
