module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Denom
import OAI.NumberTheory.Langlands.Xi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Cost estimates for passive-sensor denominators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open ArithmeticGeometry.Langlands Langlands

open Langlands.Digit

lemma share_pos (w : ℕ) : 0 < share w := by unfold share; positivity

lemma sum_share (m : ℕ) : ∑ w ∈ Finset.range m, share w ≤ 1 := by
  have h := geom_sum_mul (1/2 : ℝ) m
  have h' : (0 : ℝ) ≤ (1/2)^m := by positivity
  unfold share
  rw [← Finset.sum_div]
  linarith

lemma mul_share (w : ℕ) : (w : ℝ) * share w ≤ 1 := by
  have : (w : ℝ) < 2^w := by exact_mod_cast Nat.lt_two_pow_self
  rw [share, div_pow, one_pow, div_div,
    mul_one_div, div_le_one (by positivity)]
  linarith

lemma ratio_pos (w : ℕ) : 0 < ratio w := by
  have := share_pos w
  unfold ratio
  positivity

lemma mul_ratio (w : ℕ) : (w : ℝ) * 2 * ratio w ≤ share w := by
  have := ratio_pos w
  calc
    _ ≤ (2 * ((w:ℝ)+1)) * ratio w :=
      mul_le_mul_of_nonneg_right (by linarith) this.le
    _ = _ := mul_div_cancel₀ _ (by positivity)

variable (p : ℕ) [Fact p.Prime] {T : ℝ}

lemma reserve_spec (hT : 0 < T) :
    T / 4 < reserve p T * logP p ∧ reserve p T * logP p < T / 3 := by
  let R (s : ℚ) := T / 4 < s * logP p ∧ s * logP p < T / 3
  change R _
  apply Classical.epsilon_spec
  have hp := logP_pos p
  obtain ⟨s, h, h'⟩ := exists_rat_btwn
    (show T / 4 / logP p < T / 3 / logP p from (div_lt_div_iff_of_pos_right hp).mpr (by linarith))
  exact ⟨s, (div_lt_iff₀ hp).mp h, (lt_div_iff₀ hp).mp h'⟩

lemma reserve_pos (hT : 0 < T) : (0 : ℝ) < reserve p T :=
  pos_of_mul_pos_left ((div_pos hT (by norm_num)).trans (reserve_spec p hT).1) (logP_pos p).le

lemma reserve_nonneg (hT : 0 < T) : 0 ≤ reserve p T :=
  Rat.cast_nonneg.mp (reserve_pos p hT).le

lemma move_spec (hT : 0 < T) (w : ℕ) :
    (p : ℝ)^move p T w ≤ ratio w * reserve p T ∧
    ratio w * reserve p T < (p : ℝ)^move p T w * p := by
  let S := ratio w * reserve p T
  let R (j : ℤ) := (p : ℝ)^j ≤ S ∧ S < (p : ℝ)^j * p
  change R _
  apply Classical.epsilon_spec
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : 0 < (p : ℝ) := zero_lt_one.trans hp
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow (mul_pos (ratio_pos w) (reserve_pos p hT)) hp
  rw [zpow_add_one₀ hp'.ne'] at hj'
  exact ⟨j, hj, hj'⟩

lemma cost_safe {t : ℝ} {w c : ℕ} (ht : 0 ≤ t) (hT : 0 < T)
    (hs : cost p w c * t ≤ T) :
    p * (t * (c + 3)) < reserve p T * logP p ∧
    4 * p * t < (p : ℝ)^move p T w * logP p := by
  unfold cost at hs
  rw [max_mul_of_nonneg _ _ ht, max_le_iff] at hs
  have r := (reserve_spec p hT).1
  constructor
  · linarith only [hs.1, r]
  · have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    apply lt_of_mul_lt_mul_left _ hp.le
    have h := hs.2
    rw [div_mul_eq_mul_div, div_le_iff₀ (ratio_pos w)] at h
    have h' := mul_lt_mul_of_pos_right r (ratio_pos w)
    have h'' := mul_lt_mul_of_pos_right (move_spec p hT w).2 (logP_pos p)
    linarith only [h, h', h'']

private lemma depth_one_frob (x : AinfC p) (d : ℝ) :
    Depth p ((boxPhi p 1 x).coeff 0) (p * d) ↔ Depth p (x.coeff 0) d := by
  have h : pRad p (p * d) = (pRad p d)^p := by
    rw [pRad, pRad, mul_comm, ← neg_mul, Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [boxPhi_eq, zpow_one, Witt.coeff_frob, Depth, h, norm_pow,
    pow_left_inj₀ (norm_nonneg _) (pRad_nonneg _ _) (Fact.out : p.Prime).ne_zero]
  rfl

private lemma depth_phi (x : AinfC p) (j : ℤ) (d : ℝ)
    (hx : Depth p (x.coeff 0) d) :
    Depth p ((boxPhi p j x).coeff 0) ((p : ℝ)^j * d) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction j using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    rw [add_comm, boxPhi_add_apply, zpow_add₀ hp, zpow_one, mul_assoc, depth_one_frob]
    exact ih
  | pred n ih =>
    rw [← depth_one_frob, ← boxPhi_add_apply, ← mul_assoc, ← zpow_one_add₀ hp,
      add_sub_cancel]
    exact ih

lemma depth_factor (w : ℕ) :
    Depth p (WittVector.constantCoeff (factor p T w)) (portion p T w) := by
  have hp : Depth p
      (WittVector.constantCoeff (WittVector.teichmuller p (Tilt.eps p) - 1))
      ((p : ℝ) / (p-1)) := by
    rw [map_sub, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
    exact Tilt.depth_eps_sub_one p
  have h := hp.pow w
  rw [← map_pow, WittVector.constantCoeff_apply] at h
  rw [factor, WittVector.constantCoeff_apply, portion]
  push_cast
  exact depth_phi p _ _ _ h

lemma shallow_factor (hT : 0 < T) (w : ℕ) :
    Shallow p (WittVector.constantCoeff (factor p T w)) (share w * reserve p T) := by
  apply (depth_factor p w).shallow.mono
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [portion]
  push_cast
  rw [mul_comm]
  have hp' : (p : ℝ) / (p-1) ≤ 2 := by
    rw [div_le_iff₀ (show (0 : ℝ) < p - 1 by linarith)]
    linarith
  have : (0 : ℝ) < p := by linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg w))
    (move_spec p hT w).1 (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_ratio w) (reserve_pos p hT).le

lemma depth_bracket (q : ℚ) (hq : 0 ≤ q) :
    Depth p (WittVector.constantCoeff (boxBracket p q)) q := by
  rw [boxBracket_eq, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]
  change Depth p (boxTilt p q).val _
  rw [boxTilt_val p hq]
  exact Tilt.depth_scale p q

lemma shallow_den (hT : 0 < T) (m : ℕ) :
    Shallow p (WittVector.constantCoeff (den p T m)) (T / logP p) := by
  rw [den, map_mul, map_pow, map_prod]
  have hs := (depth_bracket p _ (reserve_nonneg p hT)).shallow
  have hp := shallow_prod (s := Finset.range m) (fun w _ => shallow_factor p hT w)
  rw [← Finset.sum_mul] at hp
  apply ((hs.pow 2).mul hp).mono
  have hh := mul_le_mul_of_nonneg_right (sum_share m) (reserve_pos p hT).le
  have hr : 3 * (reserve p T : ℝ) < T / logP p := by
    rw [lt_div_iff₀ (logP_pos p)]
    linarith only [(reserve_spec p hT).2]
  push_cast
  linarith only [hh, hr]

lemma depth_den (hT : 0 < T) (m : ℕ) :
    Depth p (WittVector.constantCoeff (den p T m)) (toll p T m) := by
  have h := ((depth_bracket p _ (reserve_nonneg p hT)).pow 2).mul
    (depth_prod (s := Finset.range m) (fun w _ => depth_factor (T := T) p w))
  rw [den, map_mul, map_pow, map_prod, toll]
  push_cast at h ⊢
  exact h

lemma toll_le (hT : 0 < T) (m : ℕ) :
    toll p T m * logP p ≤ T :=
  (le_div_iff₀ (logP_pos p)).mp
    ((depth_den p hT m).shallow_iff.mp (shallow_den p hT m))

lemma toll_nonneg (hT : 0 < T) (m : ℕ) : 0 ≤ toll p T m := by
  apply Rat.cast_nonneg (K := ℝ) |>.mp
  rw [← (depth_den p hT m).deep_iff, deep_zero_iff]
  exact (WittVector.constantCoeff (den p T m)).property

lemma tilt_dvd {a b : unitBall (Tilt p (Cp p))} (h : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  change ‖b.val‖ ≤ ‖a.val‖ at h
  by_cases ha : a.val = 0
  · rw [ha, norm_zero, norm_le_zero_iff] at h
    rw [show b = 0 from Subtype.ext h]
    exact dvd_zero _
  have hb : ‖b.val / a.val‖ ≤ 1 := by rwa [norm_div, div_le_one (norm_pos_iff.mpr ha)]
  exact ⟨⟨_, hb⟩, Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

private lemma diff_teich (x : AinfC p) :
    (p : AinfC p) ∣ x - WittVector.teichmuller p (WittVector.constantCoeff x) := by
  simpa only [WittVector.constantCoeff_apply, WittVector.digit_zero_eq,
    Finset.sum_range_one, pow_zero, pow_one, mul_one] using x.dvd_sub_sum 1

/-- With precision `m`, a multiplier pays at worst `m` times its depth on
the residue layer. -/
lemma pays {x : AinfC p} {d : ℝ}
    (hx : Shallow p (WittVector.constantCoeff x) d)
    (m : ℕ) {q : ℚ} (hq : 0 ≤ q) (h : m * d ≤ q) :
    ∃ y : AinfC p, (p : AinfC p)^m ∣ boxBracket p q - x * y := by
  let b := WittVector.teichmuller p (WittVector.constantCoeff x)
  have hb : (p : AinfC p) ∣ b - x := by
    rw [dvd_sub_comm]
    exact diff_teich p x
  have hq' := (depth_bracket p q hq).deep
  rw [boxBracket_eq, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hq'
  have hb' : b^m ∣ boxBracket p q := by
    unfold b
    rw [← map_pow, boxBracket_eq]
    exact map_dvd _ (tilt_dvd p (hq'.norm_le_norm ((hx.pow m).mono h)))
  obtain ⟨t, ht⟩ := hb'
  have hg := sub_dvd_pow_sub_pow b (b-x) m
  rw [sub_sub_cancel] at hg
  obtain ⟨g, hg⟩ := hg
  refine ⟨g*t, ?_⟩
  rw [ht, ← mul_assoc, ← sub_mul, ← hg, sub_sub_cancel]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb m) t

lemma pays_back {x : AinfC p} {q : ℚ}
    (hx : Deep p (WittVector.constantCoeff x) q) (hq : 0 ≤ q) :
    ∃ y : AinfC p, (p : AinfC p) ∣ x - boxBracket p q * y := by
  have hq' := (depth_bracket p q hq).shallow
  rw [boxBracket_eq, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hq'
  have : boxBracket p q ∣ WittVector.teichmuller p (WittVector.constantCoeff x) := by
    rw [boxBracket_eq]
    exact map_dvd _ (tilt_dvd p (hx.norm_le_norm hq'))
  obtain ⟨y,hy⟩ := this
  refine ⟨y, ?_⟩
  rw [← hy]
  exact diff_teich p x

/-- The sensor can afford *every* factor, with space to spare for the reserve. -/
lemma pays_factor (hT : 0 < T) (m w : ℕ) :
    ∃ y : AinfC p, (p : AinfC p)^m ∣
      den p T m - factor p T w * (boxBracket p (reserve p T) * y) := by
  let z := boxBracket p (reserve p T)
  let Z := ∏ i ∈ Finset.range m, factor p T i
  change ∃ y, _ ∣ z^2 * Z - factor p T w * (z * y)
  rcases lt_or_ge w m with hw|hw
  · have h : factor p T w ∣ Z := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hw)
    obtain ⟨y, hy⟩ := h
    refine ⟨z*y, ?_⟩
    rw [hy, ← mul_assoc z z, ← pow_two, mul_left_comm, sub_self]
    exact dvd_zero _
  · have hn := calc
      m * (share w * reserve p T)
          = ((m : ℝ) * share w) * reserve p T := (mul_assoc ..).symm
      _ ≤ 1 * reserve p T :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (share_pos w).le).trans
            (mul_share w))
          (reserve_pos p hT).le
    rw [one_mul] at hn
    obtain ⟨y, hy⟩ := pays p (shallow_factor p hT w) m (reserve_nonneg p hT) hn
    refine ⟨y*Z, ?_⟩
    rw [sq, ← mul_assoc z y, ← mul_assoc, ← sub_mul, mul_left_comm (factor p T w),
      ← mul_sub]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy z) Z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
