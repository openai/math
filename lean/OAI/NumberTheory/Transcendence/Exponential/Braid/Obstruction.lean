module

public import OAI.NumberTheory.Transcendence.Exponential.Braid.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
import OAI.NumberTheory.Transcendence.Exponential.Braid.Sample
import OAI.NumberTheory.Transcendence.Exponential.Braid.Channel


noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Shape Tensor Tensor.Dual Filter

/-- Inner dimension budget in nats. -/
def L (D : ℝ) := D ^ (0.0001 : ℝ)

def precision (D : ℝ) := D ^ (0.1 : ℝ)

def θ (s : ℕ) := ((s : ℝ)^20)⁻¹

def B (D : ℝ) := (L D)^2

def H (s : ℕ) (D : ℝ) := (s : ℝ)^101 * D

def Q (s : ℕ) (D : ℝ) := (s : ℝ)^300 * D

structure Scales (s : ℕ) (D : ℝ) : Prop where
  big : 10^10 ≤ (s : ℝ)
  lo : 1 ≤ D
  wide : (s : ℝ) ≤ L D

theorem eventually_scales :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop, Scales s D := by
  filter_upwards [eventually_ge_atTop (10^10)] with s hs
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).eventually
      (eventually_ge_atTop (s : ℝ))] with D lo w
  exact ⟨by exact_mod_cast hs, lo, w⟩

variable {s : ℕ} {D : ℝ} (h : Scales s D)

include h

namespace Scales

theorem one_le : 1 ≤ (s : ℝ) := by linarith only [h.big]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le h.one_le
theorem Dpos : 0 < D := zero_lt_one.trans_le h.lo

theorem Lone : 1 ≤ L D := h.one_le.trans h.wide
theorem Lpos : 0 < L D := h.pos.trans_le h.wide

theorem precision_le : precision D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.1:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)

theorem L_le : L D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.0001:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)

theorem precision_pos : 0 < precision D := Real.rpow_pos_of_pos h.Dpos _

theorem B_big : 10000 ≤ B D :=
  le_trans (by linarith only [h.big, h.wide]) (le_self_pow₀ h.Lone (by decide))

theorem B_room : 23 * L D ≤ Real.log 2 * B D := by
  have hl : 46 ≤ L D := by linarith only [h.big, h.wide]
  rw [B]
  linarith only [mul_le_mul_of_nonneg_right hl h.Lpos.le,
    mul_le_mul_of_nonneg_right half_le_log (sq_nonneg (L D))]

theorem discount_pos : 0 < discount s := zpow_pos h.pos _

theorem discount_le : discount s ≤ 1 :=
  (zpow_le_zpow_right₀ h.one_le (by decide : (-8:ℤ) ≤ 0)).trans_eq (zpow_zero _)

theorem θpos : 0 < θ s := inv_pos.mpr (pow_pos h.pos _)

theorem θle : θ s ≤ 1/4 := by
  rw [θ, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith only [h.big]) (le_self_pow₀ h.one_le (by decide))

theorem rate : 10^4 * √(θ s) * 10000 ≤ discount s := by
  have hs := h.pos
  rw [θ, Real.sqrt_inv, show (20:ℕ) = 10*2 from rfl, pow_mul,
    Real.sqrt_sq (by positivity), discount, zpow_neg, zpow_ofNat]
  field_simp
  have hsq : (s : ℝ) ≤ (s : ℝ)^2 := le_self_pow₀ h.one_le (by decide)
  linarith only [hsq, h.big]

theorem ref_room :
    10^10 * B D * B D / discount s ≤ precision D * θ s := by
  have hl := h.Lpos
  have hs := h.pos
  rw [θ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _),
    discount, zpow_neg, zpow_ofNat, div_inv_eq_mul, B]
  calc
    _ ≤ L D * (L D)^2 * (L D)^2 * (L D)^8 * (L D)^20 := by
        gcongr
        · exact h.big.trans h.wide
        · exact h.wide
        · exact h.wide
    _ = (L D)^33 := by ring
    _ ≤ _ := by
      rw [L, precision, ← Real.rpow_mul_natCast h.Dpos.le]
      exact Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num)

theorem H_lower : D ≤ H s D :=
  le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)

theorem Hpos : 0 < H s D := h.Dpos.trans_le h.H_lower

theorem Qpos : 0 < Q s D := mul_pos (pow_pos h.pos _) h.Dpos

theorem save_room :
    10^10 * B D * B D / discount s + 10^4 * H s D ≤ (1/s) * Q s D * θ s := by
  have c := h.ref_room.trans ((mul_le_of_le_one_right h.precision_pos.le
    (h.θle.trans (by norm_num))).trans (h.precision_le.trans h.H_lower))
  have hs := h.pos
  calc
    _ ≤ (1 + 10^4) * H s D := by rw [add_mul, one_mul]; gcongr
    _ ≤ (s : ℝ) * H s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Hpos.le
    _ = (s : ℝ)^102 * D := by rw [H]; ring
    _ ≤ (s : ℝ)^279 * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
    _ = _ := by rw [Q, θ]; field_simp

theorem height {l : ℝ} (hl : l ≤ L D) :
    Real.log 2 + 3*l + 2 * ((s : ℝ)^100 * D) ≤ H s D := by
  have b : D ≤ (s : ℝ)^100 * D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have k : (6:ℝ) ≤ s := by linarith only [h.big]
  rw [H]
  linarith only [b, mul_le_mul_of_nonneg_right k (h.Dpos.le.trans b),
    log_le_one, hl.trans h.L_le, h.lo]

theorem save_precision {l : ℝ} (hl : l ≤ L D) :
    - ((s : ℝ)^2000000 * D) + (s : ℝ)^200 * D + 3*l + 2 ≤ Real.log 2 * -Q s D := by
  have a : D ≤ Q s D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have b : (s : ℝ)^200 * D ≤ Q s D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  have k : 7 * Q s D ≤ (s : ℝ)^2000000 * D := calc
    _ ≤ (s : ℝ) * Q s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Qpos.le
    _ = (s : ℝ)^301 * D := by rw [Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  linarith only [a, b, k, hl.trans h.L_le, h.lo, mul_le_mul_of_nonneg_right log_le_one h.Qpos.le]

theorem ref_precision :
    Real.exp (-(D ^ (0.1 : ℝ))) ≤ (2 : ℝ) ^ (-precision D) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_of_le_one_left h.precision_pos.le log_le_one

end Scales

variable {P : Shape} {g : Scene} {n : ℕ} (R : P.Regime g s n)

include R

omit h in
theorem cut_room :
    2 * ((s : ℝ)^(-1000000 : ℤ) * Nat.card P.Msg) +
      2 * ((s : ℝ)^(-2000000 : ℤ) * Nat.card P.Msg) ≤ P.cut s := by
  rw [cut, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [R.absorb (c := 4) (by norm_num) (by decide : (-1000000:ℤ) < -50000),
    R.absorb (c := 4) (by norm_num) (by decide : (-2000000:ℤ) < -50000)]

variable (small : logCard P.Msg ≤ L D)
include small

theorem format_room : (Nat.card P.Panel : ℝ) ≤ (2:ℝ) ^ B D := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact logCard_le_iff_le_exp.mp
    (R.panel_bound.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans h.B_room))

theorem cost_room (T : P.Panel → ℂ) :
    TP (P.layout g) T (P.benchmark g + B D) := by
  refine (R.expensive T).tp.mono ?_
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [P.N_le_msg, small, h.B_room, h.Lone]

omit h R small

public theorem NoBraid.assemblyStep [Transfer] : NoBraid := by
  filter_upwards [eventually_scales] with s hs
  filter_upwards [hs] with D h
  intro n _ P valid S _ _ dim small A C ha hc reach save
  obtain ⟨g, R⟩ := P.exists_regime valid (by linarith only [h.big])
  have msg : logCard P.Msg ≤ L D := by
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]]
    exact small
  have hD := h.Dpos
  obtain ⟨U, hU, near⟩ := R.sample_witness (B := B D) (H := H s D) (Q := Q s D)
    A C dim ha hc reach save
    (le_trans (neg_nonpos.mpr (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
      (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
    (mul_nonneg (zpow_nonneg h.pos.le _) (Nat.cast_nonneg _))
    (by rw [dim]; exact cut_room R)
    (by linarith only [h.B_big])
    (by linarith only [h.B_room, msg, log_le_one, h.Lone])
    (h.height small) (h.save_precision small)
  exact Transfer.obstruction (P.isTarget g) R.width
    (by linarith only [h.B_big]) (format_room h R msg)
    h.discount_pos h.discount_le (by norm_num) h.B_big (cost_room h R msg)
    h.θpos h.θle h.rate h.Hpos.le (by positivity) h.Qpos.le h.precision_pos.le
    h.save_room h.ref_room hU (fun z => (near z).trans h.ref_precision)

end OAI.NumberTheory.Transcendence.Exponential.Braid
