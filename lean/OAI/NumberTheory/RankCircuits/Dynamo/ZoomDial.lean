/- Changed for OAI.NumberTheory.EllipticRank: adapt to Qbits opacity. -/
module
import all OAI.NumberTheory.RankCircuits.ScaleSeq
public import OAI.NumberTheory.RankCircuits.Dynamo.Template
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Igneous ScaleSeq
set_option synthInstance.maxSize 4096

private theorem bits : Qbits 0 = 2 ^ idx := by simp [Qbits_def]

/-- Dyadic stride in bits. -/
def stride : ℕˢ := ★[n:=idx](2 ^ Nat.log 2 n)
def baseN : ℕˢ := 2 ^ stride
def base : ℝˢ := baseN
def slack : ℝˢ := 2 ^ (stride / 65536)
def rounds : ℕˢ := (21402 * Qbits 0) / stride
def iters : ℕˢ := baseN ^ (5:ℕ)
/-- p = damping probability (pull near old round). -/
@[trop_unfold] def damp : ℝˢ := slack / base^2
/-- log₂(window length) at round i. -/
@[internal] def height (i : ℕˢ) := stride*(rounds-i)+1
@[internal] def len (i : ℕˢ) : ℕˢ := 2 ^ height i

private theorem stride_spec :
    0 < stride ∧ 65536 ∣ stride ∧ stride ∣ Qbits 0 ∧
    baseN ≤ Qbits 0 ∧ Qbits 0 ≤ baseN^(2:ℕ) := by
  have h : 65536 < idx := std_lt_idx 65536
  unfold baseN stride
  rw [bits]
  standardize with h
  push_cast at *
  refine ⟨by positivity, ?_, pow_dvd_pow _ (Nat.log_le_self ..), ?_, ?_⟩
  · exact pow_dvd_pow 2 (show 16 ≤ Nat.log 2 _ from
      Nat.le_log_of_pow_le (by decide) h.le)
  · exact Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 (by omega))
  rw [← pow_mul,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide) _).le

@[trop_trigger hnatCast]
theorem baseN_cast : (baseN:ℝˢ) = base := rfl

@[trop_trigger base] theorem base_est :
    1 ≺ base ∧ 0 < base ∧ base ≤ Qbits 0 := by
  obtain ⟨_,_,_,x,y⟩ := stride_spec
  xrtrop +cash

@[trop_trigger slack] theorem slack_pow :
    0 < slack ∧ slack ^ 65536 = base := by
  have d := stride_spec.2.1
  unfold slack base baseN
  standardize with d
  push_cast at *
  rw [← pow_mul, Nat.div_mul_cancel d]
  constructor
  · positivity
  norm_cast

theorem stride_rounds : stride * rounds = 21402 * Qbits 0 := by
  have d := stride_spec.2.2.1
  unfold rounds; standardize with d
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right d _)

@[trop_trigger hnatCast] theorem rounds_le :
    (rounds:ℝˢ) ≤ 21402 * (Qbits 0:ℝˢ) := by
  xrtrop +cash [stride_rounds,stride_spec.1]

@[trop_trigger hnatCast] theorem iters_cast : (iters:ℝˢ) = base^5 := by
  unfold iters base; standardize; norm_cast

theorem height_pos (i) : 1 ≤ height i := by standardize; omega

theorem height_le (i) : height i ≤ 21403 * Qbits 0 := by
  xrtrop +cash [stride_rounds] unfold [height]

@[trop_trigger hnatCast] theorem height_cast (i) :
    1 ≤ (height i:ℝˢ) ∧ (height i:ℝˢ) ≤ 21403 * (Qbits 0:ℝˢ) := by
  xrtrop +cash [height_pos i,height_le i]

set_option exponentiation.threshold 22000 in
theorem pow_rounds : baseN ^ rounds = spanN := by
  unfold baseN spanN powerN QN
  have h := stride_rounds
  standardize with h
  push_cast at *
  rw [← pow_mul,h,mul_comm,pow_mul]

theorem len_eq (i) : len i = 2 * baseN ^ (rounds - i) := by
  unfold len height baseN
  standardize
  rw [pow_succ',pow_mul]

theorem len_zero : len 0 = spanMax := by
  rw [len_eq, tsub_zero,pow_rounds]; rfl

theorem len_rounds : len rounds = 2 := by
  rw [len_eq]; standardize; simp

theorem len_bounds (i) : 2 ≤ len i ∧ len i ≤ spanMax := by
  have p : 0 < baseN := by xrtrop +cash
  rw [← len_zero, len_eq, len_eq]
  standardize with p
  constructor
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by omega))

@[trop_trigger hnatCast] theorem len_cast (i) :
    2 ≤ (len i:ℝˢ) ∧ (len i:ℝˢ) ≤ spanMax := by xrtrop +cash [len_bounds i]

theorem len_succ {i} (h : i < rounds) : baseN * len (i+1) = len i := by
  have g : rounds - i = rounds - (i+1) + 1 := by standardize with h; omega
  rw [len_eq,len_eq,g]
  standardize
  rw [pow_succ]
  ring

theorem damp_ok : wireMin ≤ damp ∧ damp ≤ 1/2 := by trop

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
