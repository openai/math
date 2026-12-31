module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Ink
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Side
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Chunks
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-! Letter counts and rates for calibrated displays. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open Real _root_.Filter Vertical
open scoped Topology

def speed (n : ℕ) : ℝ := (log 2 * n)⁻¹

theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

theorem speed_pos {n} (h : 0 < n) : 0 < speed n :=
  inv_pos.mpr (mul_pos log2_pos (by exact_mod_cast h))

theorem speed_zero : Tendsto speed atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop log2_pos).inv_tendsto_atTop

theorem chunk_top : Tendsto chunk atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma speed_log_pow (k : ℕ) : Tendsto (fun n => speed n * log n ^ k) atTop (𝓝 0) := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n:=k)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).div_const (log 2)
  rw [zero_div] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, id_eq, speed, div_eq_mul_inv, mul_inv_rev]
  ring

lemma speed_early : Tendsto (fun n => speed n * early n) atTop (𝓝 0) := speed_log_pow _

lemma speed_chunk : Tendsto (fun n => speed n * chunk n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (speed_log_pow 1) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_nonneg (speed_pos hn).le (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply mul_le_mul_of_nonneg_left _ (speed_pos hn).le
    rw [pow_one]
    exact Nat.floor_le (log_nonneg (by exact_mod_cast hn))

namespace Side

open ArithmeticGeometry.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] (s : Side F E)

def unitSize : ℝ := absDegree s.K * log (resChar s.K).val

def count (n : ℕ) : ℕ := ⌊((log 2 * n) / s.unitSize) / chunk n⌋₊

def prec (n : ℕ) : ℕ := s.count n * chunk n

def chunks (n : ℕ) : Chunks (s.prec n) := ⟨chunk n, s.count n, rfl⟩

abbrev Tape (n : ℕ) := Word s.K (s.prec n)

lemma log_card (m : ℕ) : log (Nat.card (Word s.K m)) = m * s.unitSize := by
  rw [Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc]
  rfl

lemma size_ge : log 2 ≤ s.unitSize :=
  calc
    log 2 = 1 * log 2 := (one_mul _).symm
    _ ≤ s.unitSize := mul_le_mul (by exact_mod_cast absDegree_pos s.K)
      (log_le_log (by norm_num) (by exact_mod_cast (resChar s.K).property.two_le))
      log2_pos.le (by positivity)

lemma size_pos : 0 < s.unitSize := log2_pos.trans_le s.size_ge

lemma size_upper (n : ℕ) : s.prec n * s.unitSize ≤ log 2 * n := by
  have h₁ := log2_pos
  have h₂ := s.size_pos
  rw [prec, Nat.cast_mul]
  rcases (chunk n).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, mul_zero, zero_mul]; positivity
  rw [← le_div_iff₀ h₂, ← le_div_iff₀ (by positivity : 0 < (chunk n : ℝ))]
  exact Nat.floor_le (by positivity)

lemma size_lower {n} (h : 0 < chunk n) :
    log 2 * n < (s.prec n + (chunk n : ℝ)) * s.unitSize := by
  rw [prec, Nat.cast_mul, ← add_one_mul, ← div_lt_iff₀ s.size_pos,
    ← div_lt_iff₀ (by positivity : 0 < (chunk n : ℝ))]
  exact Nat.lt_floor_add_one _

lemma prec_le (n) : s.prec n ≤ n := by
  have h := (s.size_upper n).trans
    (mul_le_mul_of_nonneg_right s.size_ge (by positivity))
  rw [mul_comm _ (n:ℝ)] at h
  exact_mod_cast le_of_mul_le_mul_right h s.size_pos

lemma capacity : Tendsto (fun n => speed n * log (Nat.card (s.Tape n))) atTop (𝓝 1) := by
  have h := (speed_chunk.mul_const s.unitSize).const_sub 1
  rw [zero_mul, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, chunk_top.eventually (eventually_gt_atTop 0)]
      with n hn hc
    have hl := mul_le_mul_of_nonneg_left (s.size_lower hc).le (speed_pos hn).le
    rw [speed, inv_mul_cancel₀ (mul_pos log2_pos (by positivity)).ne'] at hl
    rw [sub_le_iff_le_add, log_card, speed]
    exact hl.trans (le_of_eq (by ring))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [log_card, speed, inv_mul_le_iff₀ (mul_pos log2_pos (by positivity)), mul_one]
    exact s.size_upper n

lemma prec_top : Tendsto s.prec atTop atTop := by
  have h := s.capacity.pos_mul_atTop (by norm_num)
    (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos log2_pos s.size_pos))
  rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [speed, log_card]
  have := s.size_pos
  have := log2_pos
  field_simp

end Side

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem chunk_cost {s : Side F E} (c : (n : ℕ) → Chunks (s.prec n))
    (hb : Tendsto (fun n => (c n).b) atTop atTop) :
    Tendsto (fun n => speed n * (c n).k) atTop (𝓝 0) := by
  have hz := (tendsto_natCast_atTop_atTop.comp hb).atTop_mul_const s.size_pos
  have h := s.capacity.div_atTop hz
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, Side.Tape, s.log_card]
  have e : (s.prec n : ℝ) = (c n).k * ((c n).b : ℝ) := by exact_mod_cast (c n).length
  rw [e, div_eq_iff (mul_pos (by positivity) s.size_pos).ne']
  ring


theorem margin_limit {s : Side F E} (c : (n : ℕ) → Chunks (s.prec n))
    (hb : Tendsto (fun n => (c n).b) atTop atTop)
    {ι : Type} [Fintype ι] (W U : Submodule s.K (ι → s.K)) :
    Tendsto (fun n => speed n * ((c n).k * margin (c n).b W U)) atTop
      (𝓝 (Module.finrank s.K ↥(W ⊓ U) : ℝ)) := by
  obtain ⟨C,hC⟩ := margin_bound W U
  let d := (Module.finrank s.K ↥(W ⊓ U) : ℝ)
  have hl := s.capacity.mul_const d
  rw [one_mul] at hl
  have hz := (chunk_cost c hb).mul_const C
  rw [zero_mul] at hz
  refine hl.congr_uniformity (tendsto_uniformity_iff_dist_tendsto_zero.2 ?_)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [eventually_gt_atTop 0,hb.eventually hC] with n hn h
  have e : (s.prec n : ℝ) = (c n).k * ((c n).b : ℝ) := by exact_mod_cast (c n).length
  have hs := speed_pos hn
  rw [s.log_card] at h
  rw [dist_comm, Real.dist_eq, s.log_card, e]
  have e' (a b f g : ℝ) : a * (b * f) - a * (b * g * s.unitSize) * d =
      a * b * (f - d * (g * s.unitSize)) := by ring
  rw [e', abs_mul, abs_of_nonneg (show 0 ≤ speed n * ((c n).k : ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
