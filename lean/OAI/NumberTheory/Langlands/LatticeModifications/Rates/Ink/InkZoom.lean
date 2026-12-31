module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Msg.Peels
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WidePeels

/-!
# Coarse ink: auxiliary scale for activation estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink

open Compression Real

/-- Auxiliary microscope, log equal to s^.15 (s>1). -/
def zoom (s : ℝ) : Micro :=
  if h : 1 < s then
    ⟨exp (s ^ (0.15 : ℝ)), exp_lt_exp.mpr (one_lt_rpow h (by norm_num))⟩
  else default

lemma zoom_lg {s : ℝ} (hs : 1 < s) : (zoom s).lg = s ^ (0.15 : ℝ) := by
  simp [zoom, hs, Micro.lg]

lemma tendsto_zoom_M : Filter.Tendsto (fun s => (zoom s).M) Filter.atTop Filter.atTop := by
  refine (tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.15))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with s hs
  simp [zoom, hs]

/-- General criterion for ordinary samples, e.g. coarse and narrow. -/
lemma Sample.peels (t : Tuner) (ι : Type) [Fintype ι] (L : ℝ) {w b : ℝ}
    (hw : 0 < w) (hb : 0 < b) (hL : 1 ≤ L) :
    (Sample.msg t ι L w b).Peels (w / (t.width ι).C)
      (b⁻¹ * (w * (exp (-L) + exp (-L)))) ((t.width ι).C * L + 1) := by
  let : Unique (Unit × Unit) := ⟨inferInstance,fun _ => rfl⟩
  apply Msg.peels_of_fine _ _ hw hL hb (fun _ => le_refl _)
    (Equiv.prodUnique (Sample.label t ι L) (Unit × Unit)) _
    (fun _ => 0) (Sample.fine t ι L w b hw hL)
  · intro x z _
    cases z
    rw [add_zero]
    rfl
  · intro _ h
    cases h

lemma peels (t : Tuner) (ι : Type) [Fintype ι] {s : ℝ} (hs : 1 ≤ s) (k : ℕ) :
    (msg t ι s k).Peels (reach t ι s k)
      (2 * exp (-(100*s)) / resolution s k) ((t.width ι).C * (100*s) + 1) := by
  rw [show 2 * exp (-(100*s)) / resolution s k =
      (blur s k)⁻¹ * (width s k * (exp (-(100*s)) + exp (-(100*s)))) by
    unfold blur
    field_simp
    ring]
  exact Sample.peels t ι (100*s) (width_pos s k) (blur_pos s k) (by linarith)

open Speed
variable {s : ℝ} {k j : ℕ}

lemma size (t : Tuner) (ι : Type) [Fintype ι] (hs : 1 ≤ s) :
    log (Nat.card (label t ι s)) ≤ (t.width ι).C * (100*s) + log 2 :=
  Sample.size t ι _ (by linarith)

lemma reach_pos (t : Tuner) (ι : Type) [Fintype ι] (s : ℝ) (k : ℕ) :
    0 < reach t ι s k :=
  div_pos (width_pos ..) (t.width ι).C_pos

positivity_by reach _ _ _ _ using reach_pos

lemma log_width_low (s : ℝ) (k : ℕ) :
    s - log 2 ≤ log (width s k) :=
  le_trans (sub_le_sub_right (le_add_of_nonneg_right (by positivity)) _)
    (lt_log_dyad _).le

lemma log_width_high (hs : 1 ≤ s) (hk : (k : ℝ) ≤ s ^ (0.25 : ℝ)) :
    log (width s k) ≤ 2*s := by
  have h : (k : ℝ)*√s ≤ s := calc
    _ ≤ s ^ (0.25 : ℝ) * √s := by gcongr
    _ = s ^ (0.75 : ℝ) := by
      rw [sqrt_eq_rpow, ← Real.rpow_add (show 0 < s by linarith)]
      norm_num
    _ ≤ s := by
      simpa using rpow_le_rpow_of_exponent_le hs (by norm_num : (0.75:ℝ) ≤ 1)
  exact (log_dyad_le _).trans (by linarith)

lemma width_gap (s : ℝ) (h : k < j) :
    log (width s k) + (√s - log 2) ≤ log (width s j) := by
  unfold width
  have hj : ((k:ℝ)+1)*√s ≤ j*√s := by
    gcongr
    exact_mod_cast h
  linarith [log_dyad_le (s+k*√s), lt_log_dyad (s+j*√s)]

private lemma dyad_mono : Monotone dyad :=
  fun _ _ h => zpow_right_mono₀ (by norm_num)
    (Int.floor_mono (div_le_div_of_nonneg_right h (log_pos (by norm_num)).le))

lemma resolution_mono (hs : 1 ≤ s) : Monotone (resolution s) := by
  apply monotone_nat_of_le_succ
  rintro (_|_|k)
  · exact dyad_mono (le_add_of_nonneg_right (sqrt_nonneg _))
  · exact dyad_mono (by nlinarith [sq_sqrt (show 0 ≤ s by linarith)])
  · exact le_rfl

lemma log_resolution_low (hs : 1 ≤ s) (k : ℕ) :
    -9*s - log 2 ≤ log (resolution s k) :=
  le_trans (lt_log_dyad _).le (log_le_log (resolution_pos s 0)
    (resolution_mono hs (Nat.zero_le k)))

lemma log_resolution_high (hs : 1 ≤ s) (k : ℕ) :
    log (resolution s k) ≤ -5*s :=
  (log_le_log (resolution_pos s k)
    (resolution_mono hs (show k ≤ k+2 by omega))).trans (log_dyad_le _)

lemma log_blur (s : ℝ) (k : ℕ) :
    log (blur s k) = log (resolution s k) + log (width s k) :=
  log_mul (by positivity) (by positivity)

lemma log_blur_low (hs : 1 ≤ s) (k : ℕ) :
    -10*s ≤ log (blur s k) := by
  rw [log_blur]
  linarith [log_width_low s k, log_resolution_low hs k, Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2)]

lemma log_blur_high (hs : 1 ≤ s) (hk : (k : ℝ) ≤ s ^ (0.25 : ℝ)) :
    log (blur s k) ≤ -3*s := by
  rw [log_blur]
  linarith [log_width_high hs hk, log_resolution_high hs k]

lemma blur_gap (hs : 1 ≤ s) (h : k < j) :
    log (blur s k) + (√s - log 2) ≤ log (blur s j) := by
  rw [log_blur,log_blur,add_assoc]
  exact add_le_add (log_le_log (by positivity) (resolution_mono hs h.le)) (width_gap s h)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
