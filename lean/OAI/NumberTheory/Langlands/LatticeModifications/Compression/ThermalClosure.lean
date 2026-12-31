module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Axial
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Calibration.Parity

/-!
# Thermal law proofs
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

namespace Calibration

variable {ι B : Type} [Fintype ι] {L : Lab finiteKit} {b : Box ι}
  {H : Geo finiteKit} {w T ε C : ℝ}

private lemma add_up (hc : cost ≤ C) (hw : 0 ≤ w) (ht : 0 ≤ T) (he : 0 ≤ ε)
    (a : ℝ) (f g : ι → ℝ) (h : ∀ i, |f i - g i| ≤ cost * ε) :
    |w * (a + ∑ i, f i) * T - w * (a + ∑ i, g i) * T| ≤
      C * dimCost ι * ε * T * w := by
  rw [← sub_mul, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg ht, mul_comm _ w, ← mul_assoc w _ T]
  gcongr
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
    dimCost, Nat.card_eq_fintype_card, mul_assoc C]
  have cp : 0 < C := (by norm_num [cost] : 0<cost).trans_le hc
  gcongr
  linarith

omit [Fintype ι] in
private lemma supported (m : Msg ι B L) (hs : b.Supports m.smooth) (i : ι) :
    den (m.scale i) ∣ (b i).depth := by
  unfold Msg.scale

  cases e : m.smooth with
  | none => exact one_dvd _
  | some s =>
    simp only [Option.bind_some]
    split_ifs with hi
    · rw [hi]; exact PNat.dvd_iff.mpr (hs s e)
    · exact one_dvd _

private lemma span (s : Scale) (i j : ℤ) :
    s.d.val * s.step (j - i) = s.beat * (j - i:ℝ) := by
  rw [Scale.step, ←mul_assoc, s.beat_eq, Int.cast_sub]

private lemma stride_scalar {m d z p v x : ℝ} (hc : 4 ≤ C)
    (ht : 0 ≤ T) (hm : 0 ≤ m) (hd : 0 < d) (hz : 0 ≤ z)
    (cal : |p - v / d| ≤ C * ε)
    (stride : x ≤ d * z * (p * T * √w) ∧
      d * z * (p * T * √w) ≤ x + 4 * (d * z) * (d * z - m) * T * √w) :
    |x - v * z * T * √w| ≤ C * (ε + d * z) * d * z * T * √w ∧
    x ≤ (v + C * d * ε) * z * T * √w := by
  have pc : 0 < C := by linarith
  have e : |d * p - v| ≤ d * (C * ε) := by
    have a := mul_le_mul_of_nonneg_left cal hd.le
    rwa [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mul_sub, mul_div_cancel₀ _ hd.ne'] at a
  obtain ⟨lo, hi⟩ := abs_le.mp e
  have up : x ≤ (v + C * d * ε) * z * T * √w := by
    linear_combination stride.1 + z * T * √w * hi
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, up⟩

  · linear_combination stride.2 + z * T * √w * lo + (d * z) ^ 2 * T * √w * hc +
      4 * d * z * T * √w * hm
  · linear_combination up + (d * z) ^ 2 * T * √w * pc.le

variable [ReadingComparisonResults]

private lemma stride (hc : cost ≤ C) (g : Good H w)
    (s : Smooth ι L) (fair : s.Fair) (hs : b.Supports (some s))
    (pos : 0 ≤ ε) (small : ε ≤ 1) (hb : b.Good ε) (ht : 0 ≤ T)
    (i j : ℤ) :
    let d : ℝ := s.scale.d.val
    let z := |s.scale.step (j - i)|
    let v := speed H w s.scale
    let δ := ε ^ (1 / 16:ℝ)
    let x := dist (b.translate H s T i) (b.translate H s T j)
    |x - v * z * T * √w| ≤ C * (δ + d * z) * d * z * T * √w ∧ x ≤ (v + C * d * δ) * z * T * √w := by
  have str := g.stride b (some s) ht i j
  have p := s.scale.beat_pos
  have len : (timing (some s)).beat * |(j - i:ℝ)| =
      s.scale.d.val * |s.scale.step (j - i)| := by
    simpa only [timing, abs_mul, abs_of_pos p, Nat.abs_cast] using
      congrArg abs (span s.scale i j).symm
  dsimp only at str
  rw [len, g.cadence_gauge _ fair ht] at str
  exact stride_scalar ((by norm_num [cost] : 4 ≤ cost).trans hc) ht p.le
    (by positivity : (0:ℝ)<s.scale.d.val) (abs_nonneg _)
    (((cal_pace g s.scale).estimate small (PNat.dvd_iff.mpr (hs s rfl)) (hb s.axis)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))) str


private lemma laws (h : 4 * 32768 ^ 3 ≤ C) : ThermalLawsAll C := by
  have hc : cost ≤ C := by unfold cost; linarith
  refine ⟨by linarith, ?_⟩
  intro H w g
  have := g.split
  have := g.control
  exact {
    cell := fun _ _ h => Cell.caps_thermal _ h
    box := fun _ _ h => Box.caps_thermal _ h
    state := fun b _ _ _ p => ⟨b.low_state _ _ _ p, b.high_state ..⟩
    ray := fun b _ u _ ht _ hp hl => g.state_radial b u ht hp hl
    length := by
      intro ι _ b M u ε pos small hb T ht
      rw [g.lon_gauge _ _ ht,
        show Fintype.card ι * cLen H w = ∑ _ : ι, cLen H w by simp]
      exact add_up hc g.pos.le ht (by positivity) _ _ _
        (fun i => (cal_length g).estimate small (one_dvd _) (hb i))
    calibrated := by
      intro ι B _ _ b m hm hs ε pos small hb T ht
      rw [g.energy_gauge _ m hm ht, correction]
      exact add_up hc g.pos.le (sq_nonneg _) (by positivity) _ _ _
        (fun i => (cal_energy g _).estimate small (supported m hs i) (hb i))
    len_nonpos := len_sign g
    len_lower := (neg_le_neg hc).trans (len_ge g)
    nonpos := energy_sign g
    lower := fun u => (neg_le_neg hc).trans (energy_ge g u)
    speed_lower := fun s sd =>
      (inv_anti₀ (by norm_num) h).trans (speed_ge g s (by linarith))
    nonneg := speed_sign g
    upper := fun s => (speed_le g s).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

    step := fun _ _ s f a _ p l hb _ ht i j => (stride hc g s f a p l hb ht i j).1
    step_upper := fun _ _ s f a _ p l hb _ ht i j => (stride hc g s f a p l hb ht i j).2
    chord := by
      intro ι _ b M s T ht i j k t p l e
      rw [span]
      refine (g.wave_chord (b:=b) (u:=some s) ht p l e).trans ?_
      simp only [timing]
      gcongr;linarith
  }

end Calibration

public theorem thermalAPI [ReadingComparisonResults] : ThermalAPI :=
  ⟨Classical.epsilon_spec ⟨_, Calibration.laws le_rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
