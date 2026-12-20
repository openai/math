/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Ladder
public import OAI.NumberTheory.RankCircuits.Harp.Distance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq EC Igneous

variable {E : Env} {q : ℝˢ} {g : Scale}

theorem rung_small (E : Env) (h : Zone g) : g.Small (Rung E) :=
  ⟨inferInstance, by trop⟩

theorem Fine.total (h : Fine E g q) : Fine E g (octaveTotal E q 0) := by
  have := octaveTotal_ge E h.1.le 0
  exact ⟨h.1.trans_le this, by trop [octaveTotal_upper E q 0],
    h.floor.trans this, h.zone⟩

theorem Fine.literal_total (h : Fine E g q) : Literal E (octaveTotal E q 0) :=
  Harp.literal_total E h.floor _

open Classical

/-- Octave multiplier. Silent rungs take multiplier of rung zero. -/
@[internal] def ratio (E : Env) (q : ℝˢ) (r : Rung E) : ℕˢ :=
  if EmitAt E q 0 (hval r) then octave E (hval r) else 1

theorem ratio_le (hq : 0 < q) (r : Rung E) :
    q * (ratio E q r : ℝˢ)^2 ≤ octaveTotal E q 0 := by
  unfold ratio
  split
  · exact le_octaveTotal _ hq.le ‹_›
  · simpa using octaveTotal_ge E hq.le 0

theorem ratio_pos (E : Env) (q r) : 0 < (ratio E q r : ℝˢ) := by
  unfold ratio
  split
  · trop
  · simp

/-- Amplitude fraction. -/
@[internal, trop_unfold] def rho (E : Env) (q : ℝˢ) (r : Rung E) : ℝˢ :=
  (ratio E q r : ℝˢ) * hsqrt q / hsqrt (octaveTotal E q 0)

theorem Fine.rho_mod (h : Fine E g q) (r : Rung E) : g.Mod (rho E q r) := by
  trop [ratio_le h.1 r, h.total]

theorem rho_sq (hq : 0 < q) (r : Rung E) :
    rho E q r ^ 2 = q * (ratio E q r : ℝˢ)^2 / octaveTotal E q 0 := by
  have ht := octaveTotal_ge E hq.le 0
  have e (x : ℝˢ) (h : 0 < x) : hsqrt x ^ 2 = x := by standardize with h; exact Real.sq_sqrt h.le
  rw [rho,div_pow,mul_pow,e _ hq,e _ (hq.trans_le ht),mul_comm _ q]

theorem sum_rho_sq (E : Env) (hq : 0 < q) :
    hsum (fun r : Rung E => if EmitAt E q 0 (hval r) then rho E q r ^ 2 else 0) = 1 := by
  have ht : octaveTotal E q 0 ≠ 0 := (hq.trans_le (octaveTotal_ge E hq.le 0)).ne'
  have eq (r : Rung E) :
      (if EmitAt E q 0 (hval r) then rho E q r ^ 2 else 0) =
        (octaveTotal E q 0)⁻¹ * emittedRate E q 0 r := by
    rw [mul_comm]
    rw [rho_sq hq, ratio, emittedRate]
    split
    · rw [div_eq_mul_inv,octaveRate]
    · rw [zero_mul]
  simp only [eq]
  standardize with ht
  rw [FMeasure.eval_mul]
  exact inv_mul_cancel₀ ht

theorem Fine.peak_fine (h : Fine E g q) : Fine E g (octaveRate E q (peak E q 0)) :=
  ⟨by trop, by trop [peak_rate_le E h.1.le 0, h.total],
    h.floor.trans (peak_rate_lower E h.1.le 0), h.zone⟩

/-- Projection onto the last axis. -/
@[internal] def high (E : Env) (q : ℝˢ) (r : Rung E) : ℝˢ :=
  if hval r = peak E q 0 then (rho E q r)⁻¹ else 0

theorem ratio_of_peak {r : Rung E} (e : hval r = peak E q 0) :
    ratio E q r = octave E (peak E q 0) := by
  rw [ratio,e,ite_eq_left (emit_peak ..)]

theorem Fine.high_mod (h : Fine E g q) (r : Rung E) : g.Mod (high E q r) := by
  unfold high
  split
  · rw [rho, ratio_of_peak ‹_›]
    trop [literal_peak E h.floor 0, octaveTotal_upper E q 0, h.total]
  · trop

theorem Fine.total_mod (h : Fine E g q) (nl : ¬ Literal E q) :
    g.Mod (octaveTotal E q 0 / gravel) := by
  trop [octaveTotal_upper E q 0, h.total]

theorem Fine.amplitude (h : Fine E g q) (q' : ℝˢ) (hq : Literal E q') (nl : ¬ Literal E q) :
    g.Mod (hsqrt (octaveTotal E q 0) / hsqrt q') := by
  trop [h.total_mod nl, h.total]

end OAI.NumberTheory.RankCircuits.Harp
