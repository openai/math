module

public import OAI.NumberTheory.RankCircuits.Ramp.Invoice
public import OAI.NumberTheory.RankCircuits.Igneous.Rate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

namespace Log
variable {x y : ℝˢ}

theorem div (p : 0 < x) (q : 0 < y) :
    hlog (x/y) = hlog x - hlog y := by
  standardize with p q; exact Real.log_div p.ne' q.ne'

theorem mul (p : 0 < x) (q : 0 < y) :
    hlog (x*y) = hlog x + hlog y := by
  standardize with p q; exact Real.log_mul p.ne' q.ne'

theorem pow (x : ℝˢ) (n : ℕˢ) : hlog (x^n) = n*hlog x := by
  standardize; exact Real.log_pow ..

theorem sq (x : ℝˢ) : hlog (x^2) = 2*hlog x := by
  standardize; rw [Real.log_pow]

theorem le (p : 0 < x) (q : 0 < y) : hlog x ≤ hlog y ↔ x ≤ y := by
  standardize with p q; exact Real.log_le_log_iff p q

theorem mono (p : 0 < x) (h : x ≤ y) : hlog x ≤ hlog y :=
  (le p (p.trans_le h)).2 h

theorem exp (x) : hlog (hexp x) = x := by standardize; exact Real.log_exp _
theorem pos (x) : 0 < hexp x := by standardize; exact Real.exp_pos _
theorem inv (x) : hlog x⁻¹ = -hlog x := by standardize; exact Real.log_inv ..
end Log

variable (E : EC.Env) (r : Row)

@[internal] def maskP (t : ℝˢ) : ℝˢ :=
  hlog (visibleRate E r t) - 5*W + 3*noiseCut

@[internal] def trialP (t : ℝˢ) : ℝˢ :=
  hlog (visibleRate E r t) - 5*W - noiseCut

/-- Nominal squared distance cost. Actual ignition may have a factor 1/2. -/
@[internal] def demand (t : ℝˢ) : ℝˢ :=
  invoice E (maskP E r t) (heightN E (rowLevel r))

variable {t : ℝˢ}

theorem visible_pos (t : ℝˢ) : 0 < visibleRate E r t := by trop [Log.pos t]

theorem price_shift (s t : ℝˢ) :
    hlog (rowPrice E r s) - hlog (rowPrice E r t) = s - t := by
  rw [rowPrice,rowPrice,Log.div (rowRate_pos ..) (by trop),
    Log.div (rowRate_pos ..) (by trop),rowRate,rowRate]
  rw [Log.mul (by trop) (Log.pos s),Log.mul (by trop) (Log.pos t),Log.exp,Log.exp]
  ring

theorem price_log (t : ℝˢ) :
    hlog (rowPrice E r t) =
      hlog (visibleRate E r t) - heightN E (rowLevel r) * bitMass E := by
  rw [rowPrice_visible,Log.div (visible_pos ..) (by trop),Log.sq,
    log_side,bitMass,height_cast]
  ring

theorem maskP_shift (s t : ℝˢ) :
    maskP E r s - maskP E r t = s - t := by
  unfold maskP
  cash [price_shift E r s t,price_log E r s,price_log E r t]

@[trop_trigger trialP]
theorem trialP_eq (t : ℝˢ) : trialP E r t = maskP E r t - 4*noiseCut := by
  unfold trialP maskP; ring

theorem trialP_shift (s t : ℝˢ) :
    trialP E r s - trialP E r t = s - t := by trop [maskP_shift E r s t]

theorem visible_log (ht : |t| ≤ clockCap) :
    J^7 ≤ hlog (visibleRate E r t) := by
  rw [← log_expJ 6]
  exact Log.mono (by trop) (by trop [clock_bound ht])

theorem price_small (ht : |t| ≤ clockCap) :
    hlog (rowPrice E r t) ≤ -J^7 := by
  rw [← log_expJ 6, ← Log.inv]
  exact Log.mono (rowPrice_pos ..) (by trop [clock_bound ht])

theorem maskP_bounds (ht : |t| ≤ clockCap) :
    4*W ≤ maskP E r t ∧ maskP E r t ≤ heightN E (rowLevel r) * bitMass E := by
  unfold maskP
  trop [visible_log E r ht, price_small E r ht, price_log E r t]

@[trop_trigger demand]
theorem demand_nonneg (t : ℝˢ) : 0 ≤ demand E r t :=
  invoice_nonneg ..

theorem demand_estimate (ht : |t| ≤ clockCap) :
    |demand E r t - (-W * hlog (rowPrice E r t))| ≤ 10*W^2 := by
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  have h := invoice_estimate E (by trop) hi
  rw [demand,price_log]
  cash [show maskP E r t = hlog (visibleRate E r t)-5*W+3*noiseCut by rfl,show 0 ≤ noiseCut by trop,
    show noiseCut ≤ W by trop]

theorem demand_zero_price (ht : |t| ≤ clockCap) :
    |demand E r t - (-W * hlog (rowPrice E r 0))| ≤ 10*W^2 + W*|t| := by
  cash [demand_estimate E r ht,price_shift E r t 0, show 0 ≤ W by trop]

theorem mask_draw (ht : |t| ≤ clockCap) (u : ℝˢ) (up : 0 ≤ u) (w : u ≤ 4*T) :
    u^2 - u^2 / U^65 - 1 ≤
      draw E (maskP E r t) (maskP E r (t-u)) (heightN E (rowLevel r)) := by
  have hu : maskP E r t - maskP E r (t-u) = u := by rw [maskP_shift]; ring
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  simpa only [hu] using
    draw_lower E (q:=maskP E r (t-u)) (by trop) hi (by trop) (by trop)

theorem trialP_bounds (ht : |t| ≤ clockCap) :
    3*W ≤ trialP E r t ∧ trialP E r t ≤ heightN E (rowLevel r) * bitMass E := by
  trop [maskP_bounds E r ht]

theorem trial_debit (ht : |t| ≤ clockCap) :
    invoice E (trialP E r t) (heightN E (rowLevel r)) ≤ demand E r t + U^1040 := by
  obtain ⟨lo,hi⟩ := maskP_bounds E r ht
  exact invoice_debit E (by trop) hi (by trop) (by trop)

theorem trial_stroke (ht : |t| ≤ clockCap) (u : ℝˢ) (up : 0 ≤ u) (w : u ≤ 4*T) :
    |stroke E (trialP E r t) (trialP E r (t-u)) (heightN E (rowLevel r))
      - u^2| ≤ u^2 / U^65 + 1 := by
  obtain ⟨lo,hi⟩ := trialP_bounds E r ht
  have hu : trialP E r t - trialP E r (t-u) = u := by rw [trialP_shift]; ring
  have ord : trialP E r (t-u) ≤ trialP E r t := by trop
  have d := (draw_lower E lo hi ord (by trop)).trans (draw_le E ord _)
  have s := stroke_upper E lo hi ord (by trop)
  rw [hu] at s d
  cash

end OAI.NumberTheory.RankCircuits.Ramp
