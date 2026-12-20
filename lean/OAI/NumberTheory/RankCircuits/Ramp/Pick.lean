module

public import OAI.NumberTheory.RankCircuits.Ramp.Mask

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

@[internal] def pickSlot (x : ℝˢ) : BitSlot :=
  ★[n:=slotCount,p:=slotCount_pos](⟨min ⌊x+1⌋₊ (n-1), by
    exact lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt p (by simp))⟩)

private theorem pickSlot_tau (x : ℝˢ) :
    tau (pickSlot x) = (min (hnfloor (x+1)) (slotCount-1) : ℕˢ) - (1:ℝˢ) := by
  standardize; rfl

theorem temp_pickSlot (x : ℝˢ) :
    temp (tau (pickSlot x)) ≤ temp x := by
  rw [pickSlot_tau]
  by_cases p : 0 ≤ x+1
  · exact temp_mono (by cash)
  · rw [temp_zero (by cash)]; exact (temp_bounds x).1

theorem pickSlot_close (x : ℝˢ) (h : temp x < gain) :
    x < tau (pickSlot x) + 1 := by
  have : x < W + cutoff := lt_of_not_ge (fun h' => h.ne (temp_full h'))
  rw [pickSlot_tau]
  cash [show W + cutoff + 1 < slotCount by trop]

variable (E : EC.Env) (r : Row) (t : ℝˢ) (j : ℕˢ)

@[internal] def pick : BitSlot :=
  pickSlot (maskP E r t - bitDepth E j)

theorem pick_temp :
    temp (tau (pick E r t j)) ≤ theta E (maskP E r t) j :=
  temp_pickSlot _

private theorem pick_close (h : 0 < due E (maskP E r t) j) :
    hlog (visibleRate E r t) - 5*W + 3*noiseCut - (j+1 : ℝˢ)*(2*primeLog E)
      ≤ tau (pick E r t j) + 1 :=
  (pickSlot_close (maskP E r t - bitDepth E j) (sub_pos.mp h)).le

/-- Exact bound chosen to be tiny through any fixed Q-index. -/
theorem pick_bound (h : 0 < due E (maskP E r t) j)
    (b : Bit) (hb : bitSlot b = pick E r t j) :
    price E r t (bitCol b) * (side E (rowLevel r) / primeBase E ^ j)^2
      ≤ (expU 9)⁻¹ := by
  have bp : 0 < primeBase E ^ j := by
    have p : 0 < primeBase E := by trop
    standardize with p; exact pow_pos p _
  have pp := price_pos E r t (bitCol b)
  have s : 0 < side E (rowLevel r) := by trop
  rw [← Log.le (mul_pos pp (sq_pos_of_pos (div_pos s bp))) (by trop),
      Log.mul pp (sq_pos_of_pos (div_pos s bp)), Log.sq, Log.div s bp, Log.pow,
      ← primeLog, Log.inv, log_expU, price, colScale_bit, hb]
  rw [Log.div (rowPrice_pos ..) (by trop), Log.sq, log_slotScale, slotLog,
    rowPrice_visible, Log.div (visible_pos ..) (sq_pos_of_pos s), Log.sq]
  change _ ≤ -noiseCut
  cash [pick_close E r t j h, show 1 + 2*primeLog E ≤ noiseCut by trop]

end OAI.NumberTheory.RankCircuits.Ramp
