module
public import OAI.NumberTheory.RankCircuits.Igneous.Deck

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

@[internal] def tau (s : BitSlot) : ℝˢ := (hval s : ℝˢ) - 1

@[scoped trop_trigger tau] theorem tau_range (s : BitSlot) :
    -1 ≤ tau s ∧ tau s ≤ 2 * W := by
  rw [← widthCount_cast]
  standardize
  have h := s.isLt
  constructor
  · exact neg_le_sub_iff_le_add.mpr (by simp)
  · exact sub_le_iff_le_add.mpr (by exact_mod_cast Nat.le_of_lt_succ h)

@[internal] def slotLog (s : BitSlot) : ℝˢ := (5*W + tau s - noiseCut) / 2

@[internal] def slotScale (s : BitSlot) : ℝˢ := hexp (slotLog s)

@[internal] def colScale (c : Col) : ℝˢ :=
  ★[w := W, p := noiseCut](
    Sum.elim (fun _ => 1)
      (fun b => Real.exp ((5*w + ((b.1.val : ℝ) - 1) - p) / 2)) c)

@[simp] theorem colScale_mark (k : Marker) : colScale (markCol k) = 1 := by
  standardize; rfl

@[simp] theorem colScale_bit (b : Bit) : colScale (bitCol b) = slotScale (bitSlot b) := by
  standardize; rfl

@[scoped trop_trigger slotLog] theorem slotLog_bound (s : BitSlot) :
    W ≤ slotLog s ∧ slotLog s ≤ 4*W := by
  have lo : 1 + noiseCut ≤ W := by trop
  have hi : 0 ≤ noiseCut := by trop
  unfold slotLog
  obtain ⟨_,_⟩ := tau_range s
  constructor <;> linarith

@[scoped trop_trigger hlog] theorem log_slotScale (s : BitSlot) :
    hlog (slotScale s) = slotLog s := by standardize; exact Real.log_exp _

@[scoped trop_trigger slotScale] theorem slotScale_size (s : BitSlot) :
    0 < slotScale s ∧ 1 ≺ₐ[expU 1022] slotScale s ∧
    1 ≺ₐ[slotScale s] expU 1024 := by
  have p : 0 < slotScale s := by standardize; exact Real.exp_pos _
  refine ⟨p, log_gap_lt (by trop) p ?_ ?_ ?_, log_gap_lt p (by trop) ?_ ?_ ?_⟩ <;>
    simp only [log_slotScale, log_expU, Nat.reduceAdd] <;> trop

@[scoped trop_trigger colScale] theorem colScale_size (c : Col) :
    1 ≤ colScale c ∧ 1 ≺ₐ[colScale c] expU 1024 := by
  rcases col_cases c with ⟨k,rfl⟩ | ⟨b,rfl⟩
  · rw [colScale_mark]; trop
  · rw [colScale_bit]; trop

@[internal] def boost (h : Hy Bool) : ℝˢ :=
  if h = std true then anchorFreq * shearBase ^ 2 else 1

@[simp] theorem boost_true :
    boost (std true) = anchorFreq * shearBase ^ 2 := ite_eq_left rfl

@[simp] theorem boost_false : boost (std false) = 1 := by
  standardize; simp

@[scoped trop_trigger boost] theorem boost_size (h : Hy Bool) :
    1 ≤ boost h ∧ 1 ≺ₐ[boost h] expU 5120 := by
  unfold boost; split <;> trop

theorem clock_bound {t : ℝˢ} (ht : |t| ≤ clockCap) :
    0 < hexp t ∧ hexp t ≤ expU 4095 ∧ (hexp t)⁻¹ ≤ expU 4095 := by
  have e : clockCap = U ^ (4095+1) := (pow_mul U 1024 4).symm
  rw [e] at ht
  unfold expU
  standardize with ht
  exact ⟨Real.exp_pos _, Real.exp_le_exp_of_le (abs_le.mp ht).2,
    Real.exp_neg _ ▸ Real.exp_le_exp_of_le (neg_le.mp (abs_le.mp ht).1)⟩

variable (E : EC.Env)

@[internal] def depthRate (i : Level) : ℝˢ := hsqrt (cut E i)

@[scoped trop_trigger depthRate] theorem depthRate_size (i : Level) :
    1 ≤ depthRate E i ∧ depthRate E i ^ 2 = cut E i := by
  standardize
  exact ⟨Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos _)),
    Real.sq_sqrt (Nat.cast_nonneg _)⟩

theorem depthRate_pow (i : Level) :
    depthRate E i = (step E) ^ (6 * hval i) := by
  standardize
  rw [Rack.cut, Nat.cast_pow, show 12 = 2 * 6 from rfl, mul_assoc, pow_mul']
  exact Real.sqrt_sq (by positivity)

variable (r : Row) (t : ℝˢ)

@[internal, trop_unfold] def rowRate : ℝˢ :=
  master E * depthRate E (rowLevel r) * boost (rowBit r) * hexp t

@[internal, trop_unfold] def visibleRate : ℝˢ :=
  rowRate E r t / cut E (rowLevel r) ^ 2

@[internal, trop_unfold] def rowPrice : ℝˢ :=
  rowRate E r t / master E ^ 2

@[internal, trop_unfold] def price (c : Col) : ℝˢ :=
  rowPrice E r t / colScale c ^ 2

@[simp] theorem price_mark (k : Marker) : price E r t (markCol k) = rowPrice E r t := by
  simp [price]

theorem rowPrice_visible :
    rowPrice E r t = visibleRate E r t / side E (rowLevel r) ^ 2 := by
  rw [visibleRate, rowPrice, ← side_cut E (rowLevel r), mul_comm (side ..),
    mul_pow, div_div]

theorem rowRate_pos : 0 < rowRate E r t := by
  have : 0 < hexp t := by standardize; exact Real.exp_pos _
  trop

theorem rowPrice_pos : 0 < rowPrice E r t := by trop [rowRate_pos E r t]
theorem price_pos (c : Col) : 0 < price E r t c := by trop [rowRate_pos E r t]

example (ht : |t| ≤ clockCap) (c : Col) :
    price E r t c ≺ₐ[S] 1 := by trop [clock_bound ht]

example (ht : |t| ≤ clockCap) :
    master E ≺ₐ[S] visibleRate E r t ^ 2 := by trop [clock_bound ht]

end OAI.NumberTheory.RankCircuits.Igneous
