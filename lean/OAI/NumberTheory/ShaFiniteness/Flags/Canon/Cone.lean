module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canon.Full
import OAI.NumberTheory.HeckeWeil.AR.WBT
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cone on the finite-distance component

Scaling the score parameter gives homotheties, by scaling of calls.
To see radiality, cut inequalities and length equality suffice: if two flags
both dominate U at (respective) levels a,b, the shifted meet dominates U
at level 0, hence by monotonicity of chords so does the chord of the two
shifted flags. In particular for a chord out of zero with parameter t>0,
the chord point dominates the t-rescaling, but lengths agree.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.AR.ELat
open scoped ENNReal

namespace OAI.NumberTheory.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

namespace First

variable {s : ℝ}

theorem rescaleInt (hs : 0 < s) (x : First L) :
    Integrable (tailLen (fun t => x (t / s))) ∧
      (∫ t, tailLen (fun t => x (t / s)) t) = s * x.trace := by
  have e : tailLen (fun t => x (t / s)) = fun t => tailLen x (t / s) := by
    funext t
    simp [tailLen, div_le_iff₀ hs]
  rw [e]
  exact ⟨x.int.comp_div hs.ne', by
    rw [Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul]; rfl⟩

def scale (hs : 0 < s) (x : First L) : First L where
  atLevel t := x (t / s)
  anti := fun _ _ h => x.anti (by gcongr)
  left t := (x.left _).comp (f := fun u => u/s) (s := Iic t)
    (continuousWithinAt_id.div_const _)
    (fun u h => show u/s ≤ t/s from div_le_div_of_nonneg_right h hs.le)
  int := (rescaleInt hs x).1

theorem trace_scale (hs : 0 < s) (x : First L) : (scale hs x).trace = s * x.trace :=
  (rescaleInt hs x).2

theorem scale_zero (hs : 0 < s) : scale hs (0 : First L) = 0 := by
  ext t
  simp [scale, zero_apply, div_le_iff₀ hs]

private theorem eGap_trace (x y : First L) :
    eGap x y = ENNReal.ofReal (x.trace - (x ⊓ y).trace) := by
  rw [← eGap_inf]
  exact penalty_of_le inf_le_left

theorem eGap_scale (hs : 0 < s) (x y : First L) :
    eGap (scale hs x) (scale hs y) = ENNReal.ofReal s * eGap x y := by
  rw [eGap_trace, show scale hs x ⊓ scale hs y = scale hs (x ⊓ y) from rfl,
    trace_scale, trace_scale, ← mul_sub, ENNReal.ofReal_mul hs.le, eGap_trace]

theorem eCall_scale (hs : 0 < s) (x y : First L) (a : ℝ) :
    eCall (scale hs x) (scale hs y) (s*a) = ENNReal.ofReal s * eCall x y a := by
  have h : move (scale hs x) (s*a) = scale hs (move x a) := by
    ext t
    change x ((t-s*a)/s) = x (t/s - a)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  rw [eCall, h, eGap_scale, eCall]

variable [ExtendedAPI.{u}]

private theorem eD_scale_le (hs : 0 < s) (x y : First L) :
    eD (scale hs x) (scale hs y) ≤ ENNReal.ofReal s * eD x y :=
  eD_le_of_calls hs (fun _ _ => (eCall_scale ..).le) (fun _ _ => (eCall_scale ..).le)

theorem eD_scale (hs : 0 < s) (x y : First L) :
    eD (scale hs x) (scale hs y) = ENNReal.ofReal s * eD x y := by
  apply le_antisymm (eD_scale_le ..)
  have h := eD_scale_le (inv_pos.mpr hs) (scale hs x) (scale hs y)
  have e (x : First L) : scale (inv_pos.mpr hs) (scale hs x) = x := by
    ext t
    change x (t/s⁻¹/s) = x t
    rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hs.ne']
  rw [e,e] at h
  refine (mul_le_mul_right h (ENNReal.ofReal s)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_mul]

end First

abbrev Space (L : Type u) [RankLat L] := Part (0 : First L)

variable [ExtendedAPI.{u}]

namespace Space

private theorem trace_sub {x y : Space L} (h : x ≤ y) :
    len y - len x = y.val.trace - x.val.trace := by
  rw [← First.eGap_toReal (Part.le_iff_val.mp h), Part.eGap_val,
    ENNReal.toReal_ofReal (gap_nonneg ..), gap_of_ge h]

theorem len_trace (x : Space L) : len x = x.val.trace := by
  have h := trace_sub (inf_le_left (a := x) (b := 0))
  have k := trace_sub (inf_le_right (a := x) (b := 0))
  -- cancel against common lower bound
  conv_lhs at k => lhs; rw [len_zero]
  conv_rhs at k => lhs; rw [Part.val_zero, First.trace_zero]
  linarith

variable {s t : ℝ}

def posScale (hs : 0 < s) (x : Space L) : Space L :=
  ⟨First.scale hs x.val, by
    have h := First.eD_scale hs x.val 0
    rw [First.scale_zero] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.near⟩

theorem posScale_zero (hs : 0 < s) : posScale hs (0 : Space L) = 0 := by
  apply ELat.Part.ext
  simp [posScale, First.scale_zero]

theorem posScale_one (x : Space L) : posScale one_pos x = x := by
  ext u
  simp [posScale, First.scale]

theorem posScale_mul (hs : 0 < s) (ht : 0 < t) (x : Space L) :
    posScale (mul_pos hs ht) x = posScale hs (posScale ht x) := by
  ext u
  simp [posScale, First.scale, div_div]

theorem dist_posScale (hs : 0 < s) (x y : Space L) :
    dist (posScale hs x) (posScale hs y) = s * dist x y := by
  rw [dist_edist, ← Part.eD_val]
  change (eD (First.scale hs x.val) (First.scale hs y.val)).toReal = _
  rw [First.eD_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, Part.eD_val, ← dist_edist]

theorem size_posScale (hs : 0 < s) (x : Space L) :
    size (posScale hs x) = s * size x := by
  simpa only [size, posScale_zero] using dist_posScale hs x 0

open scoped unitInterval

private theorem chord_cut_le (x y : Space L) (a b : ℝ) (r : I) :
    x.val a ⊓ y.val b ≤ (chord x y r).val ((1-r.val)*a + r.val*b) := by
  have h := chord_mono (inf_le_left (a := shift x (-a)) (b := shift y (-b)))
    (inf_le_right (a := shift x (-a)) (b := shift y (-b))) r
  rw [chord_same, chord_shift, Part.le_iff_val, Part.val_inf, Part.val_shift,
    Part.val_shift, Part.val_shift] at h
  have h0 := h 0
  change x.val (0 - -a) ⊓ y.val (0 - -b) ≤
    (chord x y r).val (0 - ((1-r.val) * -a + r.val * -b)) at h0
  simpa only [mul_neg, ← neg_add, sub_neg_eq_add, zero_add] using h0

theorem posScale_chord (r : I) (hr : 0 < (r : ℝ)) (x : Space L) :
    posScale hr x = chord 0 x r := by
  apply eq_of_len_eq
  · rw [Part.le_iff_val]
    intro t
    have h := chord_cut_le 0 x 0 (t / r) r
    rw [Part.val_zero, First.zero_apply, ite_eq_left le_rfl, top_inf_eq,
      mul_zero, zero_add, mul_div_cancel₀ _ hr.ne'] at h
    exact h
  · rw [len_chord, len_zero, mul_zero, zero_add, len_trace, len_trace]
    exact First.trace_scale hr _

def expand (s : ℝ) (x : Space L) : Space L :=
  if hs : 0 < s then posScale hs x else 0

@[simp] theorem expand_zero (s : ℝ) : expand s (0 : Space L) = 0 := by
  simp [expand, posScale_zero]

theorem expand_mul (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Space L) :
    expand (s*t) x = expand s (expand t x) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [expand]
  rcases ht.eq_or_lt with rfl|ht
  · simp [expand, hs, posScale_zero]
  simp [expand, hs, ht, mul_pos hs ht, posScale_mul]

theorem dist_expand_of_le (hs : 0 ≤ s) (hst : s ≤ t) (x : Space L) :
    dist (expand s x) (expand t x) = |s - t| * size x := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have ht := hs.trans_lt hst
  rcases hs.eq_or_lt with rfl|hs
  · rw [dist_comm]
    simpa [expand, ht, size] using size_posScale ht x
  let r : I := ⟨s/t, (div_pos hs ht).le, (div_le_one ht).mpr hst.le⟩
  have hr : 0 < (r:ℝ) := div_pos hs ht
  have e : (r:ℝ) * t = s := div_mul_cancel₀ s ht.ne'
  rw [← e, expand_mul hr.le ht.le]
  simp only [expand, hr, ht, dite_true]
  rw [posScale_chord, dist_chord_right, dist_comm 0]
  change _ * size (posScale ht x) = _
  rw [size_posScale]
  ring

instance : BTCone (Space L) where
  toBT := inferInstance
  dil := expand
  dil_nonpos h _ := dite_eq_right h.not_gt
  dil_one x := by simp [expand, posScale_one]
  dil_mul := expand_mul
  dist_dil {t} ht x y := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [expand]
    · simp [expand, ht, dist_posScale]
  dist_dil_self {t s} ht hs x := by
    rcases le_total t s with h|h
    · exact dist_expand_of_le ht h x
    rw [dist_comm, abs_sub_comm]
    exact dist_expand_of_le hs h x
  dil_mono t := by
    intro x y h
    by_cases ht : 0 < t
    · rw [expand, expand, dite_eq_left ht, dite_eq_left ht, Part.le_iff_val]
      exact fun u => Part.le_iff_val.mp h (u/t)
    · simp [expand, ht]

theorem dil_apply (hs : 0 < s) (x : Space L) (u : ℝ) :
    (dil s x).val u = x.val (u/s) := by
  change (expand s x).val u = _
  rw [expand, dite_eq_left hs]
  rfl

end Space
end OAI.NumberTheory.ShaFiniteness.FrameFlags
