module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Choices of the moving frame

 For the convenience of specifying exactly
the same frame across applications, we fix here a canonical digit-rounded
frame. Compare K-Light tick (different normalization), and for the same
rounding at positive k also CurvePeriods.Count.radius_bounds; here use Mathlib's
`Int.log`.

We give also comparison to any choice within constant multiples, using
the Firefly growth calculus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix Filter
open scoped Topology

variable {Ω I : Type*} {u : Ultrafilter Ω}

/-- Unrounded moving weight factor. -/
def factor (k : ℝ) (w : ℤ) : ℝ := Real.exp (-(w:ℝ) / 2 * Real.log k)

def scaleD [DecidableEq I] (d : I → ℝ) : Matrix I I ℂ :=
  diagonal fun i => d i

lemma realD_eq [DecidableEq I] (k : ℝ) (w : I → ℤ) :
    realD k w = scaleD (fun i => factor k (w i)) := rfl

lemma factor_pos (k w) : 0 < factor k w := Real.exp_pos _
lemma factor_zero (k) : factor k 0 = 1 := by simp [factor]
lemma factor_rpow {k : ℝ} (hk : 0 < k) (w : ℤ) : factor k w = k ^ (-(w:ℝ)/2) := by
  rw [Real.rpow_def_of_pos hk, factor, mul_comm]

section Offset
variable [Digit]

/-- Exponent chosen by rounding down; tick is the actual factor. -/
def offset (k : ℝ) (w : ℤ) : ℤ := Int.log Digit.val (factor k w)

def roundD [DecidableEq I] (k : ℝ) (w : I → ℤ) : Matrix I I ℂ :=
  scaleD (fun i => tick (offset k (w i)))

lemma offset_zero (k : ℝ) : offset k 0 = 0 := by simp [offset, factor_zero]

lemma tick_offset_le (k w) : tick (offset k w) ≤ factor k w :=
  Int.zpow_log_le_self Digit.prime.one_lt (factor_pos k w)

lemma lt_val_mul_tick_offset (k w) :
    factor k w < Digit.val * tick (offset k w) := by
  rw [mul_comm, ← tick_one, ← tick_add]
  exact Int.lt_zpow_succ_log_self Digit.prime.one_lt _

lemma offset_eq_floor (k : ℝ) (w : ℤ) :
    offset k w = ⌊-(w:ℝ) / 2 * Real.log k / Real.log Digit.val⌋ := by
  rw [offset, ← Real.floor_logb_natCast (factor_pos k w).le,
    Real.logb, factor, Real.log_exp]

end Offset

/-- Moving diagonal entries within constant factors of the canonical
unrounded factors (positive on a large set). -/
def ComparableFrames (K : LogScale u) (w : I → ℤ) (d : Ω → I → ℝ) : Prop :=
  ∃ C, 0 < C ∧ ∀ᶠ ω in u, ∀ i, d ω i ≤ C * factor (K.height ω) (w i) ∧
    factor (K.height ω) (w i) ≤ C * d ω i

namespace ComparableFrames

variable {K : LogScale u} {w : I → ℤ} {d : Ω → I → ℝ}

lemma unrounded (K : LogScale u) (w : I → ℤ) :
    ComparableFrames K w (fun ω i => factor (K.height ω) (w i)) :=
  ⟨1, one_pos, .of_forall fun _ _ => by simp⟩

lemma rounded [Digit] (K : LogScale u) (w : I → ℤ) :
    ComparableFrames K w (fun ω i => tick (offset (K.height ω) (w i))) := by
  have h : (1:ℝ) < Digit.val := by exact_mod_cast Digit.prime.one_lt
  refine ⟨Digit.val, one_pos.trans h, .of_forall fun _ _ => ⟨?_, (lt_val_mul_tick_offset ..).le⟩⟩
  exact (tick_offset_le ..).trans (le_mul_of_one_le_left (factor_pos ..).le h.le)

lemma pos (hd : ComparableFrames K w d) : ∀ᶠ ω in u, ∀ i, 0 < d ω i := by
  obtain ⟨C,hC,h⟩ := hd
  exact h.mono fun _ hω i => pos_of_mul_pos_right ((factor_pos ..).trans_le (hω i).2) hC.le

end ComparableFrames

/-- The germ moving frame for factors d. -/
def gauge [DecidableEq I] (u : Ultrafilter Ω) (d : Ω → I → ℝ) :=
  matrixGerm u (fun ω => scaleD (d ω))

lemma gauge_factor [DecidableEq I] (K : LogScale u) (w : I → ℤ) :
    gauge u (fun ω i => factor (K.height ω) (w i)) = tilt K w := rfl

variable [Fintype I] [DecidableEq I]

lemma scaleD_unit {d : I → ℝ} (hd : ∀ i, 0 < d i) : IsUnit (scaleD d) := by
  rw [isUnit_iff_isUnit_det, scaleD, det_diagonal]
  simp [Finset.prod_eq_zero_iff, (hd _).ne']

lemma scaleD_div {d : I → ℝ} (hd : ∀ i, 0 < d i) (c : I → ℝ) :
    (scaleD d)⁻¹ * scaleD c = scaleD (fun i => c i / d i) := by
  have e : scaleD c = scaleD d * scaleD (fun i => c i / d i) := by
    rw [scaleD, scaleD, scaleD, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (hd i).ne']
  rw [e, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (scaleD_unit hd))]

namespace ComparableFrames

variable {K : LogScale u} {w : I → ℤ} {d c : Ω → I → ℝ}

lemma unit (hd : ComparableFrames K w d) : IsUnit (gauge u d) :=
  isUnit_flicker.mpr (hd.pos.mono fun _ => scaleD_unit)

lemma ratio (hd : ComparableFrames K w d) (hc : ComparableFrames K w c) :
    K.log.All .sub ((gauge u d)⁻¹ * gauge u c) := by
  unfold gauge
  rw [← flicker_inv, ← matrixGerm_mul, matrixGerm_congr (hd.pos.mono fun ω h => scaleD_div h (c ω))]
  unfold scaleD
  rw [flicker_diagonal]
  apply all_diagonal
  have dpos := hd.pos
  have cpos := hc.pos
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨C,hC,hc⟩ := hc
  intro i
  unfold fuseVec
  apply LogScale.sub_of_bounded _ (C * D)
  filter_upwards [hd,hc,dpos,cpos] with ω hd' hc' dp cp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (cp i) (dp i)),
    div_le_iff₀ (dp i), mul_assoc]
  exact (hc' i).1.trans (mul_le_mul_of_nonneg_left (hd' i).2 hC.le)

lemma ratio_tilt (hd : ComparableFrames K w d) :
    K.log.All .sub ((tilt K w)⁻¹ * gauge u d) ∧
      K.log.All .sub ((gauge u d)⁻¹ * tilt K w) :=
  ⟨(unrounded K w).ratio hd, hd.ratio (unrounded ..)⟩

lemma mild (hd : ComparableFrames K w d) :
    K.log.All .mild (gauge u d) ∧ K.log.All .mild (gauge u d)⁻¹ := by
  refine ⟨?_,?_⟩
  · simpa only [mul_nonsing_inv_cancel_left _ _ (tilt_det ..)]
      using (mild_tilt K w).mul hd.ratio_tilt.1.toMild
  · simpa only [mul_nonsing_inv_cancel_right _ _ (tilt_det ..)]
      using hd.ratio_tilt.2.toMild.mul (mild_tilt_inv K w)

lemma feasible (hd : ComparableFrames K w d) {ξ : Splits} {r : Fin 3}
    {M : Matrix I I (UltraGerm u ℂ)}
    (hm : Thin K ξ r ((gauge u d)⁻¹ * M)) (hi : Thin K ξ r (M⁻¹ * gauge u d)) :
    Feasible K ξ r w M := by
  have hu := (isUnit_iff_isUnit_det _).mp hd.unit
  constructor
  · simpa only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu] using
      (Thin.of_sub hd.ratio_tilt.1).mul hm
  · simpa only [← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hu] using
      hi.mul (Thin.of_sub hd.ratio_tilt.2)

end ComparableFrames

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
