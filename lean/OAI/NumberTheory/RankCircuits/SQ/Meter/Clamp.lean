/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Cut
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Span

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {r : ℝˢ}
variable (s : Span G (-r) r) (Y X : V.Flag)

def lower := Y.shift (-r) s.lo
def upper := Y.shift r s.hi

/-- Clamp X to a band around Y. -/
def clamp := (X ⊓ s.upper Y) ⊔ s.lower Y

/-- Signed mean displacement. -/
def swing := (s.clamp Y X).ntr - Y.ntr

@[legal] theorem legal_lower : Legal (@lower G _ C) := by unfold lower; legal
@[legal] theorem legal_upper : Legal (@upper G _ C) := by unfold upper; legal
@[legal] theorem legal_clamp : Legal (@clamp G _ C) := by unfold clamp; legal
@[legal] theorem legal_swing : Legal (@swing G _ C) := by unfold swing; legal

include s in theorem nonneg : 0 ≤ r := by cash only [s.le]
include s in theorem res_nonneg : 0 ≤ G.res r := by xrtrop only [s.hi,s.nonneg]

theorem low : s.lower Y ≤ Y :=
  fun _ => by rw [lower,Flag.cut_shift]; exact Y.antitone (by cash only [s.nonneg])

theorem high : Y ≤ s.upper Y :=
  fun _ => by rw [upper,Flag.cut_shift]; exact Y.antitone (by cash only [s.nonneg])

theorem order : s.lower Y ≤ s.upper Y := (s.low Y).trans (s.high Y)

theorem under : s.lower Y ≤ s.clamp Y X := le_sup_right
theorem over_clamp : s.clamp Y X ≤ s.upper Y :=
  sup_le inf_le_right (s.order Y)

theorem nudged : (s.clamp Y X).Nudged Y r :=
  Flag.Nudged.of_bracket (s.under Y X) (s.over_clamp Y X)

theorem swing_bound : |s.swing Y X| ≤ G.res r := by
  apply (Flag.abs_ntr_sub_le_nd₁ ..).trans
  rw [Flag.nd₁_eq,div_le_iff₀ V.volumeUnit_pos]
  have h := (s.nudged Y X).d₁ s.hi
  rw [max_eq_left s.res_nonneg] at h
  exact h.trans (mul_le_mul_of_nonneg_left V.dim_le_volumeUnit s.res_nonneg)

theorem clamp_of {Y X : V.Flag} (h : X.Nudged Y r) : s.clamp Y X = X := by
  rw [clamp,upper,lower,inf_eq_left.mpr (h.le_shift s.hi),sup_eq_left.mpr (h.symm.shift_le s.hi)]

theorem nudged_of_box {Y X : V.Flag} {a b : ℝˢ}
    (x : X.box a) (y : Y.box b) (le : a+b ≤ r) :
    X.Nudged Y r := by
  constructor
  · intro t
    rcases le_or_gt t a with e|e
    · rw [y.low (by cash only [le,e])]; exact le_top
    · rw [x.high e]; exact bot_le
  · intro t
    rcases le_or_gt t b with e|e
    · rw [x.low (by cash only [le,e])]; exact le_top
    · rw [y.high e]; exact bot_le

/-- Scalar estimate for Huber. -/
private theorem sq_hinge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x t : K) :
    max x 0 ^ 2 + 2*t*max x 0 ≤ max (x+t) 0 ^ 2 := by
  cash

theorem tilt (t : ℝˢ) (m : G.Mod t) :
    huber (X.shift t m) Y (G.res r) ≤
      huber X Y (G.res r) + G.res t * s.swing Y X + G.res t ^ 2 / 2 := by
  have le : G.res t ^ 2/2 * V.unitView.mass ≤ G.res t ^ 2/2 :=
    mul_le_of_le_one_right (by positivity) V.mass_unitView_le
  refine le_trans ?_ (add_le_add le_rfl le)
  unfold huber swing clamp upper lower Flag.ntr Flag.nd Flag.ntail
  simp only [Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,G.res_neg]
  flat X.unitPt Y.unitPt with x y
  rw [show max (min x (y + G.res r)) (y + -G.res r) =
        x - max (x-y + -G.res r) 0 + max (y-x + -G.res r) 0 by cash only [s.res_nonneg],
      show x + G.res t - y + -G.res r = (x-y + -G.res r) + G.res t by ring,
      show y - (x + G.res t) + -G.res r = (y-x + -G.res r) + -(G.res t) by ring]
  linear_combination
    (sq_hinge (x-y + -G.res r) (G.res t) + sq_hinge (y-x + -G.res r) (-G.res t))/2

end OAI.NumberTheory.RankCircuits.SQ.Meter.Span
