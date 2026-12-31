module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.Combinatorics.Langlands.GapSup
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# Display and fee

The precision metrics used by slicing and weaving. Closeness of
displays is checked at the full working width after lowering by
the correction (which includes a cap allowance). The lowering
always goes down, which controls further cropping costs even
though the stages themselves perform calculations on the *un*
lowered displays.

We normalize fees to add under tensor. Fees are large (but
explicit rebate), so only differences are controlled.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Combinatorics.Langlands Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory Set

structure Playbill (Y : Type) where
  display : Y
  fee : ℝ

variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y] {o x y : Y} {r R e : ℝ}

def Playbill.lower (A : Playbill Y) (d : ℝ) : Playbill Y :=
  ⟨shift A.display (-d), A.fee⟩

def Playbill.cost (A : Playbill Y) (r : ℝ) (g : Y) := gap A.display g + r * A.fee

structure Thin (R r : ℝ) (o x : Y) : Prop where
  le : x ≤ o
  tail : (displacement o x).real (Ioi (-R)) ≤ r

/-- Closeness from the width-`R` clipping floor or higher.
Measure display error in r-units, fees directly. -/
structure Close (R r e : ℝ) (o : Y) (A B : Playbill Y) : Prop where
  forward : gap A.display (B.display ⊔ shift o (-R)) ≤ r*e
  backward : gap B.display (A.display ⊔ shift o (-R)) ≤ r*e
  fee : |A.fee - B.fee| ≤ e

lemma Thin.nonneg (h : Thin R r o x) : 0 ≤ r := measureReal_nonneg.trans h.tail

lemma Thin.secant (hx : x ≤ o) {l : ℝ} (hl : 0 < l)
    (h : gap x (shift o (-R-l)) - gap x (shift o (-R)) ≤ r*l) :
    Thin R r o x := by
  have k := (callSecants_callPayoff (integrable_displacement o x) (sub_lt_self (-R) hl)).2
  rw [callPayoff_displacement, callPayoff_displacement, sub_sub_cancel] at k
  exact ⟨hx, le_of_mul_le_mul_right (by linarith only [h,k]) hl⟩

lemma Thin.lower (h : Thin R r o x) {d} (hd : 0 ≤ d) :
    Thin R r o (shift x (-d)) := by
  refine ⟨(shift_le _ (neg_nonpos.mpr hd)).trans h.le, ?_⟩
  rw [← shift_zero o, displacement_shift_shift, Measure.real, Measure.map_apply (by fun_prop)
    measurableSet_Ioi]
  exact (measureReal_mono (by
    intro x hx
    change -R < x + _ at hx
    exact lt_of_lt_of_le hx (by linarith only [hd]))).trans h.tail

variable {A B D : Playbill Y}

lemma Close.symm (h : Close R r e o A B) : Close R r e o B A :=
  ⟨h.backward, h.forward, (abs_sub_comm ..).trans_le h.fee⟩

lemma Close.refl (R r) (o : Y) (A : Playbill Y) : Close R r 0 o A A :=
  ⟨by simp, by simp, by simp⟩

lemma Close.difference (h : Close R r e o A B) {g} (hg : shift o (-R) ≤ g) :
    gap A.display g - gap B.display g ≤ r*e := by
  rw [sub_le_iff_le_add]
  exact (gap_mono_left le_sup_left g).trans ((gap_chain ..).trans_le
    (add_le_add ((gap_anti_right (sup_le_sup le_rfl hg) _).trans h.forward) le_rfl))

lemma Close.cost (h : Close R r e o A B) (hr : 0 ≤ r)
    {g} (hg : shift o (-R) ≤ g) :
    |A.cost r g - B.cost r g| ≤ 2*(r*e) := by
  rw [Playbill.cost,Playbill.cost, add_sub_add_comm, ← mul_sub, two_mul]
  refine (abs_add_le ..).trans (add_le_add (abs_sub_le_iff.mpr ⟨h.difference hg,
    h.symm.difference hg⟩) ?_)
  rw [abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left h.fee hr

lemma Close.of_cost (hr : 0 < r) {d : ℝ} (h : 2*d ≤ r*e)
    (w : ∀ g, shift o (-R) ≤ g → |A.cost r g - B.cost r g| ≤ d) :
    Close R r e o A B := by
  unfold Playbill.cost at w
  have f := w (A.display ⊔ B.display ⊔ shift o (-R)) le_sup_right
  rw [gap_eq_zero.mpr (le_sup_left.trans le_sup_left),
      gap_eq_zero.mpr (le_sup_right.trans le_sup_left),
      zero_add,zero_add,abs_le] at f
  constructor
  · have i := w (B.display ⊔ shift o (-R)) le_sup_right
    rw [gap_eq_zero.mpr le_sup_left, abs_le] at i
    linarith only [i.2,f.1,h]
  · have i := w (A.display ⊔ shift o (-R)) le_sup_right
    rw [gap_eq_zero.mpr le_sup_left, abs_le] at i
    linarith only [i.1,f.2,h]
  · apply le_of_mul_le_mul_left _ hr
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub, abs_le]
    constructor <;> linarith only [f.1,f.2,h]

lemma Close.trans {e'} (h : Close R r e o A B) (k : Close R r e' o B D) :
    Close R r (e+e') o A D where
  forward := by
    rw [mul_add]
    exact (sub_le_iff_le_add.mp (h.difference le_sup_right)).trans (add_le_add le_rfl k.forward)
  backward := by
    rw [add_comm, mul_add]
    exact (sub_le_iff_le_add.mp (k.symm.difference le_sup_right)).trans
      (add_le_add le_rfl h.backward)
  fee := (abs_sub_le ..).trans (add_le_add h.fee k.fee)

lemma Close.mono {e'} (h : Close R r e o A B) (hr : 0 ≤ r) (he : e ≤ e') :
    Close R r e' o A B :=
  ⟨h.forward.trans (by gcongr), h.backward.trans (by gcongr), h.fee.trans he⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
