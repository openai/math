module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exposure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests

/-!
# Moving lenses and intersections

An intersection of two specialized cuts stays embedded when lengthening
the window. If the whole lens stays constant in length, so does this
intersection.

Width change is simpler when broad jointly: at a shuttle for the joined
aperture, intersections are automatically preserved.

Here we give duration lemmas, and the physical lens size in a setting
on the low deck.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

variable {R : Arith} {K : Sky} {k : Seat R K}

namespace Seat.Station

variable {p : Nat.Primes} (st : k.Station p) (C : R.Bundle) (w : ℝ)
variable {a a' : ℝ} (ha : a' ≤ a) (b : ℝ)

include st ha

theorem inf_sp (X Y) :
    k.slide C w p a b a' b (k.sp C w p a b X ⊓ k.sp C w p a b Y) =
      (k.sp C w p a' b X ⊓ k.sp C w p a' b Y) ⊓ k.slide C w p a b a' b ⊤ := by
  rw [(k.fast_slide _ _ _ ha _ ⊤).inf le_top le_top,
    st.slide_sp _ _ ha le_rfl, st.slide_sp _ _ ha le_rfl, inf_inf_inf_comm, inf_idem]

theorem slide_aper_le (F) :
    k.slide C w p a b a' b (k.aper C w p a b F) ≤ k.aper C w p a' b F := by
  rw [aper, st.slide_sp _ _ ha le_rfl]
  exact inf_le_left

end Seat.Station

namespace Shot.Setting

open Seat _root_.MeasureTheory

variable {s : Side} {d : Shot} {X Y : Shape K} {w t t' : ℝ}
variable (h : d.Setting k s X Y w t) (law : k.Laws) (C : R.Bundle)

include h law

theorem retained : d.p ∈ k.m.retained := law.retained h.aims.valid.1

theorem stop : k.Station d.p := law.station (h.retained law)

theorem elength (e : k.P.Eval d.p) :
    e.elength (k.lens C w d.p (-t) 0 (s.form X.thick) (s.form Y.thick)) =
      k.contact d.p (d.offset s) e (s.form X.thick) (s.form Y.thick) * C.rank :=
  law.lens C (h.retained law) (h.aims.form s) h.broad.le (by simpa using h.tall e)

theorem slide_lens (le : t ≤ t') :
    k.slide C w d.p (-t) 0 (-t') 0
      (k.lens C w d.p (-t) 0 (s.form X.thick) (s.form Y.thick)) =
      k.lens C w d.p (-t') 0 (s.form X.thick) (s.form Y.thick) := by
  apply eq_of_le_of_rk_ge
  · unfold Seat.lens aper
    rw [(h.stop law).inf_sp _ _ (neg_le_neg le)]
    exact inf_le_left
  · rw [(k.fast_slide _ _ _ (neg_le_neg le) _ _).rank]
    rw [← (h.stop law).integral_elength, ← (h.stop law).integral_elength]
    simp_rw [(h.enlarge le_rfl le).elength law, h.elength law]
    exact le_rfl

theorem lens_stays (le : t ≤ t') :
    k.lens C w d.p (-t') 0 (s.form X.thick) (s.form Y.thick) ≤
      k.slide C w d.p (-t) 0 (-t') 0 ⊤ := by
  rw [← h.slide_lens law C le]
  exact (k.ferry_slide ..).mono le_top

theorem slide_sp_pair (le : t ≤ t') {x y}
    (hx : x ≤ k.slot C w (s.form X.thick))
    (hy : y ≤ k.slot C w (s.form Y.thick)) :
    k.slide C w d.p (-t) 0 (-t') 0
      (k.sp C w d.p (-t) 0 x ⊓ k.sp C w d.p (-t) 0 y) =
      k.sp C w d.p (-t') 0 x ⊓ k.sp C w d.p (-t') 0 y := by
  have st := h.stop law
  rw [st.inf_sp _ _ (neg_le_neg le)]
  apply inf_eq_left.mpr
  exact le_trans (inf_le_inf (st.sp_mono _ _ _ _ hx) (st.sp_mono _ _ _ _ hy))
    (h.lens_stays law C le)

end Shot.Setting

namespace Shot.Setting

open _root_.MeasureTheory

variable {d : Shot} {X Y : Shape K} {w t : ℝ}

theorem rk_lens (h : d.Setting k .low X Y w t) (law : k.Laws) (C : R.Bundle) :
    rk (k.lens C w d.p (-t) 0 X.thick Y.thick) = d.area X Y * C.rank := by
  change rk (k.lens C _ _ _ _ (Side.low.form X.thick) (Side.low.form Y.thick)) = _
  rw [← (h.stop law).integral_elength]
  simp_rw [h.elength law, offset_low, Side.form_low]
  rw [integral_mul_const]
  exact congrArg (· * _) (law.avg_contact h.aims.valid ..)

end Shot.Setting
end OAI.NumberTheory.Langlands.GaloisReciprocity
