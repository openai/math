/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLStep
public import OAI.NumberTheory.RankCircuits.Lens.Rate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
variable {X : C.Obj} {Y : H.Obj} {B : G.R} {R : X.Sub → Y.Sub}
variable {s : Slot} {P : RadialView X} {E : RadialView Y}

/-- Window for a hot quotient with kernel Q. Prefix sees Q contained
in a suffix at rate lo; complement sees Q containing a suffix
at rate hi. Both rates are divided by frequency. -/
structure VLWindow (s : Slot) (E : RadialView Y) (Q : Y.Sub) (lo hi : G.R) : Prop where
  stable (x : ℝˢ) : (E x).image Q ≤ Q
  lower {x : ℝˢ} : s.a ≤ x → x ≤ s.b →
    (E x).image Q ≤ Y.rollIm (lo * G.res x⁻¹)
  upper {x : ℝˢ} : s.a ≤ x → x ≤ s.b →
    (Hom.id Y - E x).image (Y.rollIm (hi * G.res x⁻¹)) ≤ Q

namespace VLWindow

variable {Q : Y.Sub} {lo hi : G.R}

theorem weaken (w : VLWindow s E Q lo hi)
    (s₀ : s.InRange G) {lo' hi'} (l : lo' ≤ lo) (h : hi ≤ hi') :
    VLWindow s E Q lo' hi' where
  stable := w.stable
  lower ax xb := (w.lower ax xb).trans (Y.rollIm_anti (mul_le_mul_of_nonneg_right l (by rtrop)))
  upper ax xb := le_trans
    (Hom.image_mono _ (Y.rollIm_anti (mul_le_mul_of_nonneg_right h (by rtrop)))) (w.upper ax xb)

theorem lower_all (w : VLWindow s E Q lo hi) (hot : E.On s.a s.b) :
    Q ≤ Y.rollIm (lo * G.res s.b⁻¹) := by
  intro a x hx
  simpa [hot.right] using Hom.map_mem (w.lower s.lt.le le_rfl) hx

theorem upper_all (w : VLWindow s E Q lo hi) (hot : E.On s.a s.b) :
    Y.rollIm (hi * G.res s.a⁻¹) ≤ Q := by
  intro a x hx
  simpa [hot.left] using Hom.map_mem (w.upper le_rfl s.lt.le) hx

theorem lower_cut (w : VLWindow s E Q lo hi)
    (s₀ : s.InRange G) (p : 0 ≤ lo) {y : ℝˢ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    (E (s.fcut y)).image Q ≤ Y.rollIm (lo * s.hrate G * G.res y) := by
  have x := Slot.fcut_left (s:=s) y1
  apply le_trans (w.lower x (s.fcut_right y))
  rw [s₀.hrate,mul_assoc]
  apply Y.rollIm_anti
  apply mul_le_mul_of_nonneg_left _ p
  have t : s.a⁻¹*y ≤ (s.fcut y)⁻¹ := by rw [Slot.fcut,inv_div]; cash [s.a_pos]
  rw [← Scale.res_mul (by trop) (by trop)]
  rtrop

theorem upper_cut (w : VLWindow s E Q lo hi)
    (s₀ : s.InRange G) (hot : E.On s.a s.b) {y : ℝˢ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    (Hom.id Y - E (s.fcut y)).image (Y.rollIm (hi * s.hrate G * G.res y)) ≤ Q := by
  rcases le_total y (s.a/s.b) with h|h
  · rw [hot.of_ge (Slot.fcut_of_le s.lt.le le_rfl h),sub_self,Hom.image_le_iff]
    simp
  · rw [mul_assoc,s₀.hrate,← Scale.res_mul (by trop) (by trop),
      show s.a⁻¹*y = (s.fcut y)⁻¹ by rw [Slot.fcut,inv_div]; cash]
    exact w.upper (Slot.fcut_left y1) (s.fcut_right y)

end VLWindow
end OAI.NumberTheory.RankCircuits.Square
