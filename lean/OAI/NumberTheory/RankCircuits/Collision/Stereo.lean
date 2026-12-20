/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.ClickPrice
public import OAI.NumberTheory.RankCircuits.Collision.PickupTone

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

variable {m : ℤ} {t : Slot} (B : Pickup S m t c)
variable (P Q : Phrase)

lemma unison : Unison A.head B.head := A.center.tiny B.center

lemma below {x} (p : Pitch s.a x) (i : lane) (h : A.lag = 0) :
    Below A.head (tilt P.D (A.output P (iconst _ i)))
      (tilt P.D (A.template P (iconst _ i))) := by
  obtain ⟨X,u,e⟩ := A.lower_output P p i h
  exact ⟨tilt_le (A.template_nudged P _), (A.audible_out P _).tilt _,
    (A.audible_temp P _).tilt _, _, u.tilt _, Flag.shift_mono e le_rfl⟩

def stereo (a b) :=
  click A.head (tilt P.D (A.output P a)) (tilt Q.D (B.output Q b))

@[legal] lemma legal_stereo : Legal (A.stereo B P Q) := by unfold stereo output; legal

lemma price {x y} (p : Pitch s.a x) (q : Pitch t.a y)
    (cross : 0 ≤ A.slope.flag.npair B.slope.flag)
    (h : A.lag = 0) (k : B.lag = 0) (i j : lane) :
    z.main.G.ofReal (P.D*Q.D + ∫ v,
      P.tone i x (axis (r.θ z) n v) * Q.tone j y (axis (r.θ z) m v) ∂S.vane.μ) ≤ₐ[2]
      A.stereo B P Q (iconst _ i) (iconst _ j) := by
  rw [← A.law]
  exact ((A.reading P p i).price (B.reading Q q j) A.center cross).trans
    (click_below (A.unison B) (A.below P p i h) (B.below Q q j k))

end Pickup
end OAI.NumberTheory.RankCircuits.Collision
