/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Cable
public import OAI.NumberTheory.RankCircuits.Collision.Stereo
public import OAI.NumberTheory.RankCircuits.Collision.Refrain
public import OAI.NumberTheory.RankCircuits.Collision.AllPlay
public import OAI.NumberTheory.RankCircuits.Collision.Pixels

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

open Square.Prism Pas

namespace Pickup

variable {n m : ℤ} {s t : Slot}
variable {κ : Aperture} {c : Car (κ.chamber z.main)}
variable (A : Pickup S n s c)

/-- Listening to a fitted chamber. -/
structure Tapped : Prop where
  fits : κ.Fits z.main s
  read : A.read.map = κ.φ z.main s
  exactSlope : A.slope = Skylight.slope fits.ok
  lag : A.lag = Skylight.spill κ s + Stairs.step z.main.G

namespace Tapped
variable {A} (g : A.Tapped)
include g

lemma pennon : Skylight.pennon z.main κ = A.slope.flag := by rw [g.exactSlope]; rfl

lemma via (u : (κ.chamber z.main).End) :
    A.slope.flag.Via u A.slope.flag := by rw [← g.pennon]; exact Skylight.via g.fits.ok u

lemma iso (u : (κ.chamber z.main).Aut) :
    u.move A.slope.flag = A.slope.flag := by
  apply le_antisymm (show _ from g.via u.hom)
  rw [← u.symm.move_le_move,Iso.symm_move_move]
  exact g.via _

lemma file (b : Board lane (κ.chamber z.main)) : File gS b A.slope.flag :=
  ⟨A.slope.box.fits (by trop), fun _ _ => Hears.via (g.via _)⟩

variable {u : (κ.chamber z.main).Aut} {χ : Color}

lemma shaft (P Q : Phrase) :
    R.zoom.Plays u (R.shaft P Q κ) (hum P Q A.slope.flag) := by
  rw [Zoom.Plays,Compass.shaft,g.pennon]
  have h := R.zoom.arrive u (hum P Q A.slope.flag)
  unfold hum at *
  rw [Iso.move_scale,g.iso] at h
  rw [h]
  exact .refl _

lemma song (w : A.Wire (F.twist χ s) u) (P) :
    R.zoom.Plays u (R.song P χ κ s) (A.template P (iid lane)) := by
  rw [Zoom.Plays, Compass.song, ← g.read, w, g.pennon,
    ← g.iso u, adjoin, ← u.move_scale, ← u.move_add, R.zoom.arrive]
  exact .refl _

lemma budget (P : Phrase) :
    (A.fee P).val ≤ₐ[2] std P.D * (κ.w / (s.t * κ.p.log)) := by
  rw [← Skylight.spill,fee,g.lag,Stairs.step_of _ (by trop),mul_add]
  rtrop only [Skylight.spill_bound g.fits]

variable [SQ.Passage] {b : Board lane (κ.chamber z.main)} {x y : ℝ} {P Q : Phrase}

lemma test (k : A.Console b) (w : A.Wire (F.twist χ s) u)
    (e : s.RadSub (P.q.slot ε)) (p : Pitch s.a x)
    {X} (h : R.zoom.Plays u X A.head) :
    (R.side P χ).Test 2 ε κ s X (R.song P χ κ s) := by
  have y := w.cable.listen_vote e
  rw [g.read] at y
  exact Zoom.play_test (A.sing p k (g.file _) P) rfl (g.budget P)
    (audible (R.vote_nudged A.sector P _)) (A.template_nudged P _)
    (R.plays_head A.sector e _) (R.plays_input A.sector e _)
    h y (g.song w P)

lemma tests {B : Pickup S m t c} (g' : B.Tapped)
    (k : A.Console b) (k' : B.Console b)
    (w : A.Wire (F.twist χ s) u) (w' : B.Wire (F.twist χ t) u)
    (e : s.RadSub (P.q.slot ε)) (e' : t.RadSub (Q.q.slot ε))
    (p : Pitch s.a x) (q : Pitch t.a y)
    {η : ℝ} (nn : 0 ≤ η)
    (ct : Counter S n m P Q x y (η * min P.D Q.D)) :
    Tests (R.side P χ) (R.side Q χ) 2 ε (std η) κ s t
      ((R.side P χ).shot κ s) (R.song P χ κ s) (R.song Q χ κ t) (R.shaft P Q κ) := by
  have r := A.resonate B p q ct k k' (g.exactSlope.trans g'.exactSlope.symm) (g.file _)
  have h := w.cable.listen_y e
  rw [g.read] at h
  exact Zoom.play_tests r rfl rfl nn (g.test k w e p h)
    (g'.test k' w' e' q (h.approx (A.unison B))) (A.audible_temp P _)
    ((B.audible_temp Q _).trans (B.unison A).audible)
    h (g.song w P) (g'.song w' Q) (g.shaft P Q)

end Tapped
end Pickup

namespace Session

lemma tapped {s : Slot} {w h : ℝˢ} {n} (W : Size w ε) (H : Size h ε)
    (hs : r.Tag ε n s) (f : (r.pane w h).Fits z.main s) :
    (S.cell W H hs f).Tapped where
  fits := f
  read := f.φ_eq.symm
  exactSlope := rfl
  lag := rfl

end Session
end OAI.NumberTheory.RankCircuits.Collision
