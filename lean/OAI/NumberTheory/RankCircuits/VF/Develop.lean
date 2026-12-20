/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Inspection

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

lemma image_id {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (U : X.Sub) :
    (Hom.id X).image U = U := by ext; simp [Hom.mem_image]

variable {z : Archive} {p : HPrime} {s t : Slot} {x y h : ℝˢ}

abbrev Output.reel (o : Output z) (p : HPrime) (x u : ℝˢ) :=
  (z.main.sec x).red p ((o.K x).cut u)

abbrev Output.photo (o : Output z) (p : HPrime) (s : Slot) (u : ℝˢ) :=
  z.main.paint s p .canon ((o.Y s).cut u)

@[legal] theorem legal_reel : Legal (@Output.reel z) := by unfold Output.reel; legal
@[legal] theorem legal_photo : Legal (@Output.photo z) := by unfold Output.photo; legal

namespace Dawn
variable [PlaceAPI] {o : Output z} (d : Dawn o) (i : Inspection z p h)
include d i

theorem reel_mass (rx : Regular x) (u) :
    (mass i.r (o.reel p x u)).val =ₐ[gS.v] h * (x * o.density u) := by
  unfold mass Output.reel
  rw [((z.main.sec x).barModel i.has).leak,
    max_eq_left i.within.1, min_eq_left i.within.2, Scale.R.val_mul]
  exact ((d.densityK rx u).mul_left i.val.2).trans
    (i.val.1.mul_right (rx.2.1.mul (o.density_bound u).2.2))

theorem photo_mass (hs : s.Good pin) (m : gS.Mod s.mu) (u) :
    (mass i.r (o.photo p s u)).val =ₐ[gS.v] h * (s.mu * o.density u) := by
  unfold mass Output.photo
  rw [(z.main.barModel s i.has .canon).leak,
    max_eq_left i.within.1, min_eq_left i.within.2, Scale.R.val_mul]
  exact ((d.densityY hs m u).mul_left i.val.2).trans
    (i.val.1.mul_right (m.mul (o.density_bound u).2.2))

theorem ey_le (sx : Sized x) (hs : s.Good pin) (u) :
    seen i.r ((z.main.ey s p x).image (o.reel p x u)) ⊆ₐ[gS]
      seen i.r (o.photo p s u) := by
  have sp := z.main.slot_spec_ev (live_pin z hs) i.has (sx.width z) 0
  exact (LeAt.of_le (Seen.mono _ (sp.red_image _))).trans
    (Seen.reduce (z.main.barModel s i.has .canon) i.within.1 i.val.2
      ((d.ev hs sx u).weaken_eye gS_pin.le))

theorem vy_le (sx : Sized x) (sy : Sized y) (e : x ≤ₐ[z.main.sharp.v] y) (u) :
    seen i.r ((z.main.vy p x y 1).image (o.reel p x u)) ⊆ₐ[gS]
      seen i.r (o.reel p y u) := by
  have ps := (sx.width z).pass (sy.width z) e
  have sp := (z.main.sec_arrow ps).spec i.has
  have q := d.vx sx sy 1
  rw [z.main.scalar_one] at q
  exact (LeAt.of_le (Seen.mono _ (sp.red_image _))).trans
    (Seen.reduce ((z.main.sec y).barModel i.has) i.within.1 i.val.2
      ((q ps u).weaken_eye gS_pin.le))

theorem cut_ge (sx : Sized x) (sy : Sized y) (e : x ≤ₐ[z.main.sharp.v] y) (u) :
    seen i.r (o.reel p x u) ⊆ₐ[gS] seen i.r ((z.main.cut p y x).image (o.reel p y u)) := by
  have j := Seen.image (z.main.cut p y x) (d.vy_le i sx sy e u)
  rwa [← Hom.image_comp,z.main.cut_vy i.has (sx.width z) (sy.width z) e,image_id] at j

end Dawn
end OAI.NumberTheory.RankCircuits.VF
