/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Ride
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

open Growth HX Classical
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) {s : Slot} {p : HPrime}

/-- A cold action whose specialization at a prime is as advertised. -/
def Tether (s : Slot) (p : HPrime) (a : (z.X s).Aut) (w : z.Cabs) :=
  w.Ignites p ∧ (z.home s .canon).Spec (z.home s .canon) p
    a.hom (z.fly s p .canon .canon (w.lamp p))

variable [PlaceAPI]

lemma tether_branch (hs : z.Live s) (hp : z.Has p) (hr : ¬ z.k.Ram p) {A : z.branch}
    (h : z.ReadyPilot A) (u : ∀ σ, z.k.UnitAt p (A σ)) :
    z.Tether s p (z.pilot s A) (Cab.branch A) := by
  have w := Cab.Ignites.branch u
  refine ⟨w, ?_⟩
  rw [z.pilot_hom hs h,z.lamp_branch]
  refine z.home_spec_br hs hp z.valid_canon z.valid_canon h.cheap ?_
  simpa only [z.lamp_branch] using z.flies_lamp hr w s .canon

lemma tether_vert (hs : z.Live s) (hp : z.Has p) (hr : ¬ z.k.Ram p) {A : z.mat}
    (h : z.ReadyPilot (z.vert A)) (u : z.k.UnitAt p A) :
    z.Tether s p (z.pilot s (z.vert A)) (Cab.vert A) := by
  rw [show Cab.vert A = Cab.branch (z.vert A) by standardize; rfl]
  exact z.tether_branch hs hp hr h (by simpa)

namespace Tether
variable {z} {a : (z.X s).Aut} {w : z.Cabs}

lemma paint_eq (h : z.Tether s p a w) (hs : z.Live s) (hp : z.Has p)
    (hr : ¬ z.k.Ram p) (U : (z.X s).Sub) :
    z.paint s p .canon (a.image U) =
      (z.fly s p .canon .canon (w.lamp p)).image (z.paint s p .canon U) :=
  h.2.red_eq (z.fly_bijective_of_readyPilotY hs hp z.valid_canon
    (z.readyPilotY_lamp hr h.1 ..)).1 U

lemma lo {t} (h : z.Tether s p a w) (r : z.Road s t p) (U : (z.X s).Sub) :
    (z.lo s t p).image (z.paint s p .canon (a.image U)) =
      (z.lensDrive s t p w).image ((z.lo s t p).image (z.paint s p .canon U)) := by
  rw [h.paint_eq r.1.low r.1.has r.2 U, ←Hom.image_comp, ←Hom.image_comp, z.lensDrive_lo r h.1]

lemma hi {l t} (h : z.Tether s p a w) (r : z.Road l t p) (hs : z.Live s) (le : t ≤ s)
    (U : (z.X s).Sub) :
    (z.hiOn l t s p).image (z.paint s p .canon (a.image U)) =
      (z.lensDrive l t p w.hiToLo).image ((z.hiOn l t s p).image (z.paint s p .canon U)) := by
  rw [h.paint_eq hs r.1.has r.2 U, ←Hom.image_comp, ←Hom.image_comp,
    z.lensDrive_hiOn r hs le h.1.hiToLo, Cab.loToHi_hiToLo]

end Tether
end Station
end OAI.NumberTheory.RankCircuits.Square
