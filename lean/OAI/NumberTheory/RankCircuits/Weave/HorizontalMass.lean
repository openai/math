/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.HLRes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj

variable (z : Station)
variable {g : Scale} {s : Slot}

abbrev weaveArc (s v : Slot) (X) := z.weave v (z.arcFlags s v X)

@[legal] theorem legal_weaveArc : Legal z.weaveArc := by unfold weaveArc; legal

variable (hs : z.Live s) (w : s.Warm g z.G)
variable {X Y : (z.X s).Flag}
include hs

theorem fits_weaveArc (hx : X.Fits g) {v : Slot} (m : v.RadSub s) :
    (z.weaveArc s v X).Fits g :=
  (z.fits_arcFlags hs m.le hx).map _

include w

theorem radMass_weave_tr (x : (z.rad s).Pieced g X) (hx : X.Fits g) :
    s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).tr) where
  legal := by legal
  sisters sub p := by
    have e := z.weave_tr_sisters (hs.mono sub.le) ⟨sub.mod w.1,w.2⟩ p
      (z.pieced_arcFlags hs sub.le x) (z.fits_arcFlags hs sub.le hx)
    rwa [z.arcFlags_arcFlags hs sub.le p.left.le, z.arcFlags_arcFlags hs sub.le p.right.le] at e

variable (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y) (hx : X.Fits g) (hy : Y.Fits g)
include x y hx hy

theorem radMass_weave_over :
    s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).over (z.weaveArc s v Y)) := by
  refine ((z.radMass_weave_tr hs w (x.sup y) (hx.sup hy)).sub
    (z.radMass_weave_tr hs w y hy)).congr ?_
  intro v sub
  unfold weaveArc
  rw [Flag.over_eq,mul_sub,z.arcFlags_sup hs sub.le,z.weave_sup]
  trop

theorem radMass_weave_d₁ :
    s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).d₁ (z.weaveArc s v Y)) := by
  simp only [Flag.d₁,mul_add]
  exact (z.radMass_weave_over hs w x y hx hy).add (z.radMass_weave_over hs w y x hy hx)

theorem radMass_weave_owe {t : z.G.R} (m : g.Mod t) :
    s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).owe (z.weaveArc s v Y) t) := by
  refine (z.radMass_weave_over hs w (x.shift t t.mod) y (hx.shift m) hy).congr ?_
  intro v sub
  unfold weaveArc
  rw [Flag.owe_eq_val,z.arcFlags_shift hs sub.le]
  unfold weave
  rw [CutMap.map_shift]
  trop

theorem radMass_weave_tail_sq {b : z.G.R} (mb : g.Mod b) :
    s.RadMass g (fun v => z.weftRate v * ((z.weaveArc s v X).tail (z.weaveArc s v Y) b)^2) :=
  Slot.RadMass.of_trail
    (fun _ sub => (Trailing.trail_tail (z.fits_weaveArc hs hx sub)
      (z.fits_weaveArc hs hy sub)).mul (z.weftRate _))
    (fun _ m => z.radMass_weave_owe hs w x y hx hy m) mb

theorem radMass_weave_d_sq :
    s.RadMass g (fun v => z.weftRate v * ((z.weaveArc s v X).d (z.weaveArc s v Y))^2) :=
  Slot.RadMass.of_trails
    (fun _ sub => (Trailing.trails_d (z.fits_weaveArc hs hx sub)
      (z.fits_weaveArc hs hy sub)).mul (z.weftRate _))
    (fun _ m => by
      simp only [mul_add]
      exact (z.radMass_weave_owe hs w x y hx hy m).add (z.radMass_weave_owe hs w y x hy hx m))

end Station
end OAI.NumberTheory.RankCircuits.Square
