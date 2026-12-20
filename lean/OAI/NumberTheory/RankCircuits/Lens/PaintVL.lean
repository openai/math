/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLSpec
public import OAI.NumberTheory.RankCircuits.Square.STA.Fork

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) {s : Slot} {p : HPrime} {M : Swatch} {m : Mode}

attribute [local trop_trigger hintCast] hintCast_hnatCast

theorem slot_vlSpec (hs : z.Live s) (hp : z.Has p) (x : ℝˢ)
    (hm : z.Valid (M p)) :
    (z.slot s x M).VLSpec z s p (s.t * p.log * (M p).flag)
      (z.rad s) (z.ver s) (z.radY s p (M p)) (z.powY s p (M p)) where
  toVLShape := z.vlShape hs hp hm
  cold := (z.rad_sized hs).toOn
  hot := z.radY_on hs hp hm
  spec_cut := z.slot_spec_rad hs hp x x hm
  action := z.action hs
  spec_power mi := z.slot_spec_ver hs hp x x hm hm (by trop) (z.flies_pow ..)

theorem home_vlSpec (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) :
    (z.home s m).VLSpec z s p (s.t * p.log * m.flag)
      (z.rad s) (z.ver s) (z.radY s p m) (z.powY s p m) :=
  z.slot_vlSpec (M := .const m) hs hp 0 hm

theorem vlModel (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) :
    VLModel z s p (s.t * p.log * m.flag) (z.rad s) (z.ver s) (z.paint s p m)
      (z.radY s p m) (z.powY s p m) :=
  (z.home_vlSpec hs hp hm).vlModel

theorem radialModel (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) :
    RadialModel z.B (z.paint s p m) s (z.rad s) (z.radY s p m) :=
  (z.vlModel hs hp hm).toRadialModel

theorem barModel (s : Slot) (hp : z.Has p) (m : Mode) :
    BarModel z.B (z.paint s p m) :=
  (z.home s m).barModel hp

end Station
end OAI.NumberTheory.RankCircuits.Square
