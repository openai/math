/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.RankCircuits.WFlags.Dye

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Square.Station

variable (z : Station)
variable (s : Slot) (p : HPrime) (m : Mode)

/-- Slot-local reduction. -/
abbrev dyHome (F : (z.X s).Flag) : (z.Y s p m).Flag :=
  (z.home s m).dy p F

@[legal] lemma legal_dyHome : Legal z.dyHome := by unfold dyHome; legal

variable {s p}

lemma cut_dyHome (hp : z.Has p) (F : (z.X s).Flag) (r) :
    (z.dyHome s p m F).cut r = z.paint s p m (F.cut r) :=
  (z.home s m).cut_dy hp _ _

lemma slot_dy {M : Swatch} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid (M p))
    (x) (F : (z.X s).Flag) :
    (z.slot s x M).dy p F = z.dyHome s p (M p) F := by
  ext1 r
  rw [(z.slot s x M).cut_dy hp,z.slot_red hs hp x hm,z.cut_dyHome (M p) hp]

end Square.Station
end OAI.NumberTheory.RankCircuits
