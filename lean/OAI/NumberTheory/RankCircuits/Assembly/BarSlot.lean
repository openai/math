/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.BarDye
public import OAI.NumberTheory.RankCircuits.WFlags.Home

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Square.Station

variable (z : Station)

/-- Slot-local bar reduction of subspace. -/
abbrev barRed (s : Slot) (p : HPrime) (m : Mode) :=
  (z.home s m).barRed p

/-- Slot-local bar reduction of flag. -/
abbrev barDy (s : Slot) (p : HPrime) (m : Mode) :=
  (z.home s m).barDy p

/-- CutMap on slot to local bar. -/
abbrev barDye (s : Slot) {p : HPrime} (hp : z.Has p) (m : Mode) :=
  (z.home s m).barDye hp

@[legal] theorem legal_barRed : Legal z.barRed := by unfold barRed; legal
@[legal] theorem legal_barDy : Legal z.barDy := by unfold barDy; legal
@[legal] theorem legal_barDye : Legal z.barDye := by unfold barDye; legal

variable {s : Slot} {p : HPrime} {h : z.G.R}

theorem barRed_eq (m : Mode) (U : (z.X s).Sub) :
    z.barRed s p m h U = ((z.Y s p m).toBar h).image (z.paint s p m U) := rfl

theorem cut_barDy (hp : z.Has p) (m : Mode) (F : (z.X s).Flag) (r) :
    (z.barDy s p m h F).cut r = z.barRed s p m h (F.cut r) :=
  (z.home s m).cut_barDy _ _ hp _


theorem barDye_homothetic (hp : z.Has p) (l : 0 ≤ h) (u : h ≤ z.G.res z.bar) (m : Mode) :
    (z.barDye s hp m h).Homothetic h :=
  (z.home s m).barDye_homothetic hp l u

theorem slot_barRed {M : Swatch} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid (M p)) (x) :
    (z.slot s x M).barRed p h = z.barRed s p (M p) h := by
  funext U
  rw [Curve.Bundle.barRed, z.slot_red hs hp x hm]; rfl

theorem slot_barDy {M : Swatch} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid (M p)) (x) :
    (z.slot s x M).barDy p h = z.barDy s p (M p) h := by
  funext F
  rw [Curve.Bundle.barDy, z.slot_dy hs hp hm x]; rfl

theorem slot_barDye {M : Swatch} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid (M p)) (x) :
    (z.slot s x M).barDye hp h = z.barDye s hp (M p) h := by
  ext1 U
  exact congrFun (z.slot_barRed hs hp hm x) U
