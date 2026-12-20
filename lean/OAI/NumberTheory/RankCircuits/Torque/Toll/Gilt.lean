/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Shards
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Dye
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hawser

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

lemma HX.Obj.Flag.Via.resize {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj} {X : V.Flag} {Y : W.Flag}
    {f} (h : X.Via f Y) (a ma) :
    (X.scale a ma).Via f (Y.scale a ma) := by
  intro t
  rcases lt_or_ge 0 a with l|l
  · rw [cut_scale l, cut_scale l]
    apply h
  · rw [scale_of_nonpos l, scale_of_nonpos l]
    simp; split <;> simp

namespace Pas.Hawser

variable {z : Station}
variable {S : NSA.Obj.{0}} [HIdx S] (w : Hawser z S)
variable {s : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s)
include hs

lemma rampX_split (a ma) :
    (w.cold s).Split ((z.rampX s).scale a ma) := by
  intro c
  exact (z.rampX_ver hs (w.cheap ((w.cold_covers hs).ok_mask c))).resize a ma

variable (hp : z.Has p)
include hp

lemma home_spec_seat (hm : z.Valid m) {P : zMat S} (h : FitsSeat z P) :
    (z.home s m).Spec (z.home s m) p ((w.cold s).seat P) ((w.hot s p m).seat P) :=
  z.home_spec_ver hs hp hm hm (w.cheap h) (w.flies ..)

variable [Nonempty S]

lemma dyHome_stripe (hm : z.PilotMode m)
    {X} (k : (w.cold s).Split X) {f : Paint S} (pf : Printable z.G f) :
    z.dyHome s p m (X + (w.cold s).stripe f) =
      z.dyHome s p m X + (w.hot s p m).stripe f := by
  unfold Station.dyHome
  rw [dy_eq _ hp, dy_eq _ hp]
  exact (w.cold_covers hs).map_stripe (w.hot_covers hs hp hm) _
    (fun {c} => (w.home_spec_seat hs hp hm.valid ((w.cold_covers hs).ok_mask c)).red_maps) k pf

end Pas.Hawser
end OAI.NumberTheory.RankCircuits
