module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Trail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stroke.StrokeMap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampMap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend

/-!
# Trails on cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  (r : Reed A) [r.Valid] {X : B.R.N}

variable (c : Backdrop T)

theorem stroke_quill {x : r.Pan X} (hx : r.Woven x) (w : NNReal) :
    Stroke c r.x w (r.stamp w x) (r.quill c x w) :=
  ⟨r.load w x,(r.axis_load w hx).symm,r.quill_nonneg ..⟩

variable {r c} {p : Profile c.sky.G} {x : r.Pan X} {u : (c.seat A).Ink (B.R.ofN X)}

namespace Trail

theorem stroke (hx : r.Trail c p x u) {w : NNReal} (hw : p.mass < w) :
    Stroke c r.x w (r.stamp w x) (u w) := by
  rw [hx.eq hw]; exact r.stroke_quill c hx.fits.woven w

theorem iso (hx : r.Trail c p x u) {Y : B.R.N} (e : IsoA X Y) :
    r.Trail c p (r.M.panIso e x)
      ((c.seat A).changeCoeff _ _ (B.R.nGen.iso e) u) where
  fits := hx.fits.iso e
  eq {w} hw := by
    lift w to NNReal using p.mass_nonneg.trans hw.le
    refine ((hx.stroke hw).iso e).unique ?_
    rw [← r.stamp_iso _ e hx.fits.woven]
    exact r.stroke_quill c (hx.fits.woven.iso e) w
  bot hw := by erw [Seat.changeCoeff,hx.bot hw,Seat.isoCut_bot]

theorem cyl (hx : r.Trail c p x u) (Y : B.R.N) :
    r.Trail c p (r.M.tenPan x (⊤ : r.Pan Y))
      ((c.seat A).cyl _ (B.R.ofN Y) u) where
  fits := hx.fits.cyl _
  eq {w} hw := by
    lift w to NNReal using p.mass_nonneg.trans hw.le
    refine ((hx.stroke hw).cyl Y).unique ?_
    rw [← r.stamp_cyl _ hx.fits.woven]
    exact r.stroke_quill c (hx.fits.woven.cyl Y) w
  bot hw := by erw [Seat.cyl,hx.bot hw,Seat.cylCut_bot]

end Trail
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
