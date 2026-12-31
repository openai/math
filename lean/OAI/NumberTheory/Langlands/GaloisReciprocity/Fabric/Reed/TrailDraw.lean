module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Crumb
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TrailMap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampCage

/-!
# Static trails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  (r : Reed A) (c : Backdrop T) {X : B.R.N}

open OrderDual

theorem static_stroke {S : Static} {b : MountOp S B.R} (hb : b.Valid)
    {i : Alphabet} (d : S.Cut i) (j : Bool) (w : NNReal) :
    Stroke c j w ((duo T).ten.lcyl (A.tapeWire w) (crumb T b d))
      ((c.seat A).st (b.r.tile i) w (toDual (b.trait d))) := by
  rw [crumb_eq T hb d j, ← (T.axis j).app_lcyl]
  exact ⟨_, rfl, congrArg toDual (val_lcyl (stub T b hb d) (A.tapeWire w)).symm⟩

variable [r.Valid] {S : Static} {b : MountOp S B.R} {i : Alphabet}

theorem stroke_letter (p : Profile c.sky.G) (w : NNReal) (X) :
    Stroke c r.x w (r.stamp w (r.letter c p X)) ((c.seat A).slot _ w p) := by
  rw [← r.quill_slot]
  exact r.stroke_quill c (r.woven_slot _ _) w

abbrev drop (p : Profile c.sky.G) (x : (duo T).pred X) :=
  r.red (inflate c.q p) x

theorem trail_draw [c.Valid] (hb : b.Valid) (p : Profile c.sky.G) (d : S.Cut i) :
    r.Trail c p (r.drop c p (crumb T b d))
      ((c.seat A).resize _ p ((c.seat A).draw _ p (toDual (b.trait d)))) := by
  obtain ⟨w, hw⟩ := exists_gt p.mass
  lift w to NNReal using p.mass_nonneg.trans hw.le
  have F := facts c A
  refine Trail.of_eq (F.resize _ (F.draw ..)) (r.fits_red ..) hw ?_
  rw [F.resize_eq _ (F.draw ..) (max_lt hw hw),Seat.draw]
  refine Stroke.unique ?_ (r.stroke_quill c (r.woven_red _ _) w)
  have k := r.stamp_widen_const (r.fits_slot (inflate c.q p) (b.spark i))
    (w := w) (by simpa using hw.le) (crumb_const T hb d r.y)
  change r.stamp w (r.red (inflate c.q p) (crumb T b d)) = _ at k
  rw [k]
  exact (r.stroke_letter c p w _).sup (static_stroke c hb d r.x w)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
