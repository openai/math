module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp

/-!
# Some landmarks for line-comparison operands

Equations to make readings with these particular operands explicit.
Notably we want to read *the same* viewing functor in two ways:

* The one seen in the station (hence its actual viewing of seeds),
* Also as viewing a packet through an enhanced viewer then postcomposing.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single.Landmark
set_option autoImplicit false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
  {f : Starlight} {U : UFrame I}

theorem see (e : Echo U f.W) : f.see U = e.F := rfl

variable [Db.Law] {e : Spool f U} {c : Seal.Mode}
  {F : Face} {m : f.records I} {u : Qty → Prop}

variable (x : Bare e F m c u)

theorem cat : x.hall.cat = x.O.venue.C.triCat := rfl

theorem lens_wire (i : x.Eye) : x.lens.wire i = x.hall.wire i := rfl

theorem viewer (i : x.Eye) : x.hall.view i = x.focus.Γ i.p := rfl

theorem post (i : x.Eye) :
    x.focus.Γ i.p = (x.focus.gaze i.p).ac.seq (f.money U).H0 := rfl

theorem at_eye (i : x.Eye) :
    (x.focus.gaze i.p).h = x.focus.gauge.atEye i.p := rfl

theorem mint : x.focus.gauge.Y = f.money U := rfl

/-- Thus `chair` makes legible the linkage of two types of readings:
one on a seed `x.O.seed`, one on the seed-with-spectator. -/
theorem meeting (i : x.Eye) :
    e.F.map (tRUnit (x.hall.wire i)).inv ≫ₐ
        ((x.hall.atom i).run (tUnit _)).hom ≫ₐ
        (x.hall.view i).map x.setup.chair.hom = (x.lens.read i).hom := by
  erw [← Mor.seq_assoc]
  exact x.setup.chair_eq i

end OAI.NumberTheory.Langlands.LatticeModifications.Single.Landmark
