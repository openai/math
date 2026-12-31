module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Rose.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Fragrant

/-!
# The deal on a narrower inventory

Its fee depends on the inventory in the station header,
but at permitted widths the fee matches the wider station's.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open Supply Solo Single ArithmeticIntersections Arith Pair DG
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}
  {H : Station W U} {G F : Face}
  {c : Seal.Mode} {C : Worth.Patch S}

variable (R : Rose H.θ G F)

theorem bud_fee {x : PIT.Qty} (hx : R.tune.pair.face.supports x) :
    (H.bud R).fee x = H.fee x :=
  congrArg (· / H.P.vol^2) (R.price H.t hx)

variable [Db.Law]

theorem bud_deal {e : H.spool} (y : (H.bud R).Y c e) (x : (H.bud R).X c e) :
    (H.bud R).dealAt C.area y x = (H.stall c C).deal y x := by
  refine Deal.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
  funext (i : y.Eye) (j : x.Eye) z
  change C.area z * (H.bud R).fee (i.w + j.w) = C.area z * H.fee (i.w + j.w)
  rw [bud_fee]
  exact (i.ok.sel.1.supports.mono Finset.subset_union_left).add
    (j.ok.sel.1.supports.mono Finset.subset_union_right)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
