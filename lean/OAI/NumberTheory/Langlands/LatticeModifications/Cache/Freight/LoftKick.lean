module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.KiteKick
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch.ClearTack

/-! Punch connection -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open _root_.CategoryTheory DG Cuisine

variable {D ι T : Type} [AddCommGroup D] [SmallCategory T]
    [Serre.Available.{0}] {B : Playbill M D ι} {G : Graph} {X : Punch B G T}
    {v : Viewer M} {a b : Stamp M} {w : Kite M a b} {x : X.Dot}

theorem loft_kick (l : X.Loft v w) (hx : x.Live) :
    kick B.edict.st.U v.lamp (kiteRoad w) x.left.box x.right.box =
      (l.string hx).iso.hom ∧
    kick B.edict.st.U v.lamp (kiteRoad w).symm x.left.box x.right.box =
      (l.string hx).iso.inv :=
  kiteFee w (switchMeter B.edict.st.U v.lamp x.left.box x.right.box) (l.string hx)
    rfl rfl rfl rfl

