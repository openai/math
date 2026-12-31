module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Motion

/-!
# Footprints when changing palettes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

class PaletteMotionAPI : Prop where
  footprint {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {S : Stall f U Z} (c : S.PetalCache)
    {F G} (l : Petal S.σ.left F) (r : Petal S.σ.right G)
    (px : S.Passport F S.t.fx) (py : S.Passport G S.t.fy)
    {e : Spool f U} (x : S.left S.t.fx e) (y : S.right S.t.fy e)
    (x' : S.left F e) (y' : S.right G e) :
    Footprint x' y' x y (S.enter F S.t.fx) (S.enter G S.t.fy) (S.deal x' y') (S.deal x y)

end OAI.NumberTheory.Langlands.LatticeModifications.Single
