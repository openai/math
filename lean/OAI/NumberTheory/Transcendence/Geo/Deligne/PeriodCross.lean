module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CrossD
public import OAI.NumberTheory.Transcendence.Geo.Log.BettiPairing

/-!
# Period map respects cross products
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open DiffSpace Analytic

attribute [local irreducible]
  derived sections into cup
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.compareMap Geo.toHol Geo.naivePairing Geo.plottedPairing Betti.Test.theoryCup

variable {K : Type} [Field K] (s : K →+* ℂ)

namespace Geo
open Deligne

section
attribute [local instance] Cx.ScalarF.comp'
attribute [local semireducible] dR dRcup holExt holExtScalar holUnit holRealize
attribute [local implicit_reducible] dR holExt holExtScalar

def holExtCup : Cx.PairingF (holExt s) (holExt s) (holExt s) :=
  extendPair (restrictPair (HolCup s))

lemma holExtCup_bilinear : (holExtCup s).Bilinear ℂ :=
  extendPair_bilinear (p := restrictPair (HolCup s)) fun _ => HolCup_bilinear _ _

lemma holExtCup_unit :
    (HolCup s).Maps (holExtCup s) (holUnit s) (holUnit s) (holUnit s) :=
  extendPair_fullUnit (HolCup s)

lemma holExtCup_realize :
    (dRcup K).Maps (holExtCup s) (holRealize s) (holRealize s) (holRealize s) :=
  extendPair_maps fun _ => HolCup_NtoHol s _

end

attribute [irreducible] holExtCup

lemma holExtCup_via :
    (Betti.theoryViaCup (SFT.anFunctor (Sp.pt s)) AddMonoidHom.mul).Maps (holExtCup s)
      (holVia s) (holVia s) (holVia s) :=
  fun X => (holExtCup_unit s X).comp (HolCup_toHol s X)

end Geo

namespace Cell
open Geo

attribute [local irreducible]
  Cx.Pairing.H Cx.Cross.cell Cx.Hom.H coh cohNat holVia betSh

variable [Comparison]
  {i j k : ℤ} {X Y : Cell (SchFT K)}

lemma holBet_crossB (h : i+j=k) (x : X.HB (Sp.pt s) ℂ i) (y : Y.HB (Sp.pt s) ℂ j) :
    (X ⊗ Y).holBet s k (crossB (Sp.pt s) ℂ h x y) =
      ((holExtCup s).cross.cell X Y).H h (X.holBet s i x) (Y.holBet s j y) := by
  unfold crossB
  rw [crossS_apply]
  exact ((X ⊗ Y).holBet_eq s k (((ZigComparison.zigs X _ _ _).zig_betSh x).cross
    ((ZigComparison.zigs Y _ _ _).zig_betSh y) AddMonoidHom.mul h)).trans
      ((holExtCup_via s).cross.cell.H h _ _)

lemma period_crossD (h : i+j=k) (x : X.HD i) (y : Y.HD j) :
    (X ⊗ Y).period s k (crossD h x y) =
      crossB (Sp.pt s) ℂ h (X.period s i x) (Y.period s j y) := by
  rw [period_eq_iff_via, holBet_crossB, via_period,via_period,crossD_apply]
  exact (holExtCup_realize s).cross.cell.H h x y

end Cell
end OAI.NumberTheory.Transcendence
