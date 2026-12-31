module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Fin
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sill

/-!
# The slit criterion for slotting a narrower generator into a wider one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply _root_.CategoryTheory DG
open scoped Ac

/-- Wider generator has the narrower one as a sill; at every live reading
it becomes precisely the slit. -/
def Notch {ι : Type} (V : Studio ι) (L : Lab ι) (c : Seal.Mode)
    (a : PairYears.Endo V.heart.C)
    (i : V.seed.Obj) (Y : ((V.stage L).sec c).C.Obj) : Prop :=
  let X := ((V.stage L).gen c).obj i
  Sweep.Sill (C := ((V.stage L).sec c).C.triCat) Y X ∧
  ∃ r : Y ⟶ X, ∀ t, V.roll.live i t → ∀ D : Mint V.heart, D.Tails →
    let G : V.Gauge L c V.heart := ⟨AF.id _, D⟩
    ((G.Γ t).map r).Monic ∧ ((G.Γ t).map r).range = (a.app _).range

class NotchLaw : Prop where
  slot [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records} {b n a} :
    P.Regular U r s → P.Fin U s a → P.Both U b n F m → ∀ c i,
      Notch ((P.wide.stage U).bill F m).studio F.cone c a i
        ((P.widen U c F m).obj ((P.yr.plate U c F m).gen.obj i))

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
