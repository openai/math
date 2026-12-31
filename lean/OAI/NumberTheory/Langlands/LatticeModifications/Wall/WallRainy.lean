module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show

/-!
# In rain and shine

Low-level geometry of layers reconstructed from their special fibres.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory

class WetAPI (R : Roster) : Prop where
  sp {S : Shape R} {O : Layer S} : O.Valid → O.reed.Valid
  layer {S : Shape R} {r : Reed S} : r.Valid → r.layer.Valid
  recover {S : Shape R} {O : Layer S} :
    O.Valid → IsIso ((Reed.Map.refl O.reed).total 1).map

class Rainy (R : Roster) : Prop where
  realize {S : Shape R} {D : Setting R} {r : Reed S} (p : Scan D r) :
    r.Valid → ∃ X : Screen D S, X.Valid ∧ X.Sees p ∧ X.level = r.level
  unique {S : Shape R} {D : Setting R} {X : Screen D S} {r : Reed S}
    (hx : X.Valid) (hr : r.Valid) {f g : X.toLayer.reed.Map r} {p : Scan D r} :
    f.Reads X.reading.scan p → g.Reads X.reading.scan p → f = g

lemma scanAPI_of_rainy (R : Roster) [WetAPI R] [Rainy R] : ScanAPI R where
  sp := WetAPI.sp
  layer := WetAPI.layer
  recover := WetAPI.recover
  realize p h := by
    obtain ⟨X,hx,hs,_⟩ := Rainy.realize p h
    exact ⟨X,hx,hs⟩
  unique := Rainy.unique


class ExhibitAPI (R : Roster) : Prop where
  exhibit {D : Setting R} {S : Shape R} (b : Badge S R.home) {U : Set D.D}
      (h : U ∈ D.plaques.large) :
    ∃ X : Screen D S, X.Valid ∧ X.Exhibits b U

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
