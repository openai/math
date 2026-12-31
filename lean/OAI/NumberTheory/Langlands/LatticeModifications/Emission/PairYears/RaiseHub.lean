module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare

/-!
# Width at a hub
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open Supply _root_.CategoryTheory
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable [Serre.Available.{0}] {U : UFrame I}

/-- The widening map, viewed as between bare-depot hubs. -/
abbrev raiseHub (P : PairYears K S) (m : Seal.Mode) (c : Face) (i : S.Pad U) :
    ((bareDepot K m).hub P.yr c i).C ⟶ ((bareDepot K m).hub P.wide c i).C :=
  P.widen U m c i.data

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
