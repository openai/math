module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pyre

/-!
# Tail of the pyre
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

open Supply _root_.CategoryTheory

variable {I L : Type} {H : L → Type} {U : UFrame I} {W : UFrame L} {Z : ∀ i, UFrame (H i)}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}

abbrev postlude (D : Depot K) (y : Years K S) (B : S.Patch) (π : (W.bind Z).Reindex U)
    (g F : Face) (i j : S.Pad U) :=
  D.walk y B g F i j ≫ D.scan y π g j.data

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply Emission

class TailLaw : Prop where
  trip {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {S : Theme I} {y : Years K S}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex U} {β : TempoBand U} {p s B g F i j a u}
    (ground : y.Ground β p s B g F)
    (hi : B.Fits β g F i) (hj : B.Fits β g F j) (le : i.tempo ≤ j.tempo)
    (choir : y.Choir π p s g j.data)
    (oath : Oath β p s B g F a u) (rows : BackedRows π p s g a u j.data)
    (c z) :
    BP.Trip c (railPath g) (u.gadget U g a i.data z) W (pods π g a u j.data z)
      ((bareDepot K c).postlude y B π g F i j) 1

end OAI.NumberTheory.Langlands.LatticeModifications.XP
