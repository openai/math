module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Exchange

/-!
# Principalization on exact rigs
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}


namespace Crewed

class ClimbLaw (S : Shape R) : Prop where
  principalize {A : Ordnance S} (X : A.Rig) (ha : A.N = .exactOnly S)
    (I : QIdeal X.farm.space) (hI : I.FG) (h : X.farm.gd.KeepsIdeal I)
    (ht : ∀ {B} (x : X.farm.space B), X.farm.param.val x ∈ I.val x) :
    ∃ Y : A.Rig, ∃ a : X.Arrow Y, ∃ s : EStamp Y.farm.gd, s.stamp.ideal = I.pull a.map.map

end Crewed

alias Ordnance.Rig.principalize := Crewed.ClimbLaw.principalize

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
