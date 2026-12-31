module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Turnbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Redeem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
# Spark interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Wall

class SparkLaw : Prop where
  spark {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
      {B : Playbill M D P.ι} {b : P.E →+ D}
      (h : P.Bond B.edict b)
      {n} (v : B.Stocked n) {Y : Mint B.studio.heart} {r}
      (y : Y.Good r) (a : B.test.Feasible Y.metal.C) (d : P.E) :
    B.Spark Y a (Chord.turnbill b h.accord.eff d) (P.desk.v d)
      ((P.relief B.edict b d).mark Y.metal.C)

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
