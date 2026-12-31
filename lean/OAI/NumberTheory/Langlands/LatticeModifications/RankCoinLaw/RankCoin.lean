module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding

/-! # Coin at the step of rank observations -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG

public class RankCoinLaw : Prop where
  complete {I : Type} (U : UFrame I) {B : I → Bench} {A : Ac.{0}} [Tensor A]
      {W : ∀ i, Stock A (B i).S} (l : Bench.Binding B W)
      [Db.Law] [∀ i, (W i).Sound] [U.CI] [Serre.Available.{0}] :
    (Db.price (l.setting U).E).Complete

end OAI.NumberTheory.Langlands.LatticeModifications
