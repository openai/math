module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Rich
import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Close
import OAI.NumberTheory.Langlands.Price.Complete

/-! # Coin mint at a rank step -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG

theorem Heart.coin_tails_of_step {I : Type} [Db.Law] [Serre.Available.{0}]
    (U : UFrame I) [U.CI] (H : I → Heart)
    (rich : ∀ i, Fid.Rich (H i)) :
    (Heart.step U H).coin.Tails := by
  have := Fid.profiles.2.1
  have p := Fid.profiles.2.2.2 U H
  obtain ⟨F, _, e, _, s⟩ := p.realized rich
  exact Heart.tails _
    (((DMap.shows_one.mp s).of_iso (DMap.hMk F)).complete p.good.metal.complete)

namespace Bonus.Port

theorem coin_tails {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Db.Law] [Serre.Available.{0}]
    (P : Port K T) [P.U.CI] (rich : ∀ i, Fid.Rich (P.x i).lamp.H) :
    P.heart.coin.Tails :=
  Heart.coin_tails_of_step P.U _ rich

end Bonus.Port

end OAI.NumberTheory.Langlands.LatticeModifications
