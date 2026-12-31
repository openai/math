module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
import OAI.NumberTheory.Langlands.LatticeModifications.CastMint
import OAI.NumberTheory.Langlands.LatticeModifications.CastMint.Coin
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.DG.Db.Closure

/-! # Closure obligation (Mint) -/

@[expose] public section

noncomputable section


/-!
Use derived universal mint in the bounded derived category; Pile via integer ultraproduct comparison.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  BUP.Law.proved DG.Db.law

theorem haveMintLaw : MintLaw := by
  exact CastMint.mintLaw

theorem haveCoinLaw : CoinLaw := by
  exact CastMint.coin

theorem havePileLaw : PileLaw := by
  exact CastMint.pileLaw

end OAI.NumberTheory.Langlands.LatticeModifications
