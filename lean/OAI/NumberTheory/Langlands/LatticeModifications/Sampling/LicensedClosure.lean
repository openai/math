module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CreditLicense
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ordinary
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PlainService
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Pose
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonPairClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HarborProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CreditLicenseProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.GD.TileClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.AccessClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TilerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricCreditClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ExchangeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BillingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.NormalizationClosure

/-! # Activating the credit license -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall
open scoped AG.Concrete

public local instance samplingChow (G : Ground) : ChowField G.k := chowField G.k G.p

public theorem licensed (R : Roster) : Licensed R (creditLicense R) := by
  have := R.meadowQPTheorem
  have := degreePositiveAPI R
  have := tilerTheorem R
  have := billingAPI R
  have := exchangeTheorem R
  have := Deck.lyricCredit R
  have := motionAPI
  have := readingAPI
  have := GD.tileAPI R.k
  have hl (S : Shape R) := landAPI S
  refine licensed_of ?_ (fun t => t.port_eq_top)
  intro S O _ σ _ Y s d f _ z h
  let := Fintype.ofFinite σ
  exact Fid.Source.deck_effective f.toValid
    (by rw [f.hd,Nat.card_eq_fintype_card,Shape.card_rung]) s h

public theorem creditService (R : Roster) : Service R (creditLicense R).skill := by
  have := licensed R
  have := motionAPI
  have := readingAPI
  have := harborAPI
  exact plain_service _ (World.plain_polars buttonAPI buttonPairAPI)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
