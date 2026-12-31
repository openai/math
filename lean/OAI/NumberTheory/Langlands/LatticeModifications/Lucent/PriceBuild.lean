module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.EraMoney
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Run.Noon
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Rate

/-!
Build PriceAPI from tangent calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

universe u

lemma priceBuild [TangentAPI.{u}] : PriceAPI.{u} where
  sharp k d q h cal := Run.sharp k d q h cal
  era k d e := era_money k d e
  scale := depth_admits

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
