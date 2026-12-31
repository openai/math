module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Seller
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale.Show
import OAI.NumberTheory.Langlands.LatticeModifications.Station.Valid.Diction
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.CafeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.EchoClosure

/-!
# Closure for selling the earning wage
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open scoped Sconce
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {f : Fleet R p}

theorem sellerLawWithout (rig : f.Rigorous) (l : S.Scope p) :
    Sconce.SellerLaw f l := by
  have := haveTrajectory
  have := Rates.Close.agencyAPI
  have := FieldSetup.Garland.transferAPI
  apply Sconce.Sale.law S.okLie
  · filter_upwards [rig.priceLaw.heat S.chassis,
      Rates.Close.setup_mimeLaw f.tuner S.chassis] with s heat mime
    exact ⟨heat, fun valid => mime valid, HaveKinematics.laws _, l.detection⟩
  · exact fun {u} h =>
      h.valid.articulate (CloseBox.clarity rig l) S.okLie u.has

theorem sellerLaw (rig : f.Rigorous) (_hs : S.Strong p) (l : S.Scope p) :
    Sconce.SellerLaw f l := by
  exact sellerLawWithout rig l

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
