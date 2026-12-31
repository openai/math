module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Fee
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Serve
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.ABI

/-! Closure: rigorous fleets charge a place-clashing pair of worker leaves. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {A : RateAtlas K} {f : Fleet A p}

public theorem honeyFee (rig : f.Rigorous) (S : FieldSetup F) :
    Fee f S := by
  have := haveTrajectory
  have := Campus.Close.feedbackKit
  have := Rates.Close.agencyAPI
  intro ls a o i t clash
  exact payLaw honey S.roofs (fun l => l.kinematics) (fun l => l.heights)
    rig.priceLaw (FeedbackKit.feedback f rig) clash

end OAI.NumberTheory.Langlands.LatticeModifications.Hive
