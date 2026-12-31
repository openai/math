module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.IcingPlus
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceWeather
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Closure on rigorous fleets: Icing and IcingPlus. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close

attribute [local instance]
  negativeAPI agencyAPI Campus.Close.feedbackKit haveLocale haveTrajectory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {A : RateAtlas K} {f : Fleet A p}

public theorem icing (rig : f.Rigorous) (l : S.Scope p) :
    Icing (fun D => f.has D) l := by
  exact Ice.icing f rig (FeedbackKit.feedback f rig) rig.priceLaw
    ((NegativeAPI.getGuard S f.tuner).snow l)

public theorem icingPlus (rig : f.Rigorous) (l : S.Scope p) :
    IcingPlus (fun D => f.has D) l := by
  exact Ice.icingPlus f rig (FeedbackKit.feedback f rig) rig.priceLaw
    ((NegativeAPI.getGuard S f.tuner).snow l)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close
