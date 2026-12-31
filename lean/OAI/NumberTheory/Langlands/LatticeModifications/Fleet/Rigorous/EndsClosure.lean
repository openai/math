module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Slow
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Reprise
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! Closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

set_option autoImplicit false

universe u

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

theorem Rigorous.ends (hf : f.Rigorous) (l : S.Scope p) :
    f.Ends.{u} l := by
  let := Campus.Close.feedbackKit
  let := haveTrajectory
  intro I; exact reprise_ends hf l

theorem Rigorous.slowService (hf : f.Rigorous) (l : S.Scope p) :
    f.SlowService.{u} l := by
  let := Campus.Close.feedbackKit
  let := haveTrajectory
  intro I; exact reprise_slow hf l

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet

