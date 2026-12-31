module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskConfig
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.DuskHarmony
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskPit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FieldBook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented

/-!
# A stellar watch

The virtues needed of a dusk watch, without regard to year,
daylight etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [VelocityKit.{0}]
variable {W : Palace S} [W.Excellent] {T : Tower W.B} [T.Valid]
variable [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]

/-- A stellar watch. -/
structure Watch.Stellar (a : Watch W T) : Prop where
  reaches : ∃ n, S.split = W.P.K n
  virtues : a.Virtues
  aligned : a.Aligned
  authentic : AuthenticPolicy (config S) T.K
  loc [HaveStabilizers] : PicardLoc T.K
  picard : PicardLaws T.K
  hushing : Hushing T
  finite [HaveStabilizers] : PicardFinite T.K
  absorption : Absorption T.K
  donor : DonorLaws T.K
  scope : ScopeAPI T
  second : SecondCountableTopology T.K
  secant : T.SecantLaws
  le : (level W T).H ≤ (gal W T).H
  tuned : (pit W T).Tuned W.gears a.box W.f.tuner
  forecast : (pit W T).Multitalented a.box (gal W T).H

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
