module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPLimit
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPRight
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

namespace Period

open Weave

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc
  Coeffs.Arrow.hcell CxSh.sectionCx CxSh.Arrow.rg CxSh.god CxSh.Hom.rg
  Deligne.extend Deligne.extendMap Deligne.unit

variable (p : ℕ) [Fact p.Prime]

abbrev truncated :=
  cohMap (snTruncate p).extend

theorem logSeries_eq : LogSeries p = (Ωc p).rg :=
  funext fun _ => (Geo.Log_eq _).trans (LogFam.DR_eq (snF p))

/-- Truncation expressed over the logarithmic de Rham series. -/
def logTruncate : (LogSeries p).Map (ΩSeries p) := by
  rw [logSeries_eq p]
  exact snTruncate p

abbrev truncation : (LogSeries p).extend.coh.Map (ΩSeries p).extend.coh :=
  cohMap (logTruncate p).extend

abbrev basicMap : (SSeries p).extend.coh.Map (ΩSeries p).extend.coh :=
  cohMap (snBasicMap p).extend

def zigzag {q : ℕ} [Fact q.Prime] {D B C T P : Fam q}
    (lift : B.Map D) (truncate : B.Map T) (basic : C.Map T) (right : C.Rel P) : D.Rel P :=
  fun L X i x t =>
    ∃ y, lift L X i y = x ∧
      ∃ z, basic L X i z = truncate L X i y ∧ right L X i z t

/-- The period comparison, at each truncation length, specified by a zigzag.

* Represent a de Rham class by an extended log class.
* Reduce modulo the filtration step and lift the result to generic U
  (still extended from SNC pairs).
* Compute periods via `Right`: compare with an arithmetic U class up to denominators,
  then evaluate in PD at all p-adic lengths. -/
def Witness : System :=
  fun p _ => zigzag (liftLog p) (truncation p) (basicMap p) (Right p)

end Period

/-- The absolute period comparison (direction de Rham to étale).
Chosen by epsilon, requiring agreement at all finite filtration lengths. -/
@[irreducible]
def comparisonPP : PP :=
  Period.Witness.comparison

/-- The zigzag is sound (in particular, existence and uniqueness
of result at each length; finite dimensionality so passage to the limit works);
its comparison has the properties Spec and Model. -/
class AbsoluteComparison : Prop extends comparisonPP.Model where
  sound : Period.Witness.Sound

end OAI.NumberTheory.Transcendence.Deep
