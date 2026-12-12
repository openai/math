module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ExternalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open J Matrix Deep Effective

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n]

/-- Bound algorithm goal. -/
def task (X : Sys K n) : ETask := FIND b, Widespread X b

def periodAlgorithm (geo : GeoPred) : Prop :=
  SysReduction (sysPeriodData geo) (fun _ _ _ _ _ _ X => task X)

/-- Bound algorithm on expression input (as in Theorem J). -/
def algorithm (seed : SysData) : Prop :=
  Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
    (i : EFI) (e : GeoExpr K i),
    nfData K ⟶ₑ e.input seed ⟶ₑ
    INPUT s : GL i ℚ, ALL (X : Sys K i) (_ : e.Fits X),
      task (framed X s))

open Codec in
/-- Same, in explicit format. -/
def external (pp : PP) : Prop :=
  Codec.Algorithm External.Input.fmt (fun x : External.Input pp =>
    provide fun b => require (Widespread x.target b) (.nat b))

/-- **Adelic lifting with explicit thresholds** (Paper 1, thm:J-lift).

For any geometric system and its cover/report (as in Theorem J),
the lifting theorem holds; moreover

* The full integral image threshold can be taken to be the report's
  image-description bound.
* A second bound suffices for both the crystalline and unramified
  conclusions, and can be any `Widespread` bound of the input system
  (over its given base, before passing to component field).
* This second bound is found by a single algorithm; no report or
  stability promise is needed at this step. Thus one can always
  effectively get both thresholds when computing a report as in
  Theorem J.
-/
structure Theorem : Prop where
  exists_bound : AllSys (Geometric comparisonPP)
    (fun _ _ _ _ _ X => ∃ b, Widespread X b)
  lift : AllSys (Geometric comparisonPP)
    (fun _ _ _ _ _ X => ∀ b, Widespread X b → ∀ r, CorrectFor X r → Enhanced X r b)
  algorithm : algorithm (geoSeed comparisonPP)
  period : periodAlgorithm (Geometric comparisonPP)
  external : external comparisonPP

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
