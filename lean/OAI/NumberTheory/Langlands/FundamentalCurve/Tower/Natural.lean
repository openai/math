module

public import OAI.NumberTheory.Langlands.Harmonic.NaturalKernel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cohomology

/-!
# Activating natural kernel comparison
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions ED
open scoped ED.Standard
open scoped Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveHarmonic.proved

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

local notation "lvl " t:max => (Level.full (T := t))

theorem naturalKernel : T.harmonic.NaturalKernel (lvl T).ground (lvl T).divDegC := by
  exact T.choral.natural

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
