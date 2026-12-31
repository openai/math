module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Package
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.HeckeLFunctions.TowerPackage
import OAI.NumberTheory.Langlands.EulerData.Eta

/-!
# Harmonic spectrum of each tower
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions
open scoped ED.Standard

attribute [local instance] HaveHarmonic.proved

theorem spectralPackage {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    SpectralPackage T.harmonic := by
  exact tower_package EulerData.determinantEta T T.harmonic

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
