module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughParam
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI

/-!
# The spectral spine: local Euler estimates and spectral divisor inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open ArithmeticIntersections FundamentalCurve

class EnoughSpectra : Prop extends EnoughParam where
  [eulerTheory : ParamFamily.EulerTheory]
  spectra {B : Base} [B.Valid] (T : Tower B) [T.Valid] : HasSpectra T.K
  bounds {B : Base} [B.Valid] (T : Tower B) [T.Valid] : EulerBounds T.K
  uniform {B : Base} [B.Valid] (T : Tower B) [T.Valid] : UniformLaw T.K
  analytic : EulerData.SpectralAnalyticTheorem

attribute [instance] EnoughSpectra.eulerTheory EnoughSpectra.spectra EnoughSpectra.bounds
  EnoughSpectra.uniform

end OAI.NumberTheory.Langlands.HeckeLFunctions
