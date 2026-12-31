module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SlitLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PrimeClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.EngineClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPWClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Finite

/-!
# Finite slit law

Conclusion of P2 finite-place local contact theorem,
conditional on upstream experiment supply.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

public theorem finiteSlitLaw : FiniteSlitLaw := by
  exact prime_slit Kernel.engine angularFinite poissonPW

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
