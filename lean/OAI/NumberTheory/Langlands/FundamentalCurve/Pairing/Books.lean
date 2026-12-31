module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Library
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanServe
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ServiceBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanRateProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanServeProof

/-! End of descent mechanism. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms

theorem Library.proved (k : Type) [Field k] [Points k] [HaveOmega k]
    [Points.HeightAPI k] [Points.AccessAPI k] : Library k := by
  have := canRate k
  exact library

theorem CanServe.proved (k : Type) [Field k] [Points k] [HaveComponent k] :
    CanServe k := by
  exact canServe

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
