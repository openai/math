module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Service
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanRateProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ServiceFolio
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageRed

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Sites Forms HeckeLFunctions
variable {k : Type} [Field k] [Points k] {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable [HaveOmega k] [Points.HeightAPI k] [Points.AccessAPI k]
variable {m : Metering K} {o : K.G.Retained}

theorem CurveService.power_pb (s : CurveService m o) (P : Permission K.G.Z) :
    ((K.g.powerSetup true K.s o P).dec (K.g.board true true _)).pb = ⊤ := by
  have := canRate k
  exact (s.powerFolio P).small.rated.pb_top

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
