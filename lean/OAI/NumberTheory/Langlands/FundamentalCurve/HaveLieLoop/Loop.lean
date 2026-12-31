module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LoopSong
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Swung.LoopSteps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.SwungSteps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToothSteps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RunAtlas
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingClosureAria
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMatch.WireMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveChime.PairingClosureChime
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.FundamentalCurve.DispProofClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveEnvelopeSupply.Envelope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceInstance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveResidual.Residual

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower.Level

attribute [local instance]
  HaveAria.proved HaveMatch.proved HaveAtlas.proved BaseFormCompleteAPI.proved
  HaveSpot.proved HaveWindowDepth.proved SetupPricesAPI.proof
  HaveChime.proved HaveDisplacement.proved HaveEnvelopeSupply.proved
  TotalKit.proved TotalOnKit.proved TraceKit.proved SlopeKit.proved
  HaveCompact.proved HaveResidual.proved

public theorem HaveLieLoop.proved : HaveLieLoop := by
  constructor
  intro B _ _ T _ _ q _ s p v hv hp
  let := (lie q).tooth_steps
  obtain ⟨A, _, _⟩ := HaveAtlas.valid T
  have run := A.runSetup q
  have swung : Swung q (A.proj (lie q)) := swung_steps run (A.proj_isTape _) B.heightScalar_valid
    B.exists_ec (T.displacement q)
  exact Swung.loop swung run (by rw [A.uses]; trivial) hp hv

end OAI.NumberTheory.Langlands.FundamentalCurve
