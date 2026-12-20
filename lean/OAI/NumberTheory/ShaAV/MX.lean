module

public import OAI.NumberTheory.ShaAV.MX.Theory
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Line.Shift
public import OAI.NumberTheory.ShaAV.Disc.Defs

import OAI.NumberTheory.ShaAV.MX.Assembly.Combine
import OAI.NumberTheory.ShaAV.MX.Assembly.Realize
import OAI.NumberTheory.ShaAV.MX.Assembly.Costs
import OAI.NumberTheory.ShaAV.MX.Path.Proof
import OAI.NumberTheory.ShaAV.MX.Eval.Proof
import OAI.NumberTheory.ShaAV.MX.RI.WordProof
import OAI.NumberTheory.ShaAV.MX.RI.WordLocalProof
import OAI.NumberTheory.ShaAV.MX.GridRI.Proof
import OAI.NumberTheory.ShaAV.MX.RI.Proof
import OAI.NumberTheory.ShaAV.MX.Bridge.Proof
import OAI.NumberTheory.ShaAV.MX.Loc.Kit
import OAI.NumberTheory.ShaAV.MX.Path.WalkProof
import OAI.NumberTheory.ShaAV.SF.Jets.Complete


namespace SAV.MX

/-- Obtain the matrix kit at sufficiently large parameters. -/
public theorem theory
    [SmoothKit] [DiscKit] [MetricKit] [TorusKit] [ArchTorusKit] [ShiftLaw] [NNData] [NNTheory] :
    Theory := by
  letI := Path.pathKit
  letI := evalKit
  letI := gridRIKit
  letI := bridgeKit
  letI := localizationKit
  letI := Path.walkKit
  apply ofTransfers OAI.NumberTheory.ShaFiniteness.Jets.Raw.Theory.kit
  intro X _ _ _ F _ hF
  exact transfers X F hF (realize X F hF) (costs X)

end SAV.MX
