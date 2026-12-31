module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateCombine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensDimAPI.LensDim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas.WheelCap
public import OAI.NumberTheory.Langlands.AG.EmbeddingAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.Rated
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SheetProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.RootProof

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k] [CycleAPI R.k] [FlatAPI R.k]
  [EulerAPI R.k] [CarrierAPI R.k] [RiseAPI R] [Reading.Steam R.k]
  [AngleLaw R] [Ground.Basis R.toGround] [ChowPointAPI R.k] [LocalDegreeAPI R.k]
  [WeightAtlasAPI R] [Reading.WeightAtlas.Sheer R.k] [EmbeddingAPI] [LensDimAPI R.k] [R.Valid]

public theorem rateProof (S : Shape R) [S.Canvas] [S.CanopyAPI] [S.BedAPI]
    [S.ChangeLaw] [S.CrossingLaw] : RateAPI S := by
  have : S.EnvelopeAPI := sheetProof Canvas.pqp (fun l _ => (S.bed l).fresh.toAiry)
  exact rateCombine
    (fun r ho _ hν => Reading.service r ho hν)
    (fun _ ho _ hν _ d => d.rootRate ho hν)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
