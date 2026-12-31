module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WhirProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CanvasProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.SteamProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensDimProof

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [MiniEtaleAPI R.k] [ECyAPI R.k] [Cup.API R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [ChowPointAPI R.k] [LocalDegreeAPI R.k] [EmbeddingAPI] [FiberDimAPI]
  [EtaleModelAPI R.k] [QPFlatAPI R.k] [ChartPullFlat R.k]
  [ChowModelAPI R.k]
  [R.Valid]
  [RiseAPI R] [AngleLaw R] [WeightAtlasAPI R] [Ground.Basis R.toGround]
  [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]

public theorem rateJoint (S : Shape R) [S.CanopyAPI] [S.BedAPI]
    [S.ChangeLaw] [S.CrossingLaw] [S.WeightLaw] : RateAPI S := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  have : S.Canvas := canvas
  have : Reading.Steam R.k := Reading.steam
  have : Reading.WeightAtlas.Sheer R.k := Reading.sheer
  have : LensDimAPI R.k := lensDimProof
  exact rateProof S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
