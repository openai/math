module

public import OAI.NumberTheory.Langlands.FundamentalCurve.NuLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.OffIdentity.Identity

/-!
# Off-identity trace law for the motion representation
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [FullLocal K]

/-- Field-group traces, separation and readout. -/
structure OffLaw (V : HilbRep (TimeGroup K)) : Prop where
  nuLaw : NuLaw K
  off {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    OffIdentity (V.resTime (KF K ι)) (Measure.sum (nu K ι))

end OAI.NumberTheory.Langlands.FundamentalCurve
