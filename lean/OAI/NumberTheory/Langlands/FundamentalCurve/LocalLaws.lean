module

public import OAI.NumberTheory.Langlands.ContactSetup
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Output
public import OAI.NumberTheory.Langlands.CompactBasic

/-! Interface: the local contact laws applied to the motion group. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open LocalLaw

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Conclusions of P2 §22.1, on projected stabilizers. At finite places
take any Lie level; at infinity this includes a bound at the full level. -/
class LocalLaws : Prop where
  finite (x : PlacePt K) (h : 0 < x.rational.period)
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (q : K →ₜ* G) :
    letI := x.setupOn q; FiniteLaw (x.DOn q)
  real (x : PlacePt K) (h : x.rational.period = 0) :
    letI := x.setup; RealBound x.D
  realOn (x : PlacePt K) (h : x.rational.period = 0)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (q : K →ₜ* G) :
    letI := x.setupOn q; RealBound (x.DOn q)

end OAI.NumberTheory.Langlands.FundamentalCurve
