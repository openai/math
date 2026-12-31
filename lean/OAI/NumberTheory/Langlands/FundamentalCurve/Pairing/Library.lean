module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Service
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Chosen
public import OAI.NumberTheory.Langlands.Leaves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Verse

/-! # Interface for constructing lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

/-- Output at stack level. -/
structure StackBook (m : Metering K) (o : K.G.Retained) : Prop
    extends K.g.StackLeaves K.s o K.H (m.xLeaf o) where
  verse : Verse m (K.g.origin _) (K.full (K.ord 1))
    (K.g.xOrders K.s) (K.g.origin _) (K.full (K.ord 1)) (m.xLeaf o)

/-- Output at curve level. -/
structure CurveBook (m : Metering K) (o : K.G.Retained) : Prop
    extends K.g.CurveLeaves K.s o K.H (m.cLeaf o) (m.powerLeaf o) where
  verse : Verse m (K.g.board true true _) (K.full (K.ord 1))
    (K.g.yOrders false K.s true) (K.g.board false true _) (K.full (K.ord 1)) (m.cLeaf o)
  powerVerse (P : Permission K.G.Z) : Verse m (K.g.board true true _) (K.full (K.ord P.n))
    (K.g.powerOrders false K.s true P) (K.g.board false true _) (K.full (K.ord P.n)) (m.powerLeaf o P)

class Library (k : Type) [Field k] [Points k] : Prop where
  stack {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt] {m : Metering K} {o} :
    StackService m o → StackBook m o
  curve {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt] {m : Metering K} {o} :
    CurveService m o → CurveBook m o
  leaves {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt] {m : Metering K} {o} :
    StackService m o → CurveService m o →
      K.g.Leaves K.s o K.H (m.xLeaf o) (m.cLeaf o) (m.powerLeaf o)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
