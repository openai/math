module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.DarkCabinet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal
public import OAI.NumberTheory.Langlands.ShadowBase

/-!
# Unary paint booth at a level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

abbrev enamel (B : Base) [B.R.NeutralTensor] : Scalars B.R.N B.k :=
  B.R.scalarsN.toRingHom

abbrev booth : Scope B.R.N where
  D := L.H.G
  F := (L.horiz false).F.seq L.H.genT

abbrev tint : (booth L).Paint L.H where
  F := (L.horiz false).F
  emb := .id _

abbrev enlarger : TFun L.H.B B.R.B := (L.horiz false).realize.bundleT

abbrev album [Division] : Iris L.H := portrait B.scalar (enlarger L)

/-- Field convention identifying the tape scalars with the ambient data. -/
def Glaze (B : Base) [Algebra K0 B.k] : Prop :=
  ∀ a, B.scalar a = B.R.kEnd (algebraMap K0 B.k a)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
