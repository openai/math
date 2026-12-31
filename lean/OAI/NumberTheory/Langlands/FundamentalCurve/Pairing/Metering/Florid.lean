module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.Rules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.Harmonic.WeightPull
public import OAI.Analysis.Langlands.PSquare.SquareHilbert

/-! # Lights for alignment on powers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open Analysis.Langlands

open CategoryTheory Sites Forms HeckeLFunctions CompactlySupported

variable {k : Type} [Field k] [Points k] {K : Kit k}
  (m : Metering K) (d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)

attribute [local instance low] InnerProductSpace.complexToReal

/-- Alignment on the enlarged ordinary chart of a power. -/
abbrev Lights (P : Permission K.G.Z) (t : Tens P.n K.H) (p : P.Dvs K.G.Pt) : Prop :=
  Aligned (K.g.powerOrders false K.s true P) (K.g.board false true _)
    (K.full (K.ord P.n)) m t p

structure Florid [ContinuousConstSMul K.G.Z K.G.Pt] : Prop where
  law (P : Permission K.G.Z) : (K.g.powerOrders false K.s true P).Law
  turn (z p) : d (K.G.turn z p) = TimeGroup.scale z * d p
  pull {P Q : Permission K.G.Z} (f : P ⟶ Q) {t p} :
    m.Lights Q t p → m.Lights P (K.H.pullTens f.sub t) (K.G.divPull f p)
  single (t p) : m.Lights (.single K.G.Z) t p ↔ PSquare.trace t = d (p.1 0)
  unit : ∃ p, d p = 1 ∧ ∀ z, K.G.turn z p = TimeGroup.scale z • p

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
