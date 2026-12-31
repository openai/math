module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.Analysis.Langlands.PSquare.SquareHilbert

/-! # Unary alignment, ordinary stack chart -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Analysis.Langlands

open Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)

open Forms HeckeLFunctions
open scoped CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable [Points B.k] [L.CompactLaws] {H : Harmonic L.ground.K}
  (m : Metering (L.kit H))

abbrev sings (s : Finset Pitch) (t : PSquare ℝ (Legs 1 H)) (p : C_c(L.CompactPt, ℝ)) : Prop :=
  Aligns (L.game.xOrders L.score) (L.game.origin _) ((L.kit H).full ((L.kit H).ord 1)) m
    (L.venue s) (L.octave s) t p

/-- Two unary inputs suffice, at any single pitch. -/
structure Melody (v : Pitch) : Prop where
  square (x : Legs 1 H) :
    L.sings m {v} (PSquare.sq ℝ x) (‖x‖ ^ 2 • L.cycleUnit v)
  tune {s} : v ∈ s → ∀ p, L.Forte s p → L.sings m s 0 (L.tune v p)

/-- Unary attainment via alignment. -/
def Music : Prop :=
  ∀ (t : PSquare ℝ (Legs 1 H)) (p : C_c(L.CompactPt, ℝ)), PSquare.trace t = L.divDeg p →
    Aligned (L.game.xOrders L.score) (L.game.origin _) ((L.kit H).full ((L.kit H).ord 1)) m t p

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
