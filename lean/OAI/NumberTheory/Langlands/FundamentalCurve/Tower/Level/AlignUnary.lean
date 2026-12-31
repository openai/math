module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Game
public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve

/-!
# Unary transfer principle for graph alignment
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Analysis.Langlands

@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions
open scoped InnerProductSpace CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

section
variable [Division]

/-- Gram defect of a row representing a target height vector. -/
def rowDefect {d : Type} [Fintype d] (D : Diagram d L.H.B) (x : d → GaussRat)
    (v : L.height) : ℝ :=
  let y := GaussRat.toComplex ∘ x
  (gram D y y).re + ‖v‖ ^ 2 - 2 * (⟪v.val, B.heightScalar.vec (L.realDiagram D) y⟫_ℂ).re

end

variable [SecondCountableTopology T.K]

/-- Concrete kit with a given harmonic structure. -/
abbrev groundKit (H : Harmonic L.ground.K) : Kit B.k :=
  ⟨L.ground, L.game, L.arena, L.score, H⟩

local notation "Prof" => C_c(L.ground.Pt, ℝ)

structure UnarySlack (s : TopologicalSpace.Compacts L.ground.Pt) (p e e' : Prof) : Prop where
  open_set : IsOpen (s : Set L.ground.Pt)
  fits : (L.game.xOrders L.score).Fits s p
  fits_error : (L.game.xOrders L.score).Fits s e
  fits_error' : (L.game.xOrders L.score).Fits s e'
  nonneg : 0 ≤ e
  slack (x) : x ∈ s → e x < e' x

variable (H : Harmonic L.ground.K) [Forms.Points B.k]

local notation "K" => L.groundKit H

abbrev XApprox (m : Metering K) (s : TopologicalSpace.Compacts L.ground.Pt)
    (t : Tens 1 H) (p e : Prof) (ε : ℝ) : Prop :=
  ∃ E, Approx (L.game.xOrders L.score) (L.game.origin _) ((K).full ((K).ord 1)) m
    s t p e ε E

variable [Division]

/-- Transfer laws. `plain` uses a loop without widths; `square` uses a trek
over the twice-square of a row. -/
structure Unary (m : Metering K) (i : H →ₗᵢ[ℂ] L.height) : Prop where
  plain {X : L.H.Bundle} {s} {p e e' : Prof} {b ε : ℝ} :
    L.UnarySlack s p e e' →
    L.Move X X p e b →
    b < ε →
    L.XApprox H m s 0 p e' ε
  square {d : Type} [Fintype d] {D : Diagram d L.H.B} {x : d → GaussRat}
    {v : H} {s} {p e e' : Prof} {b a ε : ℝ} :
    L.UnarySlack s p e e' →
    L.hScalar.Horizontal D →
    L.Move (D 0) (D (twice x)) p e b →
    0 ≤ a →
    L.rowDefect D x (i v) ≤ a ^ 2 →
    b + 8 * a * (a + ‖v‖) < ε →
    L.XApprox H m s (Tens.single 0 (2 • PSquare.mul ℝ v v)) p e' ε

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
