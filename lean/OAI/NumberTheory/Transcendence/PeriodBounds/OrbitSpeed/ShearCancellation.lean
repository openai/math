module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements

/-!
# Cancellation of shear costs

*Arithmetic estimates* §G2, *p-adic Schanuel* reprise: even on single pairs there can be cancellation
(arbitrarily severe relative loss at the scale used to measure smallness).

Here we exhibit it on actual pairs, even necessarily, in every G.9 grid.
Recall that H is little-oh of log k / k for each such edge.
We pin the antidiagonal edge quantifier including existence of an edge.
By 'edge' here we mean an antidiagonal step in the grid.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates
open scoped Topology

structure Rocks [Digit] {ι : Type} {B : Batch ι} {t : Therm}
    (K : LogScale B.U) (P : PairGauge) (x y : ComplexBandFamily B t Unit) : Prop where
  /-- While H is small, *each* contribution need not be! -/
  strong : ∃ c > (0 : ℝ), ∀ᶠ i in B.U,
    c * (Real.log (K.height i) / K.height i) ≤ min (P.X (x i) (y i)) (P.Y (x i) (y i))
  scaled (a b : ℝ) :
    Tendsto (fun i => P.M (x i) (y i) a b / P.X (x i) (y i)) B.U (𝓝 ((a - b)^2))
  example_pair (ε : ℝ) (h : 0 < ε) : ∃ i, Edge (x i) (y i) ∧
    P.H (x i) (y i) < ε ∧
    P.H (x i) (y i) < ε * min (P.X (x i) (y i)) (P.Y (x i) (y i))

/-- Cancellation examples in every grid. -/
def ShearCancellationLaws : Prop :=
  ∀ [Digit] [Arena.Facts] {ι : Type} {B : Batch ι} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {t : Therm} {P : PairGauge}, Matches P →
    ∀ {K : LogScale B.U}, B.Trace K →
      ∀ {N : ℕ} {W : Square B t} {s}, Grid.Core P K N s W →
        Grid.Diag N (0,1) (1,0) ∧
        ∀ i j, Grid.Diag N i j → Rocks K P (W.raw i) (W.raw j)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
