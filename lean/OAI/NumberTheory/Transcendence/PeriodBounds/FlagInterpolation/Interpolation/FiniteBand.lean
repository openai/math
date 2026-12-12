module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Interpolants
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalRestriction

/-!
# Readings for finite-band disk interpolation

ActiveFiltration distance and size; the disk notion; sequence indexing.
Credits as before. Compare also LocalEstimates/Exam/Macroscopy on distances.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω I : Type}

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet

@[expose] public section

section
variable [Digit] [Arena.Facts] {B : Batch Ω} {X : Ω → Type}
    [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)]

abbrev Points (R : Ω → ℝ) :=
  {z : Ω → ℂ // ∀ ω, ‖z ω‖ ≤ R ω}

def wrap (R : Ω → ℝ) (h : ∀ ω, 0 ≤ R ω) (z : Ω → ℂ) : Points R :=
  ⟨fun ω => if ‖z ω‖ ≤ R ω then z ω else 0,
    fun ω => by dsimp; split_ifs with hz; exact hz; simpa using h ω⟩

def FillsEverywhere (l u : ℝ) (R : Ω → ℝ) (x : Points R → Obj B X) : Prop :=
  ∃ p : ∀ ω, ℂ → (B.arena ω) (X ω),
    (∀ ω, Pool l u (R ω) (p ω)) ∧
    ∀ z : Points R, Raw.Shows (fun ω => p ω (z.val ω)) (x z)

end

class Decoder : Prop extends Arena.Facts where
  signal [Digit] {Ω : Type} {B : Batch Ω} {X : Ω → Type} {T : ℝ} (hp : 0 < T) (x y : Raw B X) :
    x.sq y = 0 ↔
      Tendsto (fun ω => √(B.weight ω) * dist (x ω) (y ω) / T) B.U (𝓝 0)

  reads [Digit] {Ω : Type} {B : Batch Ω} {X : Ω → Type}
      [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)] [B.Narrow X]
      {x y : Raw B X} {a : Obj B X} (hx : x.Shows a) (hy : y.Bounded) :
    y.Shows a ↔ x.sq y = 0
  level [Digit] {Ω : Type} {B : Batch Ω} {X : Ω → Type}
      [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)] [B.Narrow X]
      {l u} (h : l < u) (x y : Obj B X) :
    x.size l u = y.size l u ↔ x.length = y.length
  coors {X : Type 1} [MetricSpace X] [WSpace X]
      (p : ℂ → X) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    WHolo p (closedBall c r) ↔
    WHolo (fun z => p (c + r * z)) (closedBall 0 1)
  seq [Digit] {Ω : Type} {B : Batch Ω} {X : Ω → Type}
      [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)]
      (l u : ℝ) {R} (hr : ∀ ω, 0 ≤ R ω) (x : Points R → Obj B X) :
    FillsEverywhere l u R x ↔ FillsOn l u R (fun z => x (wrap R hr z))

end

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
