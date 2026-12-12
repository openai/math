module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurve

/-!
# SpectatorFieldCosts with a spectator

Companion to Disk and Density: at level four, price the disk field,
also with any constant factors attached.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter MeasureTheory SurfaceEnergy SurfaceMetric
open scoped UpperHalfPlane

structure Receipt [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
    (s : LevelFourModel) (G : ConformalMetric s.line) (ρ : deck s.p → Matrix ι ι ℤ)
    (f : ℍ → StateSpace A t ι) (k : ℝ) : Prop where
  house : StateSpace.House G ρ f
  read (B : Form (StateSpace A t ι)) (hB : Appraisal B) :
    B.J s.p f = G.area.real Set.univ * k ∧
      ∀ c : Tile ℍ, ∀ᵐ z ∂volume.restrict c.source,
        B.cost (f ∘ c) z = k * (‖deriv (fun w => (c w : ℂ)) z‖ / (c z : ℂ).im)^2

local notation "Q" => Bool × Bool

class SpectatorFieldCosts : Prop where
  both (s : LevelFourModel) :
    ∃ (G : ConformalMetric s.line) (ρ : deck s.p → Matrix (Q) (Q) ℤ),
      Fits .hyp s.p G ∧ 0 < G.area.real Set.univ ∧
      IsIntegralRep ρ ∧ (∀ γ, (ρ γ).map Int.cast = labelRot (s.d γ).val) ∧
      ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}, Matches P →
      ∀ a b : ComplexState A t Unit, Arc a b →
        Receipt s G ρ (pairDisk a b) (P.H a b / 4) ∧
          ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : StateSpace A t ι),
            Receipt s G (fun γ => Matrix.fromBlocks (ρ γ) 0 0 1)
              (fun z => (pairDisk a b z).tensor x) (P.H a b / 4)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
