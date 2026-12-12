module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LiftConstruction
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SamplingCondition

/-!
# ArrayRecovery

For *Arithmetic estimates* §14: printing tickets for a distance estimate.
`Near`: one reading, with disk and realization. The guarantee:
*any* two readings under cleared tickets for the job are close —
so after selection, no need to retain a distance target.

This is an internal lemma, not a statement about particular
constructions the proof in §14 proposes, e.g., not requiring the
tickets to test every strike of a dense set.

* Job signal = `signal k n`; n is replica exponent.
  Distance unit = `uMac k n` (divide to form macroscopic distance).
* A ticket's angles are elements of `Spin`, with probability
  `hue Bool`. In `Disc`, the angles used are the root angles (also
  with probability `hue Bool`).
* `Setup`, `View` and `PD`: see imports.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation ShiftedLattice Filter MeasureTheory VolumeComparison PriceSelection

variable {K Pkt : Type} [Field K]
variable [InterpolationSystem]

/-- Circle point, physical s at angle z. -/
def rim (S : ℝ) (z : Circle) : ℂ := (Real.exp (-S) : ℝ) * (z : ℂ)

namespace Job

variable (j : Job K) (F : Pod ℕ) (σ : K →+* ℂ)
variable (m : Mask (Safe F.b.arch)) [Mask.Full m]

/-- Disk and errors of LemK3prep at these data (without passive). -/
structure Disc (k : ℝ) (n : ℕ) (C' L ε d : ℝ) (f : ℂ → AuxiliaryCompletion F.C m (F.safe j.X)) : Prop where
  holo : WHolo f (Metric.closedBall 0 (Real.exp (-4 * j.S true / 5)))
  strip : ∃ z, ∀ s ∈ Metric.closedBall 0 (Real.exp (-4 * j.S true / 5)),
    Strip (f s) z (L * signal k n)
  continuous : Continuous (fun θ => j.faceA F σ (fun _ => θ))
  error :
    ∫ θ : Spin, dist (AuxiliaryCompletion.put m (j.faceA F σ (fun _ => θ)))
      (f (rim (j.S true) (θ true))) ^ 2 ∂(hue Bool) ≤ (ε * uMac k n)^2
  local_small : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) → dist (f s) (f 0) ≤ ε * uMac k n
  center : |dist (f 0) (AuxiliaryCompletion.put m (j.faceD F σ (fun _ => 1))) / uMac k n - d| ≤ ε

end Job

variable [NumberField K] {D : PD K Pkt}

/-- Draw's furnace. -/
structure Matches (F : Pod ℕ) (v : Draw D) : Prop extends F.Check where
  ultra : F.b.U = D.U
  price : ∀ i, HEq (F.p i) (v.price i)

/-- At some successful realization the center reads d. -/
def Job.Near (j : Job K) (t : Ticket D Spin) (k : ℝ) (n N : ℕ)
    (C' L ε d : ℝ) : Prop :=
  ∃ (F : Pod ℕ) (v : Draw D), Matches F v ∧
    t.Cleared (hue Bool) v (1/2) ∧ j.View k n N F v.σ ∧
    ∃ (m : Mask (Safe F.b.arch)) (_ : Mask.Full m), ∃ f,
      j.Disc F v.σ m k n C' L ε d f

def Job.Tight (j : Job K) (t : Ticket D Spin) (k : ℝ) (n N : ℕ)
    (C' L ε : ℝ) : Prop :=
  ∀ d d', j.Near t k n N C' L ε d → j.Near t k n N C' L ε d' → |d - d'| ≤ 100 * ε

class ArrayRecovery : Prop where
  estimate [InterpolationSystem] (N : ℕ) (C' L βmax ε : ℝ) :
    0 < C' → 1 ≤ L → βmax < 1 → 0 < ε →
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ k : ℝ in atTop,
      ∀ {K Pkt : Type} [Field K] [NumberField K] (D : PD K Pkt)
        (j : Job K) (n : ℕ) (β X : ℝ),
        j.S true = k ^ β → β ≤ βmax → j.Setup k n N X →
        ∃ t : Ticket D Spin,
          t.Printed (hue Bool) (T * (k / j.S true) * X / D.δ) ∧
          j.Tight t k n N C' L ε

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
