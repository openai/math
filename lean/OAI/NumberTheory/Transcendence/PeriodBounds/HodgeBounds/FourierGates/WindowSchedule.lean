module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GateComparison

/-!
# Window schedule

A calendar fixes per-index counts, used also outside a particular
cloud ultrafilter (e.g. to construct a family of tests for
Prop. K5 concentration). A board is the corresponding datum with
*fixed* window count.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open VolumeComparison Filter

structure Calendar where
  window : ℕ → ℕ+
  size : ℕ → ℕ+

/-- Rounds the two prescription counts for all sufficiently large b. -/
def Calendar.Due (w : Calendar) (k S R H θ : ℝ) : Prop :=
  ∀ᶠ b in atTop, Pick k S R H θ (tick b) (w.window b) (w.size b)

def Calendar.board (w : Calendar) (p : ℕ+) : Board ℕ where
  P := p
  m b := w.size b
  pos := inferInstance
  wide := by intro; infer_instance

/-- Boards (independent of mesh): standard growth condition on the sample number. -/
def Board.Speed (w : Board ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ b in atTop, tick b * (w.N b : ℝ) ≤ C

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
