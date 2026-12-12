module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.HeightBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

/-! # Packet matching criterion on arithmetic rows (§K5)

This is an input for the arithmetic compiler. It suffices to arrange a
coupling tested just on certain prescribed row probes (not on arbitrary
positive-primitive expressions that may vary after seeing samples).
The compiler is responsible for showing *which* distance comparisons
this licenses; selection is responsible for setting up the matching in
the first place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Calibration Filter

variable {p : Plan}

/-- Samples agree on prescribed row tests satisfying the validity
and cost bounds. Agreement is up to an error decaying relative to
the dimension allowance d. -/
def Matched (f : SelectedScales p) : Prop :=
  ∀ (X : ℕ → ℕ → Type) [∀ n b, Fintype (X n b)] (r : ∀ n b, RowTest (X n b))
    (d e c : ℕ → ℕ → ℝ),
    p.Fits d → p.Budget e → p.Cheap c →
    (∀ᶠ n in p.U, ∀ᶠ b in cloud, (r n b).Valid (p.μ n) (d n b) (e n b) (c n b)) →
    ∀ᶠ i in f.V, ∀ s s', ∀ᶠ b in cloud,
      |((r (f.n i) b).eval (f.σ i s b)).total ⟨_, f.price i s b, .east⟩ -
       ((r (f.n i) b).eval (f.σ i s' b)).total ⟨_, f.price i s' b, .east⟩|
       ≤ d (f.n i) b / p.h (f.n i)^4

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
