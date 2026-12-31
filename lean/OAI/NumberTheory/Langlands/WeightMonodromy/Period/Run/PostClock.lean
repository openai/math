module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Postal

/-!
# Cell heights for postage stamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

variable (r : Run)

/-- The postal kit. Its `Cell s i` is `r.Chip i s`. -/
abbrev kit : Kit r.P UFrame.omega :=
  ⟨fun s i => r.height i s, r.c.few⟩

/-- Stamp arrow from side b to c. -/
abbrev Stamp (A : ℕ → Type) (b c : Bool) := r.kit.Stamp A b c

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run
