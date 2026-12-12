module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection

/-!
# Archimedean points avoiding small exceptional sets

The avoidance property requires the selected archimedean points to miss any
prescribed family of exceptional sets whose mass tends to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints

open OAI.NumberTheory.Transcendence.Schanuel Filter

/-- The selected points avoid any prescribed sequence of exceptions of vanishing mass. -/
def AvoidsSmallExceptions {p : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan} (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales p) : Prop :=
  ∀ r : ℕ → ℕ → Set Places.Arch,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in p.U, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, (p.μ n).mass (r n b) ≤ ε) →
    ∀ᶠ i in f.V, ∀ v, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, f.σ i v b ∉ r (f.n i) b

end OAI.NumberTheory.Transcendence.PadicSchanuel.ComplexPoints
