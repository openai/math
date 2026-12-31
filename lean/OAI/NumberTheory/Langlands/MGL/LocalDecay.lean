module

public import OAI.NumberTheory.Langlands.MGL.Ratios
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Local diagonal growth condition for Whittaker functions

Minimal here; not intended for sharp exponents, just as input to global growth estimates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- A single estimate, with fixed polynomial degree `d`, ratio decay order `J`,
and constant `C`. -/
def LocalDecayEstimate (W : MGL n K → ℂ) (d J : ℕ) (C : ℝ) : Prop :=
  ∀ (a : Fin n → Kˣ) (k : maxK n K),
    ‖W (diag a * k.val)‖ * ratios a ^ J ≤ C * diagWeight a ^ d

def LocalDecay (W : MGL n K → ℂ) : Prop :=
  ∃ d, ∀ J, ∃ C, 0 < C ∧ LocalDecayEstimate W d J C

end OAI.NumberTheory.Langlands.MGL
