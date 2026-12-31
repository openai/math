module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Annual sight of a scalar

Two normalizations for the EP estimate, always compared to the
underlying Bench rank. `Sight` is the simpler bound without a scalar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I}

def Viewer.Sight (v : Viewer M) (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, ∀ X, (v.lamp i).ν ((v.lamp i).eval X) ≤ (M.bench i).rank X

/-- Scalar act and defect bound on every wire. -/
def Sun.Visible (c : Sun M) (v : Viewer M) (U : UFrame I) (δ : ℝ) : Prop :=
  ∃ a : ∀ i, Scalar (v.lamp i).C,
    ∀ᶠ i in U.f, ∀ X,
      c.acts v i X = (a i).app ((v.lamp i).eval X) ∧
      (v.lamp i).factor *
        (len _ ((v.lamp i).eval X) - (len _).rk ((a i).app ((v.lamp i).eval X))) ≤
        δ * (M.bench i).rank X

def Machine.SmallWire (M : Machine I) (U : UFrame I) (p : Batch M.N) (b : ℝ) : Prop :=
  ∀ᶠ i in U.f, (M.bench i).rank (M.value p i) ≤ b

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
