module

public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.EulerData.Trace

/-!
# Spectrum cost

Finite nonnegative real combination of character / half-value pairs.
The Euler assignment `D` is a parameter here; for use in cost lower bounds it
will come from motion localizations.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

variable {K : Type} [Group K] [TopologicalSpace K]

/-- A spectrum cost for `Θ` at the test function `h`. -/
def Spectrum (D : Param K → EulerData ℚ) (Θ : K → ℝ) (h : ℝ → ℂ) (q : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Param K) (w : I → ℝ),
    (∀ i, 0 ≤ w i) ∧
    (∀ k, (Θ k : ℂ) = ∑ i, (w i : ℂ) * (P i).char k) ∧
    q = ∑ i, w i * (-((D (P i)).half h).re)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
