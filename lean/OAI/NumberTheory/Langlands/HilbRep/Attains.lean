module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg

/-! A certificate of attainment used for real mode dimensions in P2 alignment. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HilbRep

open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- At least `d` real-linearly independent vectors having diagonal coefficient
a real-linear combination of matrix coefficients (real and imaginary
parts) of the given mode. -/
def Attains (V : HilbRep (TimeGroup G)) (p : TimeMode G) (d : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : ι → V),
    d ≤ Fintype.card ι ∧ LinearIndependent ℝ X ∧
      ∀ i, ∃ l : p.Mat →ₗ[ℝ] ℝ, ∀ z, (⟪X i, V.ρ z (X i)⟫_ℂ).re = l (p.ρ z)

end OAI.NumberTheory.Langlands.HilbRep
