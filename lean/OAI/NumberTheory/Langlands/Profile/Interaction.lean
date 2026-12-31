module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Profile interaction and weighted inversion

For profiles `A`, `B` the interaction is
`C(z) = ∫ A(a) R(a) B(az) dκ(a)`.
In Paper 2 the integrals against contact measures of such functions
occur in length and braid formulas (e.g. `fc:O9:contact`, `fc:O11:green`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open _root_.MeasureTheory TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Weighted inversion. In the notation of Paper 2, `check b(z⁻¹)=R(z)b(z)`.
(Not to be confused with `Profile.check`, which has no weight.) -/
def adjoint (A : Profile G) : Profile G := (A.weight 1).check

@[simp] theorem adjoint_inv (A : Profile G) (z : TimeGroup G) :
    A.adjoint z⁻¹ = scale z * A z := by
  simp only [adjoint, check_apply, inv_inv, weight_apply, one_mul, scale]

theorem adjoint_apply (A : Profile G) (z : TimeGroup G) :
    A.adjoint z = scale z⁻¹ * A z⁻¹ := by
  conv_lhs => rw [← inv_inv z, adjoint_inv]

variable [CompactSpace G]

/-- Interaction (weighted correlation). -/
def interaction (A B : Profile G) (z : TimeGroup G) : ℝ :=
  ∫ a, A a * scale a * B (a * z) ∂kappa G

end OAI.NumberTheory.Langlands.Profile
