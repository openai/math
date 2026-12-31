module

public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.MerUnits.Exponent

/-!
# Monodromy correction to epsilon factors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Determinant of minus geometric Frobenius times q^(-s). No inertia invariants taken
implicitly. Single valued independent of Frobenius lift on unramified Weil parameters. -/
def frobMonomial (A : Param W) : MerUnits :=
  MerUnits.const ((-1 : ℂˣ) ^ A.dim * A.detUnit (frob W)⁻¹) *
    MerUnits.expLinear (-(↑(Real.log (q W) * A.dim) : ℂ))

theorem hasDegree_frobMonomial (A : Param W) :
    A.frobMonomial.HasDegree (q W) A.dim := by
  rw [MerUnits.HasDegree, Int.cast_natCast]
  exact ⟨_, rfl⟩

variable (P : Param (W × SU2))

/-- Determinant of −q^(−s)Φ on V^I / (ker N)^I, Φ geometric Frobenius. -/
def monodromyCorrection : MerUnits :=
  (P.weilPart.fixed (inertia W)).frobMonomial / P.eulerPart.frobMonomial

theorem hasDegree_monodromyCorrection :
    P.monodromyCorrection.HasDegree (q W)
      ((P.weilPart.fixedDim (inertia W) : ℤ) - P.eulerPart.dim) := by
  rw [← dim_fixed]
  exact MerUnits.HasDegree.div (hasDegree_frobMonomial _) (hasDegree_frobMonomial _)

end OAI.NumberTheory.Langlands.Param
