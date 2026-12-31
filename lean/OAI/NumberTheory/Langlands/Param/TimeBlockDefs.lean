module

public import OAI.NumberTheory.Langlands.Param.FactorDefs
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.ParamTwist

/-!
# Blocks relative to a time map

Under the time hypotheses, every irreducible is a unique real twist of a unitary irreducible.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]

/-- An irreducible unitary representation twisted by a real exponent. -/
def timeBlock (σ : UDual G) (x : ℝ) : Param G :=
  σ.toParam.twist x

@[simp] theorem dim_timeBlock (σ : UDual G) (x : ℝ) :
    (timeBlock σ x).dim = σ.dim := by
  simp only [timeBlock, dim_twist, UDual.dim_toParam]

@[simp] theorem timeBlock_zero (σ : UDual G) : timeBlock σ 0 = σ.toParam := by
  simp only [timeBlock, Complex.ofReal_zero, twist_zero]

/-- Time block decomposition. -/
def timeBlocks (P : Param G) : Multiset (UDual G × ℝ) :=
  P.decode (fun x => timeBlock x.1 x.2) (fun _ => True)

end OAI.NumberTheory.Langlands.Param
