module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Print
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud

/-! Output of Mirror stage. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Var
open scoped Ac Space
set_option autoImplicit false

variable [Division] [TorsionData] [Phases]
variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel N] [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable [LengthComplete C] [Space N] [Space C] {S : Stage M N C}

/-- Whatever the grading/ultralimit choices conforming to these axioms,
the marker interface is available. -/
def Marks {I Λ : Type} [Fintype Λ] (U : UFrame I)
    {X : I → C} (r : Negative S X Λ) (τ : BaseToll Λ) : Prop :=
  ∀ {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    [Space D] [SpaceTensor D] {z : D} (p : Print U r z)
    (e : Exhibition Λ X z),
    p.hub.Linear → p.Ready τ e.free e.bid →
    e.cell = p.cell → e.land = p.land → e.toll = wordToll τ →
    e.Stamped N

variable (S)

def Illustrated : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (τ : BaseToll Λ) (I : Type) (U : UFrame I), U.CI ∧
    ∃ (x : I → C) (r : Negative S x Λ),
      IsCloud U r τ ∧ Marks U r τ

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
