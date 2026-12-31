module

public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-! # Weight convention for reciprocity -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]

/-- Homogeneous of weight `w`, i.e. unitary after a common twist.
Sign convention agrees with absolute values of geometric Frobenius
(its time is minus log-residue-size). Tate(1) has weight −2. -/
def HasWeight (P : Param G) (w : ℤ) : Prop :=
  (P.twist ((w : ℂ) / 2)).Unitary

@[simp] theorem hasWeight_zero {P : Param G} : P.HasWeight 0 ↔ P.Unitary := by
  simp [HasWeight]

end OAI.NumberTheory.Langlands.Param
