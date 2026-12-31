module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.ChartEqn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Cartesian

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Sites CategoryTheory

variable {W k : Type} [CommRing k] {P : Pool W}
variable {M : Type} {m : M → Model k P} (B : Stage m)

/-- The stack of the stage, represented by a category fibred in groupoids. -/
abbrev stack : Display k := B.recordChart.model

/-- The affine chart test. -/
abbrev origin : B.stack.Test := B.recordChart.universal

/-- Structure map to the chart. -/
abbrev coeffAt (a : B.stack.Test) : B.Chart →ₐ[k] a.base.unop :=
  coeff (Record.Chart.pt a)

/-- Row-stable ideal defines an equation. -/
def stackEq (I : Ideal B.Chart) : B.stack.Eqn := B.recordChart.eqn I

theorem stackEq_origin (I : Ideal B.Chart) (h : ∀ r, I.map (B.rowMap r) = I) :
    (B.stackEq I).on B.origin = I :=
  B.recordChart.eqn_universal I h

theorem on_eq (I : B.stack.Eqn) (a) :
    I.on a = (I.on B.origin).map (B.coeffAt a) := by
  have h := I.map (Record.Chart.toChart a)
  rw [Record.Chart.base_toChart] at h
  exact h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
