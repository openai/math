module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A family of readings suited to variable trials
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open MeasureTheory

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {Ω : Type} [MeasurableSpace Ω]

/-- A regular family of readings suited to variable measurable trials. -/
structure Scope (μ : Measure Ω) (p : Ω → ℝ → WinRead S) : Prop where
  lines (z) : Lines (p z)
  val {X} {I : Type} (t : PPTrial S.pred I X) (d : Ω → ℝ) (a : I → Ω → ℝ) :
    Measurable d → (∀ i, Measurable (a i)) →
    AEStronglyMeasurable (fun z => (p z (d z)).val t id (fun i => a i z)) μ

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
