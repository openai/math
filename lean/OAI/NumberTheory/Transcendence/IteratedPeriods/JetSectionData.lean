module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AxisTaylorSeries

/-!
# Comparison of Taylor coefficients and covariant derivatives

The section condition provides a formal de Rham row for each Nash section
and specifies how the covariant derivative of that row corresponds to
coordinate differentiation of the section.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.NumberTheory.Transcendence.Schanuel.Osculation

variable {ι e : Type} [Fintype ι] [DecidableEq ι] [Fintype e] [DecidableEq e]
variable {U : Set (Option ι → ℂ)} {k : IntermediateField ℚ ℂ}

/-- Agreement of formal covariant derivatives with derivatives of Nash comparison sections. -/
structure JetSectionData (E : ComparisonFamily U e) (x : ι → ℂ) (d : Coords k e ι) : Prop where
  exists_comparisonRow : ∀ f, HasNashDeRhamRow E (withLineCoordinate x 0) f → ∀ b,
    ∃ v : e → PowerSeries k,
      comparisonSeriesRow (E.comparison (withLineCoordinate x 0)) v = axisTaylorSeries x b f
  covariantDerivative_eq : ∀ f, HasNashDeRhamRow E (withLineCoordinate x 0) f → ∀ b i (v w : e → PowerSeries k),
    comparisonSeriesRow (E.comparison (withLineCoordinate x 0)) v = axisTaylorSeries x b f →
    comparisonSeriesRow (E.comparison (withLineCoordinate x 0)) w =
      axisTaylorSeries x b (coordinateDerivative i f) →
    d.op i v = (i.elim b (fun _ => 1) : ℕ) • w

end OAI.NumberTheory.Transcendence.IteratedPeriods
