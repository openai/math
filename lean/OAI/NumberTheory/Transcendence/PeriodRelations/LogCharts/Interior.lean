module

public import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Forms
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Fiber
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.FiberComparison
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact
import OAI.NumberTheory.Transcendence.Geo.Log.Open

/-!
# Logarithmic cohomology on the smooth interior

Restriction identifies logarithmic cohomology with ordinary de Rham
cohomology on the interior. Freeness of the logarithmic groups implies
that the ordinary groups commute with arbitrary base change.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts

open AlgebraicGeometry Marked Marked.LogRecipe

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsRegularRing R]

/-- The restriction map from logarithmic cohomology is a linear equivalence
onto the algebraic de Rham cohomology of the smooth interior. -/
public theorem exists_interiorLinearEquiv (V : Cell (SNC R)) (j : ℤ) :
    ∃ e : LH V j ≃ₗ[R] (inside V).HN j, ∀ z, e z = restrictClass V z := by
  have linear : (restrict V).Linear R := V.cohAlong_linear _ Geo.LogOpen_linear
  let restriction : LH V j →ₗ[R] (inside V).HN j :=
    { (restrict V).H j with map_smul' := linear.H_smul }
  exact ⟨LinearEquiv.ofBijective restriction (qiso_restrict V j), fun _ => rfl⟩

/-- De Rham cohomology on the interior commutes with base change via the
actual pullback on cohomology. -/
public theorem interior_isBaseChange [LogFam.EvalFacts]
    (V : Cell (SNC R)) (h : Uniform V)
    {B : Type} [CommRing B] {σ : R →+* B} (x : Fiber (inside V) σ) (i : ℤ) :
    IsBC σ (x.π.pullN i) := by
  have smooth (j) : Smooth ((inside V).X j).π :=
    inferInstanceAs (Smooth (V.X j).U.π)
  refine (Adelic.GaussManin.rbc smooth x).isBC i (.inr fun j _ => ?_)
  have := h.free j
  obtain ⟨e, _⟩ := exists_interiorLinearEquiv V j
  exact Module.Flat.of_linearEquiv e.symm

end OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts
