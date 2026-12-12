module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinComparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeVariation
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinFiltration
import OAI.NumberTheory.Transcendence.IteratedPeriods.FiberFiltrations
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinLines
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.ParallelTransport
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

/-!
# Existence of the Gauss–Manin connection

The connection constructed by differentiation along coordinate lines
has the prescribed de Rham filtration and the stated variation on
analytic patches.
-/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Geo LogFam GaussManinLines

section

variable {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι}
variable (cal : FamilyCalibration)
include cal
variable [Mixed] [EvalFacts] [Betti.AnRegular]

lemma gaussManinComparison_of_diagram {J : Type} [SmallCategory J] (W : Cell J) (F : J ⥤ SchFT B.R)
    (sm : ∀ j, Smooth (F.obj j).π) (pr : ∀ j, IsProjective (F.obj j).π) (d : ℤ) :
    GaussManinComparison (familyOfDiagram W F sm pr d) := by
  classical
  have g := isGaussManin cal W F sm pr d
  refine ⟨CohomologyFamily.deRhamBundle _, ⟨_, g, fun _ h => eq_of_gaussManin cal h g⟩, fun D h => ?_⟩
  rw [eq_of_gaussManin cal h g]
  exact {
    leibniz := gaussManin_leibniz cal g
    flat := gaussManin_commutes cal g
    filtered := fun _ => coordinateAxis_lowersFiltration W F d sm _
    conn := fun e => connection_apply_of_gaussManin cal e g
  }

public theorem GaussManinTheory.of_comparison : GaussManinTheory := by
  intro ι _ B' X
  obtain ⟨W,h⟩ := PeriodRelations.Adelic.GaussManin.induce X.cell
  have e : familyOfDiagram W (inducedFunctor X.cell.X) X.good.smooth X.good.projective X.d = X := by
    cases X
    unfold familyOfDiagram
    exact (CohomologyFamily.mk.injEq ..).mpr ⟨h,rfl⟩
  rw [← e]
  exact gaussManinComparison_of_diagram cal ..

end

/-- The Gauss–Manin connection with flatness and Griffiths transversality. -/
public theorem GaussManinTheory.holds : GaussManinTheory :=
  @GaussManinTheory.of_comparison FamilyCalibration.holds Geo.Mixed.assembled
    LogFam.EvalFacts.assembled Betti.AnRegular.assembled

/-- Holomorphic and horizontal variation of geometric comparison systems. -/
public theorem FamilyVariation.holds : FamilyVariation :=
  @FamilyVariation.of_gaussManinTheory Geo.Mixed.assembled LogFam.EvalFacts.assembled
    CohomologyFiberFiltrations.holds FamilyCalibration.holds GaussManinTheory.holds

end OAI.NumberTheory.Transcendence.IteratedPeriods
