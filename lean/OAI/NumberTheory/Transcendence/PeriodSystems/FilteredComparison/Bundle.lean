module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LogForms.Filtration

/-!
# Filtered relative cohomology of good diagrams
-/

namespace OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison

open _root_.AlgebraicGeometry CategoryTheory
open Geo PeriodRelations PeriodRelations.Marked PeriodRelations.LogCharts IteratedPeriods LogRecipe LogForms

/-- Relative log cohomology and its actual filtration as vector bundles:
all degrees.
Base change to regular affines, in particular fields.
Split injections from the filtration pieces. -/
public structure FilteredBundle {A : Type} [CommRing A] (X : Cell (SNC A)) : Prop where
  finite (i : ℤ) : Module.Finite A (LH X i)
  projective (i : ℤ) : Module.Projective A (LH X i)
  bc {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (i : ℤ) :
    IsBC t ((base X t).H i)
  split (p i : ℤ) :
    ∃ g : LH X i →ₗ[A] FH X p i, g ∘ₗ inc X p i = LinearMap.id
  filtered {B : Type} [CommRing B] [IsRegularRing B] (t : A →+* B) (p i : ℤ) :
    IsBC t ((filteredBase X t p).H i)
  square {B : Type} [CommRing B] (t : A →+* B) (p i : ℤ) (x : FH X p i) :
    (base X t).H i (inc X p i x) =
      inc (outer X t) p i ((filteredBase X t p).H i x)

end OAI.NumberTheory.Transcendence.PeriodSystems.FilteredComparison
