module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.LogBundle
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Connection

/-!
# KatzIdentification: Katz identification

In geometric panel coordinates, the algebraic connection
is given by the Katz–Oda recipe (absolute log de Rham,
over the number field, modulo the two-base-form filtration step,
and taking the connecting map). Chartwise description on arbitrary
framed presentations with base coordinates.

Uses/adapts this project throughout, especially the Katz constructions for iterated periods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
open MarkedSystems OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open LogFam LogSch in
/-- Repeats the logarithmic map for iterated periods (trade: smaller statement imports,
performance vs using HMapEquiv directly). -/
def espalierMap {A J : Type} [CommRing A] [SmallCategory J]
    (W : Cell J) (F : J ⥤ SNC A) (i : ℤ) :
    letI := drScalar (F ⋙ SnPair.log (Sp A)) (spScalars A)
    ((W.map F).coh (Geo.Log A)).H i ≃ₗ[A] hcell (F ⋙ SnPair.log (Sp A)) W i :=
  W.HMapEquiv F (Geo.Log A) A i

/-- Calibration of the connection in geometric systems, *Arithmetic estimates* §8. -/
def KatzIdentification : Prop :=
  ∀ {H : Hall} {ι : Type} [Fintype ι] {t : ι → H.A}, Etched t →
  ∀ {J : Type} [SmallCategory J] (W : Cell J) (F : J ⥤ SNC H.A),
  -- Connecting roof over H.E for the diagram
  (∃ L, ComputesConnection H.E (F ⋙ SnPair.log (Sp H.A)) t L) ∧
  -- It gives the geometric panel connection
  ∀ L, ComputesConnection H.E (F ⋙ SnPair.log (Sp H.A)) t L →
    ∀ {Z : Cell (SchFT H.A)} (e : Z ≅ inside (W.map F)) {i : ℤ}
      {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
      {m : Marking H n Z i} {d : Basis n H.A (Z.HN i)} {P : Panel p H n},
      m.DefinesPeriodFrame d P →
      -- For all inputs, (connecting output) = d(input) + ω(input)
      let read y := d.equivFun (FilteredBundleTheory.enter _ e i ((espalierMap W F i).symm y))
      ∀ x,
        let v := read (L.p.hcell W i x)
        let c h := read ((L.q h).hcell W i x)
        ∀ j, ∑ h : ι, c h j • D ℚ H.A (t h) =
          D ℚ H.A (v j) + ∑ k : n, v k • P.conn j k

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
