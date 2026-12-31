module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Net

/-!
# Nets for record-chart presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

open Record.Chart

theorem HasNet.chart {κ : Cardinal.{0}} (A : Record.Chart κ (Aff k)) :
    HasNet A.model := by
  refine .mk (C := A.universal) toChart (fun m => ⟨_, 𝟙 _, A.step m⟩) ?_
  intro L h X Y f
  suffices ∀ {a b : X ⟶ A.universal}, LiftRel a b → L.R a b from
    this (toChart_rel f)
  intro a b e
  induction e with
  | rel a b e =>
    obtain ⟨m, rfl⟩ := e
    have edge : L.R (𝟙 _) (A.step m) := h m
    simpa using L.res a edge
  | refl => exact L.refl _
  | symm _ _ _ ih => exact L.symm ih
  | trans _ _ _ _ _ ih ij => exact L.trans ih ij

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
