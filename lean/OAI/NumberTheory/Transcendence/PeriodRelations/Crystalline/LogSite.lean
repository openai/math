module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.ProperComparison

/-!
# Lifting charts

Local existence on clear schemes. Requested input for
our site comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogSite

open CategoryTheory Function
open AlgebraicGeometry Topology Filter

variable {R k : Type} [CommRing R] [CommRing k]

/-- Zariski locally we have lifting coordinates.
All coordinates arranged logarithmic for convenience. -/
structure Charted (X : Fam R) : Prop where
  hc : X.π.HasCoord
  coord (x : X.X) :
    ∃ (ι : Type) (_ : Finite ι) (z : ι → X.log.Raw),
      (∀ i, X.log.RegAt x (z i)) ∧
      ∀ᶠ y in 𝓝 x, PLRing.Hom.IsCoord.{0} ((baseChart X).stalk y) (fun i => .inr (z i y))

/-- Existence of charts, also over a p-nilpotent thickening. -/
class Charts : Prop where
  charted {R : Type} [CommRing R] (X : Fam R) : Clear X → Charted X
  lifts {R k : Type} [CommRing R] [CommRing k] {p : ℕ} [Fact p.Prime]
    (_ : IsNilpotent (p : R)) (a : Base p R k) (_ : a.ModP)
    (X : Fam k) (_ : Clear X) (x : X.X) (U : Set X.X) (_ : U ∈ 𝓝 x) :
    ∃ (X' : Fam k) (i : X' ⟶ X), i.hom.IsStrict ∧ IsOpenImmersion i.hom.hom ∧
      Set.range i.hom.hom ⊆ U ∧ x ∈ Set.range i.hom.hom ∧
      ∃ (Y : Fam R) (d : Across a.red X' Y), Charted Y ∧ d.IsBC

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogSite
