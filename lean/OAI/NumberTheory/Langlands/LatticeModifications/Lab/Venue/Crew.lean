module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Take
import OAI.NumberTheory.Langlands.BookUtil

/-!
# Venues in uniform families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open CategoryTheory Filter
open Catalog (family)

variable {I ι : Type} {L : Lab ι} (U : UFrame I) (V : I → Venue L)

/-- A uniformly staffed family. -/
structure Crew : Prop where
  ci : U.CI
  finite : Finite ι
  bound : ∃ d, ∀ᶠ i in U.f, (V i).P.Bench d

abbrev mix := (family U V).book

abbrev pool (y : ∀ i, (V i).C.Obj → ℂ) : (mix U V).C.Obj → ℂ :=
  (family U V).bup.take y

variable {U V}

namespace Crew

variable (v : Crew U V)

def degree : ℕ := v.bound.choose

theorem bench : ∀ᶠ i in U.f, (V i).P.Bench v.degree := v.bound.choose_spec

include v

theorem staffed : ∀ᶠ i in U.f, (V i).Staffed :=
  v.bench.mono fun _ h => ⟨v.finite, _, h⟩

theorem stock : (family U V).Stock v.degree :=
  have := v.finite
  have := v.ci
  Catalog.family_stock v.bench

variable [BookLaw]

theorem mix : (Venue.mix U V).Staffed :=
  ⟨v.finite, _, v.stock.inPrint.bench⟩

end Crew

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
