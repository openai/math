module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-! # Bare greenery schedule -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Emission Supply PIT

/-- Bare station seeds can resolve. -/
class EdenLaw : Prop where
  green [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons} {s d F m} :
    x.Age U p s d F m →
    ∀ c, ((x.stage U).hedge m F).grove.Green (((x.stage U).scene F m).gen c)


namespace Theme.Show

variable {I : Type} {S : Theme I} {U : UFrame I} (x : S.Show U)
  {F : Face} {m n : S.Records} {d e : Deck U}

theorem retains (a : m.decks d F) (b : n.decks e F)
    (j : d ⊆ e) (cf : ∃ t ∈ d, ∀ u ∈ e, u.tempo ≤ t.tempo)
    (k : ∀ᶠ i in U.f, Guard.Inherits (M := x.machine n)
      (R := (x.machine m).R) (x.guard n) (x.guard m) i ((x.hedge m F).deck i)) :
    (x.hedge m F).Retains (M := x.machine m) (R := (x.machine n).R)
      (x.hedge n F) where
  face := rfl
  region := .of_forall fun _ => le_rfl
  guard := k
  lane := ⟨_,a.leading_sub b j cf,a.leading.2.mono fun _ h => h.has.1⟩

end Theme.Show

namespace Emission.Years.Age

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {p : x.Buttons}
  {d : Deck U} {s : ℕ → ℕ} {F : Face} {m : T.Records}
  (a : x.Age U p s d F m)
include a

theorem hedge_basic : ((x.stage U).hedge m F).Basic :=
  ⟨a.basic.guard,a.scenery.regionSeed⟩

theorem hedge_soil : ((x.stage U).hedge m F).Soil :=
  .mk_stocked a.basic.stock a.scenery.rolesSeed.has

theorem green [EdenLaw] (c) :
    ((x.stage U).hedge m F).grove.Green (((x.stage U).scene F m).gen c) :=
  EdenLaw.green a c


theorem refuge [EdenLaw] {n e} (b : x.Age U p s e F n)
    (j : d ⊆ e) (cf : ∃ t ∈ d, ∀ u ∈ e, u.tempo ≤ t.tempo)
    (i : (x.stage U).Includes F m F n) (c) :
    ((x.stage U).hedge n F).Refuge (((x.stage U).scene F n).gen c) i.graph :=
  i.refuge ((x.stage U).retains a.decks b.decks j cf
    (.of_forall fun _ _ _ _ _ _ _ => trivial)) a.hedge_soil.role (b.green c)

end Emission.Years.Age
end OAI.NumberTheory.Langlands.LatticeModifications
