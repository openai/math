module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Hiring
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Land

/-!
# Bare policy usage

At a pin with placements, a license gives a test.
Thus if the switch law holds, one may upgrade bounty to full lasts by
`Bonanza`. Conversely, lasts always gives bounty (with Age).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Emission Tide

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} {m : T.Records} {F H : Face}
variable {p : x.Buttons} {s : ℕ → ℕ}

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {r : Recipe U (x.lamp m) Z} {wide : Qty → Prop}

namespace BarePlan

lemma Lasts.bounty (h : Lasts m H wide r F) (a : Primed U p s F m) (sub : F ⊆ H) :
    Bounty m H wide r F :=
  Recipe.Lasts.bountiful h a.age.choose_spec ⟨rfl,rfl,sub⟩

lemma Bounty.bids (h : Bounty m H wide r F) (a : Primed U p s H m) (sub : F ⊆ H)
    (white : ∀ {u}, wide u → H.White u) :
    Bids m H wide r F := by
  obtain ⟨_,age⟩ := a.age
  have final := age.scenery.final age.decks
  intro u b pitch q many A sp
  obtain ⟨n,φ,g,f,-,l⟩ := h u b pitch q many A sp
  refine ⟨_,_,g,f,(x.scenery.stamp m H).mark,?_⟩
  intro y b pose c pos
  obtain ⟨_,pl⟩ := placed_final (s := m.station U H) age.decks.wellStocked (g.1.enlarge ⟨rfl,rfl,sub⟩)
    final (white pose.1) pos.le
  exact ⟨_,pl,l _ _ _ pose _ _ pl⟩

end BarePlan
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
