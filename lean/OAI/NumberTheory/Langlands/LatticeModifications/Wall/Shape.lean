module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
public import Mathlib.Data.Fintype.Sigma

/-!
# Shape of an unmarked wall

A shape gives the list of steps and auxiliary panels in each slot.
We separate stable data `Roster` shared across changes of profile.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

structure Roster extends Ground where
  I : Type
  [slots : Fintype I]
  [decSlots : DecidableEq I]

attribute [instance] Roster.slots Roster.decSlots

@[ext]
structure Shape (R : Roster) where
  profile : R.I → Profile R.n R.E
  neutral (i) : Neutral R.σ (profile i).word

namespace Shape

variable {R : Roster} (S : Shape R)

abbrev Panel := (i : R.I) × (S.profile i).Panel
abbrev Leg := (i : R.I) × (S.profile i).Leg
abbrev Vertex := (i : R.I) × (S.profile i).Vertex
abbrev Aux := (i : R.I) × (S.profile i).Aux

/-- Effective dimension. -/
def dim : ℕ := ∑ i, (S.profile i).totalDim

/-- Elementary shape. -/
def RankOne : Prop := ∀ i, ∀ s ∈ (S.profile i).word, s.rank = 1


end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
