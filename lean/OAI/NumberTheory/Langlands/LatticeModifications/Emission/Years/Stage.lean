module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-!
# Stage of bare venues
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open Supply PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable (x : Years K T) (U : UFrame I)

/-- The canonical bare show. Any frame, no validity or choices of
decks, geometry, or scales. -/
@[instance_reducible]
def stage : T.Show U where
  scenery := x.scenery
  guard _ := .any _
  orders m F := (x.edict m U F).toOrders
  reader m _ := (x.viewer m).reader U

lemma stage_edict (m : T.Records) (F) : (x.stage U).edict m F = x.edict m U F := rfl

abbrev scene := (x.stage U).scene

abbrev venue := (x.stage U).venue

abbrev «next» := (x.stage U).next

abbrev tram := (x.stage U).tram

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
