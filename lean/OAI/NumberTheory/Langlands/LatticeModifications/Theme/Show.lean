module

public import OAI.NumberTheory.Langlands.LatticeModifications.PlainDeck
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-!
# Plain (no-yaw) show fields at stations on one frame

Allows alternatives to bare ordersRead (D).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Filter

namespace Theme

variable {I : Type} {U : UFrame I} {S : Theme I}

/-- Show environment at one frame, for plain (no-yaw) venues at records. -/
structure Show (S : Theme I) (U : UFrame I) where
  scenery : S.Scenery
  guard (x : S.Records) : Guard (scenery.machine x)
  orders (x : S.Records) (F : Face) : Orders (scenery.machine x) Idle
  reader (x : S.Records) (F : Face) : Reader (scenery.machine x) Idle

namespace Show

variable (a : S.Show U) (x : S.Records) (F : Face)

abbrev machine := a.scenery.machine

@[instance_reducible]
def hedge : Hedge (a.machine x) where
  st := x.station U F
  roles := a.scenery.rolesSeed
  region := a.scenery.regionSeed
  guard := a.guard x

@[instance_reducible]
def edict : Edict (a.machine x) Idle F :=
  a.scenery.decree x U F (a.guard x) (a.orders x F)

end Show

end Theme

end OAI.NumberTheory.Langlands.LatticeModifications
