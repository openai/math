module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore

/-!
# Scenery underlying a system of stations

This API unifies bare station constructions for papers 4/5. A
scenery only fixes coefficient data and gear, not guards or lighthouse.
The distinction permits several performances and decorated displays
over one system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter
open scoped Topology

/-- Background for staging one year of station arithmetic. -/
structure Script.Scenery (S : Script) where
  bench : Bench
  gear : S.Record → Graded bench.N Grade
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  regionSeed : bench.S.Region
  regionTest : bench.S.Region
  stampAux : ℚ → bench.N

namespace Theme

variable {I J : Type} {U : UFrame I} {S : Theme I}

abbrev Scenery (S : Theme I) := ∀ i, (S i).Scenery

namespace Records

abbrev roster (x : S.Records) : Roster I := x.tray

abbrev kit (x : S.Records) := x.roster.kit

abbrev mark (x : S.Records) := x.roster.mark

abbrev decks (x : S.Records) := x.roster.Decks (U := U)

/-- Station specified by records, not reference to deck. -/
@[instance_reducible]
def station (x : S.Records) (U : UFrame I) (F : Face) : Station I where
  U := U
  K := x.kit
  s := x.scale
  F := F
  batch := 5
  starts i := (x.kit i).Struck F 3
  trim := RoleSpare U

end Records

theorem Patch.OK.decks {A : S.Patch} {d : Deck U} {F : Face} {x : S.Records}
    (p : A.OK d x) (hl : (A.plot U F).Layout d) :
    x.decks d F :=
  ⟨hl.valid,hl.nonempty,fun _ h => (hl.shape _ h).symm.subset,p.tray⟩

namespace Scenery
variable (s : S.Scenery)

abbrev pull (f : J → I) : (S.pull f).Scenery := fun j => s (f j)
abbrev bench (i : I) := (s i).bench
abbrev rolesSeed : Roles I := fun i => (s i).rolesSeed
abbrev rolesTest : Roles I := fun i => (s i).rolesTest
abbrev regionSeed (i : I) := (s i).regionSeed
abbrev regionTest (i : I) := (s i).regionTest

@[instance_reducible]
def machine (x : S.Records) : Machine I where
  bench := s.bench
  R i := (s i).gear (x i)

def payment (x : S.Records) (F : Face) (i : I) : (s.bench i).N :=
  (s i).stampAux ((x.scale i).payment (x.mark F i))

/-- Roles and regions ready to stock supply. -/
structure Valid (U : UFrame I) : Prop where
  rolesSeed : ManyRoles U s.rolesSeed
  rolesTest : ManyRoles U s.rolesTest
  roles_disjoint : ∀ᶠ i in U.f, Disjoint (s.rolesSeed i) (s.rolesTest i)
  regionSeed : ∀ᶠ i in U.f, (s.bench i).S.Bank (s.regionSeed i)
  regionTest : ∀ᶠ i in U.f, (s.bench i).S.Bank (s.regionTest i)
  region_disjoint : ∀ᶠ i in U.f, Disjoint (s.regionSeed i) (s.regionTest i)
  aux : ∀ᶠ i in U.f, ∀ q : ℚ, 0 < q → (s.bench i).rank ((s i).stampAux q) = q

/-- Leave a third region free. -/
structure Roomy (U : UFrame I) : Prop where
  roles : ManyRoles U (fun i => (s.rolesSeed i ∪ s.rolesTest i)ᶜ)
  region : ∀ᶠ i in U.f, (s.bench i).S.Bank ((s.regionSeed i ⊔ s.regionTest i)ᶜ)

theorem Valid.payment {s : S.Scenery} (h : s.Valid U)
    {x : S.Records} {F : Face} {d : Deck U} (dx : x.decks d F) :
    Tendsto (fun i => (s.bench i).rank (s.payment x F i) *
      (x.scale i).unit (x.mark F i)) U.f (𝓝 1) := by
  refine (dx.unit_normal x.scale).congr' ?_
  filter_upwards [h.aux] with i e
  exact congrArg (· * _) (e _ ((x.scale i).payment_pos _)).symm

end Scenery
end Theme
end OAI.NumberTheory.Langlands.LatticeModifications
