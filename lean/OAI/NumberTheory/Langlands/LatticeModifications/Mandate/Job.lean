module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

/-!
# Roles for the appointment

Wharf role and region, supplied separately for each slot and for the
pair. The underlying stations are fixed separately. The guard is always
`.any`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate
open PIT Supply Emission

variable {I : Type}

structure Job (M : Machine I) where
  roles : Roles I
  region : Region M

@[instance_reducible]
def Job.wharf {M : Machine I} (j : Job M) (s : PIT.Station I) :
    Wharf M where
  st := s
  roles := j.roles
  region := j.region

variable {C : Ac.{0}} [Tensor C] {T : Theme I}

/-- Default job from years, giving the usual years wharf. -/
def Job.year (x : Years C T) (m : T.Records) :
    Job (x.machine m) where
  roles := x.scenery.rolesTest
  region := x.scenery.regionTest


variable {M : Machine I}

structure Job.Valid (j : Job M) (U : UFrame I) : Prop where
  bank : BankZone U j.region
  roles : ManyRoles U j.roles
  exterior_bank : BankZone U (fun i => (j.region i)ᶜ)
  exterior_roles : ManyRoles U (fun i => (j.roles i)ᶜ)

structure Job.Inside (j : Job M) (U : UFrame I) (k : Job M) : Prop where
  roles : ∀ᶠ i in U.f, j.roles i ⊆ k.roles i
  region : ∀ᶠ i in U.f, j.region i ≤ k.region i

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
