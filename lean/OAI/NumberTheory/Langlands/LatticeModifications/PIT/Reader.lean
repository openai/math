module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterOffice

/-!
# Readers

A reader of sheets assigns heart objects, and arrows to MX. Data total,
verification on the domain of live stamps.

A stamp records a high marker, and a normalizing auxiliary; placing a stamp
faster than all used tokens incorporates that marker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac Topology

variable {I D : Type}

structure Reader (M : Machine I) (D : Type) where
  heart : Heart
  obj : Sheet M.N D → heart.C
  map (p q) : MX M p.box q.box → Mor (obj p) (obj q)

/-- A stamp with normalizing auxiliary. -/
structure Stamp (M : Machine I) where
  mark : I → Marker
  aux : Battery M

/-- Range of motion tests. -/
structure Station.Open (s : Station I) (A : I → Tokens) : Prop where
  spare : RoleSpare s.U A
  regular : ∀ᶠ i in s.U.f, (A i).Regular

def Station.Before (s : Station I) (A B : I → Tokens) :=
  ∀ᶠ i in s.U.f, (s.K i).Before (A i) (B i)

variable {M : Machine I}

namespace Stamp
variable (b : Stamp M)

def text := fun i => (b.mark i).word

@[instance_reducible]
def batch : Batch M.N :=
  .word b.text b.aux

structure Normal (s : Station I) : Prop where
  allowed : Allowed s.U s.K s.F b.text
  mark : ∀ᶠ i in s.U.f, (b.mark i).For s.F ∧ s.Gate (b.mark i)
  spare : RoleSpare s.U b.text
  factor : Filter.Tendsto (fun i => s.unit b.mark i * (M.bench i).rank (b.aux i)) s.U.f (𝓝 1)

def Final (s : Station I) :=
  b.Normal s ∧
  ∀ A, Allowed s.U s.K s.F A → Spare s.U A → s.Before A b.text

@[instance_reducible]
def sheet (D : Type) [AddCommGroup D] : Sheet M.N D :=
  ⟨b.batch, 0⟩

end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
