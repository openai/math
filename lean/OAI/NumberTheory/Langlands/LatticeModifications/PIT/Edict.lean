module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Heading

/-!
# Edict—the tester recipe

The common programs all take this form:

* Any yaw, any regular parcel. Privileged tester roles and region.
* Loom motions/convoys.
* Special relief maps—unchanged raw state, relaxing the yaw. Can declare a cube
  of it to be acyclic (`apart`).
* Additional shots: arrow from the unit packet. Declared shots of type
  `true` not only invite but also equate to zero.
* As always invitations require support and guard to activate.

All else is via the program's rules (`Go`, `Tile`); in particular they
generate the same prescriptions at arbitrary packets and translations in yaw.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube Supply

variable {I D ι : Type}

/-- Dockage for a tester. Roles and region. -/
structure Wharf (M : Machine I) where
  st : Station I
  roles : Roles I
  region : Region M
  guard : Guard M := Guard.any M

abbrev Shot (M : Machine I) (p : Batch M.N) := MX M (Batch.unit M.N) p

/-- Raw authorization fields (invitations require support and guard). -/
structure Orders (M : Machine I) (D : Type) where
  motion : {n : ℕ} → Entry I D → Motion M n → Prop
  fired : Bool → (p : Sheet M.N D) → Shot M p.box → Prop
  apart : {n : ℕ} → (Fin n → D) → Prop := fun _ => False

/-- Recipe for an edict tester. -/
structure Edict (M : Machine I) (D ι : Type) extends Wharf M, Orders M D where
  head : Heading D ι

variable [AddCommGroup D]

variable {n : ℕ}

/-- Vertex yaws in a cube of reliefs. -/
def wane (d : Fin n → D) (s : Vtx n) : D :=
  - ∑ j, if s j then d j else 0

@[instance_reducible]
def base (M : Machine I) (d : D) : Sheet M.N D :=
  ⟨.unit M.N, .pure d⟩

@[instance_reducible]
def reliefBoard (M : Machine I) (d : Fin n → D) : Board M D n where
  obj s := base M (wane d s)
  map _ := MX.id _ _

namespace Edict
variable {M : Machine I} (e : Edict M D ι)

inductive Extra : Bool → (p q : Sheet M.N D) → MX M p.box q.box → Prop
| shot {b p f} : e.fired b p f → Extra b 1 p f
| relief {d} : e.head.eff d → Extra false 1 (base M (-d)) (MX.id _ _)

/-- The loom prescription. -/
@[instance_reducible]
def loom : Loom M D ι where
  st := e.st
  roles := e.roles
  region := e.region
  guard := e.guard
  ticket := e.head.ticket I
  motion := e.motion
  extra := e.Extra
  extraCube X := ∃ d, e.apart d ∧ X = reliefBoard M d

abbrev program := e.loom.program

abbrev Packet := e.program.Packet

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
