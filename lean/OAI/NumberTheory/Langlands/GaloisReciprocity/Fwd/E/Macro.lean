module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Theater
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cast

/-!
# Macro audience

A cast uses a fixed number n of auxiliary wires (plus a spare n).
The grading is done just once, in this bigger macro room with M wires
plus M spare, allowing us to map in endpoints from any cast.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station

variable (e : Station P)

abbrev extra (n : ℕ) := Aux e.W (Fin n)

abbrev hall := e.extra e.m

namespace State

variable {e} (y : e.State)

abbrev room := y.A.prod e.hall

abbrev water (n) := y.kit.water (wireLevel n)

def bath : e.g.S.Flag e.hall := y.water e.m 1

def enlarge {n} (h : n ≤ e.m) : Port (y.kit.Lab (Fin n)) y.room :=
  plug y.A (auxSelect e.W (Fin.castLEEmb h))

/-- Extend a flag to the macro room. -/
def printBig {n} (X : Screen e.g.S) (d : X.Flag (y.kit.Lab (Fin n))) : X.Flag y.room :=
  if h : n ≤ e.m then X.run (y.enlarge h) d else 0

end State
end Station

variable {f : Farm P U} {y : f.State} {n : ℕ}

namespace Visit

variable (v : Visit y)

abbrev Air (i : I) := (v.stage i).Cut (y i).room

abbrev Movie := Film v.Air

abbrev Micro (n) := v.cal.Film (Fin n)

/-- Macro nominal anchor at the macro bath. -/
def anchor : v.Movie := fun i => (v.stage i).base (y i).bath

def copy (d : v.Micro n) : v.Movie := fun i => (y i).printBig (v.stage i).toScreen (d i)

/-- Macro reading told by a micro endpoint representative. -/
def Tells (D : v.Movie) (ξ : Tits (v.cal.Space (wireLevel n))) :=
  Star U D ∧ ∃ d, v.cal.Rep d ξ ∧ ∀ᶠ i in U.f, D i = v.copy d i

end Visit

namespace Cast

variable {v : Visit y} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable (c : Cast v n M)

/-- Specialize reading to this cast. -/
abbrev tell : v.Movie → Tits c.engine.X → Prop :=
  v.Tells

abbrev Wins (Y : v.Movie) :=
  c.engine.Wins U Y c.tell

end Cast

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
