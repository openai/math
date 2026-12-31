module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub

/-!
# Patched stubs

A farm hypothesis. Winding will furnish this for each *fixed* timestamp;
we need a piecewise choice on each box to approximate timestamps there.
Only the pivot on its own pair is needed; transport along ports is free.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station
variable (e : Station P)

abbrev head := e.hidden.prod e.wire

/-- Possibly turn off the active row (`k=false`), possibly retimestamp. -/
def scriptRow (b : Ori) (k : Bool) (t : e.g.Addr → ℝ) (a : e.g.Addr) :=
  if k then P.raw e.m b (t a) (e.code a) else 0

def script (b : Ori) (k : Bool) (t : e.g.Addr → ℝ) (a : e.g.Addr) :
    e.g.S.Flag e.head :=
  pivot e.c (.refl e.hidden) b (e.scriptRow b k t a)

def Heated (b : Ori) (k : Bool) (x err δ C : ℝ) : Prop :=
  ∀ B : Box, e.Mid B → ∃ t : e.g.Addr → ℝ,
    (∀ a, |t a - e.stamp a| ≤ δ) ∧
    e.g.Stub B (((e.g.scene (e.g.box .low B)).draw (e.script b k t)).ge x) err C

end Station

/-- Uniform prices for mild patches on medium geometry. -/
def Farm.Heated (f : Farm P U) : Prop :=
  ∀ (b : Ori) (k : Bool) (x : ℝ), ∀ err > 0, ∀ δ > 0, ∃ C > 0,
    ∀ᶠ i in U.f, (f i).Heated b k x err δ C

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
