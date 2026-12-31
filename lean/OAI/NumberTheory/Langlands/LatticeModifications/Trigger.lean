module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail

/-!
# Reporter triggers

Site commands, also called triggers. They address an ordinary worker
row or a heater row. Commands are shared between missions for a palette.
Mission-specific geometry is the choice of a center. A command uses
any offset; readiness is tested on the resulting trajectory (thus a
large offset can issue a command which simply has no efficacy on that
mission).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}


namespace Terrain

/-- The base point for listening. -/
abbrev Center (t : Terrain l y) (f : Face) :=
  ∀ s : f.slots, (t.venue.quake s.val).Pair

namespace Center
variable {t : Terrain l y} {f g : Face} (c : t.Center f)

def pose (o : Badge → Offset S.n F) : t.venue.Pose f.slots :=
  ⟨c, o⟩

def Tier (n : ℕ) : Prop := ∀ s, (c s).Tier n

theorem pose_tier (o) (n : ℕ) : (c.pose o).Tier n ↔ c.Tier n := Iff.rfl

def restrict (h : g ⊆ f) : t.Center g :=
  fun s => c ⟨_, Finset.image_subset_image h s.prop⟩

end Center

end Terrain


structure Trigger (S : FieldSetup F) (f : Face) where
  col : f
  variant : S.clock.Variant
  offset : Offset S.n F
  shift : ℝ


namespace Trigger

variable {f g : Face} {t : Terrain l y} (d : Trigger S f) (c : t.Center f)

def slot : f.slots :=
  ⟨d.col.val.1, Finset.mem_image_of_mem Prod.fst d.col.prop⟩

abbrev dial (t : Terrain l y) := S.dial (t.colors d.col) d.variant
abbrev side (t : Terrain l y) := t.side d.col
def site : (t.venue.quake d.slot.val).Site (d.side t) :=
  ((c d.slot).site (d.side t)).offset d.offset

abbrev path (b : S.clock.Summand) : Traj p (S.chassis.Ax b) :=
  ((d.site c).traj (d.dial t) b).shift d.shift

def grow (h : f ⊆ g) : Trigger S g :=
  ⟨⟨d.col, h d.col.prop⟩, d.variant, d.offset, d.shift⟩

lemma path_grow (h : f ⊆ g) (c : t.Center g) (b) :
    (d.grow h).path c b = d.path (c.restrict h) b :=
  rfl

variable (o : Badge → Offset S.n F)
variable (b : Badge) (hb : b.col ∈ f) (m : Micro) (j : m.Leaf) (r : S.chassis.Row m j)

def row (b : Badge) (hb : b.col ∈ f) (m : Micro) (j : m.Leaf)
    (r : S.chassis.Row m j) : Trigger S f :=
  ⟨⟨b.col,hb⟩, S.chassis.variant m j r, o b, S.chassis.shift m j r⟩


lemma path_row :
    (row o b hb m j r).path c (S.chassis.summand m j r) =
    (c.pose o).songs t.sched b (Finset.mem_image_of_mem Prod.fst hb) m j r :=
  rfl

end Trigger


/-- A trajectory is ready for a given ripeness parameter. -/
def Traj.Hot {ι : Type} [Fintype ι] [DecidableEq ι] (t : Traj p ι) (k : ℝ) : Prop :=
  t.Sane ∧ t.Bounded k

end OAI.NumberTheory.Langlands.LatticeModifications
