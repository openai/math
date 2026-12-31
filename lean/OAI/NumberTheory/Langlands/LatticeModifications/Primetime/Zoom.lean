module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Recipe.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad

/-!
# Stationary Zoom probes

Geometry parameters that enter the activation (only). Authority programs
over them share the same lease, crossing tests and price functions.
For movements we choose the unary driver station with separate start.
Coordinates in any room literal. Face-change on the station preserves the
kit/batch parameters (no pad/trim change).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
open Tide

def subface (t : Stereo.Twin) : Bool → Face
  | false => t.fx
  | true => t.fy

def bay {t : Stereo.Twin} (σ : Strait t) : (a : Bool) → Bay (subface t a)
  | false => σ.left
  | true => σ.right

/-- The clearance cone, agenda dimensions and price targets.
Use the two bays in a single strait. -/
structure Zoom (t : Stereo.Twin) (Z : Type) where
  σ : Strait t
  aperture : Bool → ℚ
  d : Bool → ℕ
  xi : Bool → Qty → ℚ → Z → ℝ
  cross : Bool → Qty → ℚ → ℚ → Z → Prop
  allow : Bool → Qty → ℚ → ℚ → Z → ℝ → Prop

variable {t : Stereo.Twin} {Z : Type}

/-- Both unilateral XP plates, together. -/
abbrev Booth (v : Viewer M) := Bool → ℚ → Bool → Plate v.lamp

/-- Native station on this face for unary offers, with fixed "Struck"
start predicate, requiring marker at batch three. -/
abbrev native (s : Station I) (G : Face) : Station I :=
  { s with F := G, starts := fun i => (s.K i).Struck G 3 }

abbrev axis (t : Stereo.Twin) (s : Station I) (a : Bool) : Station I :=
  native s (subface t a)

namespace Zoom
variable (z : Zoom t Z)

abbrev lane (a : Bool) := Cuisine.lane (bay z.σ a)

abbrev lease (a : Bool) : Qty → ℚ → Prop :=
  Aim z.σ.Wide (bay z.σ a) (z.aperture a)

def promoter (s : Station I) (k : Booth v) (a : Bool) : Promoter v where
  s := axis t s a
  turn := XP.Live (subface t a) (z.aperture a)
  d := z.d a
  aperture := z.aperture a
  torches := k a

variable [Serre.Available.{0}]

def epic (s : Station I) (k : Booth v) (a : Bool) : Credit s.U v.lamp :=
  fun x u => ((k a u false).salad s.U).peel (z.lane a) x

def plan (s : Station I) (k : Booth v) (r : ℕ → Recipe s.U v.lamp Z) :
    Sleeve.Plan s v Z where
  side := z.promoter s k
  lease := z.lease
  cross := z.cross
  allow := z.allow
  xi := z.xi
  recipe := r
  epic := z.epic s k

def program (s : Station I) (k : Booth v) (r : Recipe s.U v.lamp Z) :
    Program s v Z where
  side := z.promoter s k
  lease := z.lease
  cross := z.cross
  allow := z.allow
  xi := z.xi
  recipe := r
  epic := z.epic s k

theorem wage_bonus (s : Station I) (k : Booth v) (r : Recipe s.U v.lamp Z) (a) :
    (z.program s k r).wage a =
      r.bonus z.σ.Wide (bay z.σ a) (z.aperture a) (fun u => (k a u false).salad s.U) :=
  rfl

end Zoom

theorem bay_avenue {σ : Strait t} (sound : σ.Sound) (a : Bool) :
    Avenue t.face σ.Wide (bay σ a) (bay σ (!a)) := by
  cases a
  · exact strait_avenue sound
  · exact (strait_avenue sound).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
