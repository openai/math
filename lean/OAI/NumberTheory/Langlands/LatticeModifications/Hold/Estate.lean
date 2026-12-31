module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Graft.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-!
# Aged years around two faces
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Emission Supply PIT Cuisine
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable (x : Years K S) (U : UFrame I) (m : S.Records) (Y : Face)

def Staffed :=
  ∃ p s d, x.Age U p s d Y m

abbrev yard : Hedge (x.machine m) :=
  ⟨m.station U Y, x.scenery.rolesSeed, x.scenery.regionSeed, .any _⟩

structure Estate (X Y Z : Face) : Prop where
  left : Staffed x U m X
  right : Staffed x U m Y
  total : Staffed x U m Z
  graft : X.Graft Y Z
  solo : (x.machine m).SoloSlot U

/-- Canonical-marker swell. -/
abbrev Wave (a : Batch (x.machine m).N) (w : Qty) (y : I → Qty) (b : ℝ) :=
  Swell (x.machine m) (m.station U Y) w a y (m.mark Y) b

structure Mast (t : Stamp (x.machine m)) : Prop where
  mark : t.mark = m.mark Y
  normal : t.Normal (m.station U Y)

abbrev ParcelTest {D : Type} (q : Sheet (x.machine m).N D) :=
  Parcel (x.machine m) (m.station U Y) x.scenery.rolesTest q

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
