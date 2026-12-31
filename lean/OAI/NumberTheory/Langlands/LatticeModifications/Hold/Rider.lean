module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Suns
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShootTape

/-!
# Corner: one-grain tester
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}

structure Rider (x : Years K S) (U : UFrame I) (m : S.Records) (Y : Face) where
  t : Stamp (x.machine m)
  y : Grain (x.machine m).N

def Ranks {M : Machine I} (U : UFrame I) (v : Grain M.N) (b : ℝ) :=
  Tendsto (fun i => (M.bench i).rank (v.aux i)) U.f (𝓝 b)

namespace Rider
variable (c : Rider x U m Y)

abbrev M (_ : Rider x U m Y) := x.machine m
abbrev V := Grain c.M.N
abbrev st (_ : Rider x U m Y) := m.station U Y
abbrev hedge : Hedge c.M :=
  ⟨c.st, x.scenery.rolesSeed, x.scenery.regionSeed, .any _⟩

abbrev Pack (q : Sheet c.M.N Unit) := Parcel c.M c.st x.scenery.rolesTest q

structure Ready : Prop where
  age : Staffed x U m Y
  mast : Mast x U m Y c.t
  tester : c.Pack (c.y.sheet ())
  rank : Ranks U c.y 1

abbrev stack (v : c.V) (q) := (c.t.batch.mul v.box).mul q
abbrev step {v w : c.V} (f : Shoot c.M v w) (q) :
    Tape c.M (c.stack v q) (c.stack w q) := (f.tape.wl c.t.batch).wr q

abbrev base (v : c.V) := c.stack v c.y.box
abbrev width (v : c.V) := v.width + c.y.width

def Here (v : c.V) : Prop :=
  c.hedge.Grown v ∧ Sunny Y (c.width v)

variable [Serre.Available.{0}]

abbrev p (_ : Rider x U m Y) := x.lamp m
abbrev G := (bowl U c.p).C

abbrev val (v : c.V) : c.G := meal U c.p (c.base v)
abbrev map {v w : c.V} (f : Shoot c.M v w) : Mor (c.val v) (c.val w) :=
  mealMap U c.p (c.step f c.y.box)

/-- Recognition premise on horizontal arrows. -/
structure Vacuum {v w : c.V} (f : Shoot c.M v w) : Prop where
  width : v.width = w.width
  rank : ∃ b, Ranks U v b ∧ Ranks U w b
  tests {q} : c.Pack q → Y.White (v.width + q.tag.width) →
    (mealMap U c.p (c.step f q.box)).IsIso

end Rider

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
