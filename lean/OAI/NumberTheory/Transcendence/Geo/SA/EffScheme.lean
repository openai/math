module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Defs

/-! # Semialgebraic descriptions over scheme frames

This file defines what it means to have a semialgebraic description (`esa`)
for maps in or out of complex point spaces.

The convention is that one can know any input-output map on **names**.
Names include coordinates in some sense (and we can work over a varying
base point). They're not necessarily unique.

Formally we give the complex point space a final structure via the map
from names to points. That is, we take all real-valued querying functions
that can be described using names: given a graph formula in terms of names,
we can query that function. This also allows for use (by restriction) on
each fiber, i.e. on each relative analytification.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective

namespace SACode

variable {X Y : Type}

/-- Initial structure induced by a map to an `SACode` space. -/
@[implicit_reducible]
def pull [SACode Y] (f : X → Y) : SACode X where
  vars := vars Y
  rep := inferInstance
  eval x := eval (f x)

structure PushVar [SACode X] (p : X → Y) where
  f : Y → ℝ

variable [SACode X]

instance (p : X → Y) : ERep (PushVar p) :=
  ⟨fun q => esa (fun x => q.f (p x))⟩

/-- Final structure induced by a (typically surjective) map. -/
@[implicit_reducible]
def push (p : X → Y) : SACode Y where
  vars := PushVar p
  rep := inferInstance
  eval y q := q.f y

end SACode

namespace AGFrame

variable {R : Type} [CommRing R]

/-- Point with coherent frame-name. -/
structure CName (X : SchFT R) [AGFrame X] where
  pt : X.X.pt ℂ
  name : Vars X → ℂ
  names : AGFrame.names name pt

variable {X : SchFT R} [AGFrame X]

def CName.base (u : CName X) : R →+* ℂ :=
  (X.π.pt u.pt).toRingHom

variable [ERep R]

instance : SACode (CName X) :=
  .pull fun u => ((u.base : R → ℂ),u.name)

/-- Queries on complex point space via frames. For inference of this
instance use the syntactic form `X.X.pt ℂ` for `X : SchFT R`.
(As in EffAG, beware situations with definitionally equal underlying
schemes; one can always specify the instance explicitly.)

For the base point itself, prefer using the function `R → ℂ` (whether
fixed or varying). -/
instance ptCode (X : SchFT R) [AGFrame X] : SACode ((no_index X.X).pt ℂ) :=
  .push (CName.pt (X := X))

end AGFrame

end OAI.NumberTheory.Transcendence.Effective
