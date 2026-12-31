module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Slide

/-! Overriding the dynamic stamp -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable (a : Tube l H M) (d : Bool)

abbrev dial (s : Batch M.N) : Tube l H M := { a with stamp := s }

abbrev flick (v : Grain M.N) : Transport T M (Tape M) where
  obj s := (a.dial s).fare v
  edge f t := (f.wr v.box).wr (a.tick t)

abbrev flickJoint (p : Batch M.N) (v : Grain M.N) : Transport T M (Tape M) where
  obj s := (a.dial s).surface d p v
  edge f t := dyn d p ((a.flick v).edge f t)

variable {s r : Batch M.N}

structure Plug (k : Road s r) (v : Grain M.N) : Prop where
  ok : k.Nodes fun s => a.Ok ((a.dial s).fare v)
  valid : k.Valid (a.trip (a.flick v))

variable {a}

/-- Joint plug. -/
structure Bolt (m : a.Manifest) (k : Road s r) (p : Batch M.N) (v : Grain M.N) : Prop where
  pad : k.Nodes fun s => (a.dial s).Pad d p v
  allows : m.Covers k (a.flickJoint d p v)

variable {d} {k : Road s r} {v : Grain M.N}

def Plug.iso (h : a.Plug k v) : (a.dial s).rate v ≅ (a.dial r).rate v :=
  k.eval _ h.valid

namespace Bolt
variable {m : a.Manifest} {p : Batch M.N} (h : a.Bolt d m k p v)
include h

theorem valid : k.Valid (a.trip (a.flickJoint d p v)) :=
  m.valid k _ h.allows

def deck : (a.dial s).pool d p v ≅ (a.dial r).pool d p v :=
  k.eval _ h.valid

theorem path : m.Path h.deck := m.path k _ h.allows

