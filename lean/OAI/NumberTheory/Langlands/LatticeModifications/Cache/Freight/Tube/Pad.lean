module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.TubeOps

/-! Tube-specific surface calculus for payloads -/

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

abbrev surface (p : Batch M.N) (v : Grain M.N) : T → Batch M.N :=
  fun t => joint d p (a.fare v t)

abbrev pool (p : Batch M.N) (v : Grain M.N) := a.obj (a.surface d p v)

variable {p q : Batch M.N} {v w : Grain M.N}

def across (f : Tape M p q) (v) : a.pool d p v ⟶ a.pool d q v :=
  a.send fun t => static d f (a.fare v t)

def along (p) (g : Shoot M v w) : a.pool d p v ⟶ a.pool d p w :=
  a.send fun t => dyn d p (a.tap g t)

def feed (p v) : a.rate (load p v) ⟶ a.pool d p v :=
  a.send fun t => cube d p a.stamp v (a.tick t)

structure Pad (p : Batch M.N) (v : Grain M.N) : Prop where
  fare : a.Ok (a.fare (load p v))
  surface : a.Ok (a.surface d p v)
  feed : IsIso (a.feed d p v)

variable {a d}

/-- Feed lock. -/
def Pad.iso (h : a.Pad d p v) : a.rate (load p v) ≅ a.pool d p v :=
  have := h.feed
  asIso (a.feed d p v)

