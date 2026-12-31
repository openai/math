module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control

/-!
# Casting a trial

A `TestCase` has a stamp and source term (prefix payload). This gives a
context, and a simpler term (caster) by foregoing the stamp's normalization
auxiliary. Intended for using clearance preview trials and testing fees.

A `Stair` lets us move through a sequence of nominal widths (annual prices)
while keeping the same stamp. Thus we can also arrange admissible
displacements shrinking to the desired one by diagonal choice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I}

/-- Simple trial case: stamp and term. -/
structure TestCase (M : Machine I) (D : Type) where
  stamp : Stamp M
  pre : Term I D

namespace TestCase

variable (t : TestCase M D)

/-- Stamped context. -/
@[instance_reducible]
def ctx : Context M D := ⟨t.stamp, t.pre.sheet M⟩

/-- The term when the stamp's normalization is removed. -/
@[instance_reducible]
def caster : Term I D := ⟨together t.stamp.text t.pre.text, t.pre.tag⟩

structure Ready (s : Station I) (r : Roles I) : Prop where
  stamp : t.stamp.Normal s
  usage : Usage s.U s.K s.F r t.stamp.text
  pre : t.pre.OK s r
  before : s.Before t.pre.text t.stamp.text

variable [AddCommGroup D]

/-- Visits a sheet at live displacement. -/
structure Sees (e : Edict M D ι) (p : Sheet M.N D) : Prop where
  ok : e.loom.OK p
  useCtx : t.ctx.Use e.st p.box.use
  live : e.head.Live (t.pre.tag + p.tag)

end TestCase

/-- Stairs fixed stamp, hitting requested displacements. -/
structure Stair (M : Machine I) where
  stamp : Stamp M
  ask : I → Qty → Tokens
  lane : I → Lane

namespace Stair

variable (a : Stair M)

/-- Eligible displacement. -/
def Cash (s : Station I) (w : Entry I D) :=
  Approaches s.U s.F w.year w.width ∧
    Wallet s.U s.F a.lane w.year

/-- Trial at requested displacement. -/
@[instance_reducible]
def sample (w : Entry I D) : TestCase M D :=
  ⟨a.stamp, ⟨fun i => a.ask i (w.year i), w⟩⟩

/-- After a reserve: samples ready to use. -/
structure Ready (s : Station I) (r : Roles I) (A : I → Tokens) : Prop where
  lane : Supply.Heading s.U s.K s.F a.lane
  trial {D : Type} (w : Entry I D) : a.Cash s w → (a.sample w).Ready s r
  start {D : Type} (w : Entry I D) : a.Cash s w → (a.sample w).ctx.Use s A

end Stair

variable [AddCommGroup D]

namespace Challenge

variable {t : Term I D} (c : Challenge M t)

/-- Station for all vertices of the clearing trial. -/
structure Placed (e : Edict M D ι) (x : TestCase M D) : Prop where
  ready : x.Ready e.st e.roles
  start : x.Sees e (t.sheet M)
  port (j) : x.Sees e (c.port j)
  dest (k) : x.Sees e (c.dest k)

/-- Placed including successor continuation. -/
structure Next.Situated {c} (f : Next (M := M) (s := t) c)
    (e : Edict M D ι) (x : TestCase M D) : Prop where
  placed : c.Placed e x
  later (j) : x.Sees e (f.dest j)

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
