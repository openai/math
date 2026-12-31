module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.FareUses
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-! Dynamic traffic permit and kick notice. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

variable (a : Tube l H M)
variable {p q s : Batch M.N} {v : Grain M.N}

structure Permit (R : Region M) : Prop where
  plant {p : Batch M.N} {v : Grain M.N} : Trim a.U p → a.seed v → a.seed (load p v)
  ok {v w : Grain M.N} {f : Shoot M v w} : v.ag = w.ag → f.tape.Uses a.U R → a.ok f

variable {a} {d : Bool} {R : Region M}

theorem Permit.adm {r : Road p q} (h : a.Permit R) (g : a.seed v)
    (u : roadUses a.U R r)
    (n : r.Nodes (Trim a.U)) :
    r.All fun f => a.Admits (toll f v) :=
  (n.and u).mono fun _ x => ⟨h.plant x.1.1 g, h.plant x.1.2 g, h.ok rfl (toll_uses x.2 v)⟩

/-- Metadata ready to run one crossing. -/
structure Notice {a : Tube l H M} (d : Bool) (k : Road a.stamp s)
    (r : Road p q) (v : Grain M.N) (R : Region M) where
  c : a.Canal d
  seed : a.seed v
  runs {x} : a.seed x → x.ag = v.ag → c.Runs k x
  path : r.All (c.anchor.Edge a.lamps)
  permit : a.Permit R
  su : roadUses a.U R r
  zone : Region M
  ku : roadUses a.U zone k
  apart : Apart a.U zone R

namespace Notice
variable {k : Road a.stamp s} {r : Road p q} (w : Notice d k r v R)
include w

theorem trims : r.Nodes (Trim a.U) :=
  (Lane.nodes w.path).weaken fun _ g => (w.c.anchor.port g).trim

theorem shifted : a.seed (load q v) := w.permit.plant w.trims.ends.2 w.seed

theorem raise : a.Raise d w.c.manifest k r v :=
  (w.runs w.seed rfl).raise w.path (w.permit.adm w.seed w.su w.trims)

