module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Torch

/-!
# Physical and marked positivity tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


variable [Serre.Available.{0}]

/-- `Passed S u D`: evaluation with prefix u fits (input lengths bounded) on
D, and reads exactness of every marked-positive board when its vertices are
in D. Only broad packets tested, mixed role usage (all roles permitted). -/
structure Passed (S : Stock M) (u : Sheet M.N Idle) (D : Sheet M.N Idle → Prop) : Prop where
  fit {p} : BroadL M S.s (mixed I) p → D p → S.Fit (u * p)
  exact {n} {X : Board M Idle n} : S.MarkedPositive X →
    (∀ v, BroadL M S.s (mixed I) (X.obj v)) →
    (∀ v, D (X.obj v)) → S.reader.Exact (X.wl u)

/-- Actual marked and physical contexts pass, wherever they open the packets. -/
structure Served (S : Stock M) (z : Stamp M) (l : Hardware I) : Prop where
  pays (β) : ∃ h, l.Pays M S.s β h
  stamped (y : Turn S.s l) (e) : Passed S (marked z y.Y e) y.Opens
  physical (y : Turn S.s l) (e) {β h} : y.First β → l.Pays M S.s β h →
    Passed S (paid M y.Y e h) (y.OpensFast β)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
