module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Threaded
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Fill
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Actual

/-! # Association compatibility at native seeds, including all spectators -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open DG Supply Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

public theorem Dress.Salary.cross
    {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {c : Seal.Mode}
    {d d' : Dress f U F c} {a : d.Span d'} {e s s'}
    {k : d.Shot e s} {k' : d'.Shot e s'}
    (r : Dress.Salary a k k') (h : d.Age) (h' : d'.Age)
    (x : d.O.Seed) (z w : f.A U) :
    Cross r.move (d.O.gen.obj x) z w := by
  have T := actual f U F c
  have := Golden.proved
  exact r.copy.cross ((T.paid h).legitimate k) ((T.paid h').legitimate k') x z w

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
