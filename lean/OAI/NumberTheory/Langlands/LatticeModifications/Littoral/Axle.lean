module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Meter

/-!
# Broad-packet readings for bare tester
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

open FullTest

class Axle : Prop where
  seen {I : Type} {M : Machine I} {S : Stock M} {m} {p : Sheet M.N Idle}
    (u : Ready S.w S.v) (h : Glint S.s m p) : Seen S.s S.v p
  dust {I : Type} {M : Machine I} {S : Stock M} [Serre.Available.{0}] {m}
    {p : Sheet M.N Idle} (u : Ready S.w S.v) (h : Glint S.s m p)
    (z : HasMass S.s m p.box 0) : IsZeroA (S.reader.obj p)
  cast {I : Type} {M : Machine I} {S : Stock M} [Serre.Available.{0}] {m p n}
    {c : Convoy M Idle n}
    (u : Ready S.w S.v) (h : S.Cast c)
    (g : ∀ a, Glint S.s m ((c.board.wl p).obj a)) :
    S.reader.Exact (c.board.wl p)

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
