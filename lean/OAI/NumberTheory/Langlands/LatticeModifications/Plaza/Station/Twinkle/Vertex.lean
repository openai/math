module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Solver.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence.CadenceBattery
import OAI.NumberTheory.Langlands.LatticeModifications.VertexSolverSolve

/-!
# Vertex Solver

Apply in our systems with annual batteries.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open ArithmeticIntersections Arith Supply Solo Pair DG

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {I : Type} {U : UFrame I}
  {H : Plaza.Station W U} {c : Seal.Mode} {area : Anchor.Plaque S → ℝ}

public theorem Twinkle.solver_lengths (s : H.Twinkle c area) :
    AllLengths H.star.H := by
  exact s.spool.some.toEcho.lengths

public theorem Twinkle.solved (s : H.Twinkle c area)
    {e : H.spool} (Y : H.Y c e) (X : H.X c e)
    {m n} (g : Tramline.Boarding Y m) (h : Tramline.Boarding X n)
    (hg : g.booth.Good) (hh : h.booth.Good)
    (ω : Anchor.Plaque S) (π : ℕ → Finpartition ω)
    (fine : (H.dealAt area Y X).batch.Fine g.booth h.booth π) :
    Solver.Value ((H.dealAt area Y X).batch.session g.booth h.booth H.bank π)
      (Cadence.annual U (fun _ => H.star.H))
      ((H.dealAt area Y X).color H.bank ω) := by
  have : AllLengths H.star.H := s.solver_lengths
  exact (s.accounts Y X).solved hg hh fine (Cadence.annual_enough U (fun _ => H.star.H))

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
