module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ApronRewind

/-! # Knot step is a rewind -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot
open scoped Ac
open Rollout

theorem step_rewinds {I : Type} (M : Machine I) (i) (s x : Atom (M.N i) Grade) (p a) :
    M.Rewinds i (pkg M i (.single s) x p)
      (pkg M i (.single (Column.plus s a)) x p) a
      (step M i s a x p).hom :=
  apronRewind M i (pkg M i (.single s) x p).idx
    (fun j => s.g + x.g + (p.term j.2).g)
    (fun j => ((leaf M i).extend x.aux).extend (p.term j.2).aux)
    s.aux a

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot

