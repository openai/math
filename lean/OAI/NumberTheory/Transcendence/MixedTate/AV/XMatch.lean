module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch

/-!
# Realizations via geometric cells

The systems realizing a 1-motive are precisely the ones attached to
frames for (relative) homology of its cell, and similarly for abelian
varieties. Also we can prescribe the marking when the Betti basis matches.

The proofs will also give more precise frame matching results, with the
correspondence of frames using invariant forms and explicit paths.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups Cell AGp

class MotiveMatch : Prop where
  one {n : Type} [DecidableEq n] [Fintype n] (M : OneMotive qbar) (X : HSys n) :
    M.Realizes X ↔
    ∃ r : M.cell.Frames (algebraMap qbar ℂ) 1 n, X = r.hsys.dual
  av {n : Type} [DecidableEq n] [Fintype n] {A : AGp (Sp qbar)} (ha : A.AbVar) (X : HSys n) :
    A.Realizes X ↔
    ∃ r : (single A.alg).Frames (algebraMap qbar ℂ) 1 n, X = r.hsys.dual
  mark [ExpTheory] {n : Type} [DecidableEq n] [Fintype n]
    {A : AGp (Sp qbar)} [PreconnectedSpace (A.pt qbarPt)] (ha : A.AbVar)
    (m : A.Mark qbarPt n) (r : (single A.alg).Frames (algebraMap qbar ℂ) 1 n)
    (hm : r.b = m.betti) :
    ∃ f : A.Frame n, f.mark = m ∧ f.Model r.hsys.dual

end OAI.NumberTheory.Transcendence
