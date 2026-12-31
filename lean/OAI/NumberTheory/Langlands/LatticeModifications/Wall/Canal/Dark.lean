module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CanalCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll

/-!
# Unmarked inspectors and currents.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
open _root_.CategoryTheory AG Space

variable {R : Roster} {S S' : Shape R}

def Dark {A} (i : Inspector S A) : Prop :=
  ¬ ∃ b : Badge S A, b.data = i.x

def Paired (c : Current S S') (dot : ∀ {A}, Badge S' A → Badge S A → Prop) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    ⦃i : Inspector S (CommAlgCat.of R.k K)⦄ ⦃j⦄, c.star i j →
    (∃ b b', dot b' b ∧ i = b.inspector ∧ j = b'.inspector) ∨ (Dark i ∧ Dark j)

class DarkAPI (R : Roster) : Prop where
  unique {S : Shape R} {q : Eon} {a} {h : q.Valid S a} {i : R.I} {α : Type}
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    {u : Inspector S (CommAlgCat.of R.k K)} (hu : Dark u)
    {x y : (h.reed i α).Y (CommAlgCat.of R.k K)} :
    (h.reed i α).base.app x = (S.forget le_top).app u.x →
    (h.reed i α).base.app y = (S.forget le_top).app u.x → x = y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
