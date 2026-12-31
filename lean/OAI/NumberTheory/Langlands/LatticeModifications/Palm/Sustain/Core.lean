module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorTack
public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book

/-!
# Palm setup

The Palm sustained part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm
open DG Lab Keel

variable {I ι : Type} {U : UFrame I} {L : Lab ι}

/-- Year fan sustained; at all prices its sustained piece realizes the scene. -/
def Sustain (A : Scene L) (m : Seal.Mode) (B : Catalog U L)
    (x : ∀ i, (yard.box A.seed).Rep (B.C i).Obj) : Prop :=
  B.bup.Issues x (B.bup.issue x) ∧
    ∃ (q : (B.bup.issue x).Quiet), ∃ f g, Nonempty ((Fan.fromBox q).sustains g) ∧
      A.At m B.book.P.price g 1 f

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
