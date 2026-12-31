module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee.Widen
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Agreement
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket

/-!
# Agreement of reimbursements across palettes

A station's supply may allow a larger palette than its testing palette.
There may also be a station at the larger palette with a second cutting plate.
If they agree on ordinary width tests on the smaller, so do their renewals
even on loose tests. Then, renewal pricing of an ordinary term after a tender
insertion, even off-palette: compute at the wider palette on that term, or at
the narrower one (if supported before insertion) and then push by insertion;
same result.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee

open scoped Ac

open PIT FullTest Supply Filter

set_option autoImplicit false

variable {I : Type} {M : Machine I}

open Bursary

variable {s : Station I} {y : Qty} {p : Lamps M} {P P' Q Q' : Plate p}

private lemma penny_signed (P : Plate p) (i) (C) :
    P.signed i C (Slip.penny M i C) = P.cut i C := by
  rw [Plate.signed, Slip.penny_map]
  simp [Slip.penny]

lemma plain_insert {m : I → Marker} {A D : I → Tokens}
    (renew : Renewal s y P Q)
    (a : Gentle s y m A) (t : Tender s D) (k : Fits s A m D)
    (pa : ∀ᶠ i in s.U.f, (A i).Plain)
    (pc : ∀ᶠ i in s.U.f, (A i ∪ D i).Plain)
    (g : Coins M D) (coin : Coined s g) :
    EvenBle s p m
      (fun i => (kick p (g i) (A i)).push (Q.cut i (A i)))
      (fun i => Q.cut i (A i ∪ D i)) := by
  simpa only [penny_signed] using renew.pays g a t k coin
    (fun i => Slip.penny _ _ (A i))
    (fun i => Slip.penny _ _ (A i ∪ D i))
    (pa.mono fun _ => Slip.penny_valid) (pc.mono fun _ => Slip.penny_valid)

variable [Serre.Available.{0}] [OpenWater] [LoanBank]

lemma agrees
    (aboard : Aboard s p)
    (le : OrdLE s y P P') (ge : OrdLE s y P' P)
    (renew : Renewal s y P Q)
    (renew' : Renewal s y P' Q') :
    Agrees s y Q Q' := by
  apply renew.agrees aboard
  intro m A a pa
  obtain ⟨D,t,k,h,g,c,w⟩ := renew'.borrows aboard _ _ a pa
  exact ⟨D,t,k,h,g,c,even_iff.mpr ((even_iff.mp w).trans
    (even_iff.mp ⟨ge _ _ h,le _ _ h⟩))⟩

variable {H : Face} {d : I → Tokens → Prop}

theorem anchor
    (sub : s.F ⊆ H) (slots : s.F.slots = H.slots)
    (aboard : Aboard s p)
    (le : OrdLE s y P P') (ge : OrdLE s y P' P)
    (renew : Renewal s y P Q)
    (renew' : Renewal {s with F := H, starts := d} y P' Q')
    {m : I → Marker} {A D C : I → Tokens}
    (a : Gentle s y m A)
    (t : Tender {s with F := H, starts := d} D)
    (k : Fits {s with F := H, starts := d} A m D)
    (union : ∀ i, A i ∪ D i = C i)
    (pa : ∀ᶠ i in s.U.f, (A i).Plain)
    (pc : ∀ᶠ i in s.U.f, (C i).Plain)
    (g : Coins M D) (coin : Coined s g) :
    EvenBle s p m
      (fun i => ((p i).eye.map (put M i (A i) (D i) (C i) (g i))).push (Q.cut i (A i)))
      (fun i => Q'.cut i (C i)) := by
  have : C = fun i => A i ∪ D i := (funext union).symm
  subst C
  have w := agrees aboard le ge renew (renewal_narrow renew' sub slots)
  have v : EvenBle s p m
      (fun i => (kick p (g i) (A i)).push (Q'.cut i (A i)))
      (fun i => Q'.cut i (A i ∪ D i)) :=
    plain_insert renew' (gentle_widen a sub slots d) t k pa pc g coin
  rw [even_iff, Fuse.cut_push] at v ⊢
  rw [even_iff.mp (w _ _ a pa)]
  exact v

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Referee
