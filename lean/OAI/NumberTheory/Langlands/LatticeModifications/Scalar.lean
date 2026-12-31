module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Bridge

/-! # Continuing through slit salaries -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT
open scoped Ac

private theorem loan_push_comm {C : Ac.{0}} [Abel C] (a : Scalar C) {X Y : C} (f : Mor X Y) (b : Sb X) :
    f.push ((a.app _).push b) = (a.app _).push (f.push b) := by
  rw [← Mor.seq_push, ← Mor.seq_push]
  exact congrArg (fun f : Mor X Y => f.push b) (a.natural f).symm

variable {I : Type} {M : Machine I} {p : Lamps M}

private theorem loan_eval (P : Plate p) (a : Scalars p) (i A) :
    (P.push a).cut i A = ((a i).app _).push (P.cut i A) := rfl

theorem PIT.Plate.signed_push (P : Plate p) (a : Scalars p) (i A r) :
    (P.push a).signed i A r = ((a i).app _).push (P.signed i A r) :=
  loan_push_comm (a i) _ _

namespace Bursary

variable [Serre.Available.{0}] {s : Station I} {y : Qty} {P Q : Plate p}

private theorem send {m} {X : ∀ i, (p i).C} {U V : ∀ i, Sb (X i)}
    (e : EvenBle s p m U V) (a : Scalars p) :
    EvenBle s p m (fun i => ((a i).app _).push (U i)) (fun i => ((a i).app _).push (V i)) := by
  rw [even_iff,Fuse.cut_push,Fuse.cut_push,even_iff.mp e]

private theorem send₂ {m} {X Y : ∀ i, (p i).C} {U : ∀ i, Sb (X i)} {V : ∀ i, Sb (Y i)}
    {f : ∀ i, Mor (X i) (Y i)}
    (e : EvenBle s p m (fun i => (f i).push (U i)) V) (a : Scalars p) :
    EvenBle s p m (fun i => (f i).push (((a i).app _).push (U i)))
      (fun i => ((a i).app _).push (V i)) := by
  simp only [loan_push_comm]
  exact send e a

theorem Renewal.push (r : Renewal s y P Q) (a : Scalars p) :
    Renewal s y (P.push a) (Q.push a) where
  strict g h b c t u := by
    simp only [Plate.signed_push]
    exact send (r.strict g h b c t u) a
  pays f g d k v b c t u := by
    simp only [Plate.signed_push]
    exact send₂ (r.pays f g d k v b c t u) a
  bump f g d k v o := by
    simp only [loan_eval]
    exact send₂ (r.bump f g d k v o) a

end Bursary

end OAI.NumberTheory.Langlands.LatticeModifications
