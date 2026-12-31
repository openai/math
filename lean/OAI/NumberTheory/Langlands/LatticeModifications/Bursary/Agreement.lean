module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Hop
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Bridge

/-!
# Recognition of renewed plates through plain words

Even a *single* successful bump on each gentle ordinary test suffices
for the full continuation guarantee on all signed tests. No consistency
between the bumps has to be checked.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}

def Agrees (s : Station I) (y : Qty) (P Q : Plate p) :=
  ∀ m A, Gentle s y m A → (∀ᶠ i in s.U.f, (A i).Plain) →
    EvenBle s p m (fun i => P.cut i (A i)) (fun i => Q.cut i (A i))

def Borrows (s : Station I) (y : Qty) (P Q : Plate p) :=
  ∀ m A, Gentle s y m A → (∀ᶠ i in s.U.f, (A i).Plain) →
    ∃ D, Tender s D ∧ Fits s A m D ∧ OrdMark s y (fun i => A i ∪ D i) m ∧
      ∃ f : Coins M D, Coined s f ∧
        EvenBle s p m (fun i => (kick p (f i) (A i)).push (Q.cut i (A i)))
          (fun i => P.cut i (A i ∪ D i))

variable {s : Station I} {y : Qty} {P Q T : Plate p}

theorem Renewal.borrows [LoanBank] (r : Renewal s y P Q) (b : Aboard s p) :
    Borrows s y P Q := by
  intro m A a plain
  obtain ⟨D,v⟩ := LoanBank.advance b.toAdjusted a.spare a.need_tendsto
  have o := v.ordinary b.toAdjusted a plain
  have (i : I) : ∃ f, Mint M i (D i) f := by
    obtain ⟨f,c,_⟩ := mint_bank (b.wealth i) (M.bench i).S.bank_top (D i)
    exact ⟨_,c⟩
  choose f c using this
  have n : Coined s f := .of_forall c
  exact ⟨D,v.toTender,v.fits a,o,f,n,r.bump _ a v.toTender (v.fits a) n o⟩

variable [Serre.Available.{0}]

theorem Renewal.agrees [OpenWater] (r : Renewal s y P Q) (b : Aboard s p)
    (t : Borrows s y P T) : Agrees s y Q T := by
  intro m A a plain
  obtain ⟨D,d,k,o,f,c,z⟩ := t _ _ a plain
  have w := r.bump _ a d k c o
  rw [even_iff,Fuse.cut_push] at w z
  rw [even_iff]
  exact ((a.hop d k c).iso b).monic.push_injective (w.trans z.symm)

theorem Agrees.signed (e : Agrees s y P Q) (b : s.Adjusted)
    {m A} (a : Gentle s y m A) {r} (v : Auth s A r) :
    EvenBle s p m (fun i => P.signed i (A i) (r i)) (fun i => Q.signed i (A i) (r i)) := by
  have n := e _ _ (a.root b v).1 (v.mono fun _ z => z.principal.plain)
  rw [even_iff] at n ⊢
  unfold Plate.signed
  rw [Fuse.cut_push,Fuse.cut_push,n]

theorem Renewal.change (r : Renewal s y P Q) (b : s.Adjusted) (e : Agrees s y Q T) :
    Renewal s y P T where
  strict a l _ _ u v :=
    even_iff.mpr ((even_iff.mp (r.strict a l _ _ u v)).trans
      (even_iff.mp (e.signed b a v)))
  pays f a d k c _ _ u v := by
    have z := r.pays f a d k c _ _ u v
    rw [even_iff,Fuse.cut_push] at z ⊢
    rw [← even_iff.mp (e.signed b a u),z]
    exact even_iff.mp (e.signed b (a.union d k) v)
  bump {m A D} f a d k c o := by
    have p : ∀ᶠ i in s.U.f, (A i).Plain :=
      o.plain.mono fun _ z t n => z _ (Finset.subset_union_left n)
    have w := r.bump f a d k c o
    rw [even_iff,Fuse.cut_push] at w ⊢
    rw [← even_iff.mp (e _ _ a p)]
    exact w

theorem renewal_iff [LoanBank] [OpenWater] (b : Aboard s p) (h : Squeeze s y y P P) :
    Renewal s y P Q ↔ Borrows s y P Q := by
  obtain ⟨_,r⟩ := LoanBank.renew b h
  exact ⟨fun t => t.borrows b,fun t => r.change b.toAdjusted (r.agrees b t)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
