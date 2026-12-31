module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

/-!
# Rectangular revenue

Measure capacity through the multiplication itself rather than a
tenant. At Year-wire X,Y → Z, spectator U,V of rank one,
take arbitrary input D on XU.
Measure the size of D modulo its price plate.
Cost is the same measurement after multiplying into Z(UV) by
a small trim of the price plate on YV.
We recover almost all the size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}

abbrev couple (U V : Battery M) : Battery M := fun i => U i ⊗ₒ V i

def swim (A B C : I → Tokens) (U V : Battery M)
    (D : h.Cuts (cell A U)) (E : h.Cuts (cell B V)) :
    h.Cuts (cell C (couple U V)) :=
  fun i =>
    (h i).c.map (Palet.swim ((M.book i).mul (A i) (B i) (C i)) (U i) (V i)) <|
      (h i).g.rect (D i) (E i)

namespace Period

variable (q : Period s h O)

def charge (A : I → Tokens) (a : O.Fee) (U : Battery M) (D : h.Cuts (cell A U)) (i : I) : ℝ :=
  gap (D i) ((q.panel a).withWr A U i)

def Recovers (A B C : I → Tokens) (a b : O.Fee) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (U V : Battery M) (D : h.Cuts (cell A U)) (E : h.Cuts (cell B V)),
      (∀ᶠ i in s.U.f, (h i).c.rank (U i) = 1) →
      (∀ᶠ i in s.U.f, (h i).c.rank (V i) = 1) →
      (∀ᶠ i in s.U.f, (h i).sal (E i)) →
      (q.coin B).max δ (fun i => gap ((q.panel b).withWr B V i) (E i)) →
        (q.coin A).max ε (fun i =>
          q.charge A a U D i - q.charge C (a+b) (couple U V) (swim A B C U V D E) i)

end Period

class RecoveryKit : Prop where
  recovers {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
    {s : Station I} {h : Holders p} {O : Orchard σ} {q : Period s h O} {A B C} {a b} :
    q.Good →
    q.Joint A B C → Period.Steady s A → Period.Steady s B →
    O.Valid a → O.Live (q.z B) b →
      q.Recovers A B C a b

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
