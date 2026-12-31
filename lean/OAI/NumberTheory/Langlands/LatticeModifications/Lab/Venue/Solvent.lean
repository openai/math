module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill

/-!
# Billing solvency
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

structure Solvent (U : UFrame I) (V : I → Venue L) (x : ∀ i, (V i).C.Obj → ℂ) : Prop where
  crew : Crew U V
  purse : Purse U V L.base x

namespace Solvent

variable [BookLaw] (h : Solvent U V x)
include h

lemma summable : (Catalog.family U V).bup.Summable x :=
  h.purse.cash.summable h.crew.stock.inPrint

lemma valid : (Catalog.family U V).bup.Valid :=
  h.crew.stock.inPrint.valid

lemma charge : IsCharge (C := (mix U V).C.triCat) (pool U V x) :=
  h.purse.cash.take_isCharge h.crew.stock.inPrint

lemma bill_comp {A B : Venue L} {F : A.C ⟶ B.C}
    {G : B.C ⟶ (mix U V).C} {H} (e : F ≫ G = H) :
    F.pull (bill U V G x) = bill U V H x := by
  rw [← e]
  exact (h.charge.pull_comp F G).symm

end Solvent
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
