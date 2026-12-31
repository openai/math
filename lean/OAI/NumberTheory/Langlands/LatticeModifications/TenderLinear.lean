module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.CreditLine
import OAI.NumberTheory.Langlands.BUP.Summable.TakeCalc

/-!
# Ticket linearity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Lab Filter

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    [BookLaw] {V : Venue M} {p : Route ι κ} {x y : V.C.Obj → ℂ}

namespace Lab.Venue.License

variable (v : V.License L p)
include v

private theorem sums (h : V.Through (p L.base) x) :
    (V.deferCat L p).bup.Summable (fun _ => x) :=
  h.defer.summable v.stock.inPrint

theorem late_zero : V.late L p 0 = 0 :=
  (sums v (.zero ..)).take_zero v.stock.inPrint.valid (.of_forall fun _ => rfl)

theorem late_add (h : V.Through (p L.base) x) (k : V.Through (p L.base) y) :
    V.late L p (x+y) = V.late L p x + V.late L p y :=
  (sums v (h.add k)).take_add v.stock.inPrint.valid (sums v h) (sums v k)
    (.of_forall fun _ => rfl)

theorem late_smul (h : V.Through (p L.base) x) (r : ℂ) :
    V.late L p (r • x) = r • V.late L p x :=
  (sums v (h.smul r)).take_smul v.stock.inPrint.valid (sums v h)
    tendsto_const_nhds (.of_forall fun _ => rfl)

end Lab.Venue.License

namespace Scene

variable {A : Scene L} {m : Seal.Mode}
    {g : A.seed.Rep V.C.Obj} {u w : (A.sec m).C.Obj → ℂ}

theorem Sold.tender_zero (t : A.Sold m V p g) (v : V.License L p) :
    A.Tender m V p g 0 0 := by
  obtain ⟨_, _, f⟩ := t
  exact ⟨_, _, f, by rw [v.late_zero,map_zero]⟩

theorem Tender.smul (t : A.Tender m V p g x u) (v : V.License L p)
    (h : V.Through (p L.base) x) (r : ℂ) :
    A.Tender m V p g (r • x) (r • u) := by
  obtain ⟨_, _, f, rfl⟩ := t
  exact ⟨_, _, f, by rw [v.late_smul h,map_smul]⟩

variable [SealLaw]

theorem Tender.add (t : A.Tender m V p g x u) (t' : A.Tender m V p g y w)
    (a : A.Ready) (v : V.License L p)
    (h : V.Through (p L.base) x) (k : V.Through (p L.base) y) :
    A.Tender m V p g (x+y) (u+w) := by
  obtain ⟨_, _, f, rfl⟩ := t
  exact ⟨_, _, f, by rw [v.late_add h k,map_add,t'.via a v k f]⟩

namespace Sold

variable (t : A.Sold m V p g) (a : A.Ready) (v : V.License L p)
include t a v

theorem tender_add (h : V.Through (p L.base) x) (k : V.Through (p L.base) y) :
    A.tender m V p g (x+y) = A.tender m V p g x + A.tender m V p g y :=
  ((t.tender x).add (t.tender y) a v h k).tender_eq a v (h.add k)

theorem tender_smul (h : V.Through (p L.base) x) (r : ℂ) :
    A.tender m V p g (r • x) = r • A.tender m V p g x :=
  ((t.tender x).smul v h r).tender_eq a v (h.smul r)

def amount (t : A.Sold m V p g) (a : A.Ready) (v : V.License L p) :
    V.creditLine (p L.base) →ₗ[ℂ] ((A.sec m).C.Obj → ℂ) where
  toFun x := A.tender m V p g x
  map_add' x y := t.tender_add a v x.2 y.2
  map_smul' r x := t.tender_smul a v x.2 r

end Sold
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
