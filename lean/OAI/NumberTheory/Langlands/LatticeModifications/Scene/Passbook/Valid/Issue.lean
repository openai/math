module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-! Bounds on issues. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid

open Lab

variable {σ : Type} {L : Lab σ} {A : Scene L} {d : Direction L}
    {P : A.Passbook d} {m : Seal.Mode} {dim : ℕ}
    (h : P.Valid m dim)
include h

theorem license : P.till.home.License L d.old :=
  ⟨Venue.staffed h.valid.bench, h.finite, h.valid.direction.safe⟩

theorem tender (s) :
    A.Tender m P.till.home d.old P.seed (P.till.register.pay s) (P.issue m s) :=
  h.sold.tender _

variable [BookLaw] {s : d.desk.Script}

theorem isCharge (b : d.Eligible s) :
    IsCharge (C := (A.sec m).C.triCat) (P.issue m s) :=
  (h.tender s).isCharge h.license (h.valid.register.through_old b)

theorem funds (a : (A.sec m).Staffed)
    {t r y} (hy : L.NN y) (c : d.Cheap s t r (d.old.vec y)) :
    (A.sec m).Funds (ic y) ((tariff dim).bill t r) (P.issue m s) := by
  apply (h.tender s).funds h.license
    (h.valid.register.through_old (c.eligible hy)) a
  · simpa [mem_ctube]
  · rw [Route.ic_of_zero h.valid.direction.zero]
    exact h.valid.register.funds c

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid
