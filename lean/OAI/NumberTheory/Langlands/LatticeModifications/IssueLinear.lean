module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.TenderLinear
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read

/-!
# Script arithmetic of payments
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {σ : Type} {L : Lab σ} {d : Direction L}
    {s t w : d.desk.Script} {z : ℂ}

namespace Register.Valid

variable {R : Register d} {dim : ℕ} {K : Tariff}
    (u : R.Valid dim K)
include u

theorem pay_agree (hs : d.desk.Sound s) (ht : d.desk.Sound t) (e : d.desk.Agree s t) :
    R.pay s = R.pay t := by
  funext X
  exact congrArg (MvPolynomial.eval 0) (u.laws.unique ht
    (u.laws.of_agree hs (u.reads hs) e) (u.reads ht) X (u.top X))

theorem pay_blend (hs : d.desk.Sound s) (ht : d.desk.Sound t) (hw : d.desk.Sound w)
    (e : d.desk.Blend s t z w) :
    R.pay s = R.pay t + z • R.pay w := by
  funext X
  rw [pay,u.laws.blend hs ht hw (u.reads hs) (u.reads ht) (u.reads hw) e X (u.top _),
    map_add,Euler.eval_smul]
  rfl

end Register.Valid

namespace Scene.Passbook.Valid

open Lab

variable {A : Scene L} {m : Seal.Mode} {P : A.Passbook d} {dim : ℕ}
    (u : P.Valid m dim)
include u

theorem issue_agree (hs : d.desk.Sound s) (ht : d.desk.Sound t) (e : d.desk.Agree s t) :
    P.issue m s = P.issue m t :=
  congrArg (A.tender m P.till.home d.old P.seed) (u.valid.register.pay_agree hs ht e)

theorem issue_blend [BookLaw] [SealLaw] (a : A.Ready)
    (hs : d.desk.Sound s) (ht : d.Eligible t) (hw : d.Eligible w)
    (e : d.desk.Blend s t z w) :
    P.issue m s = P.issue m t + z • P.issue m w := by
  have ft := u.valid.register.through_old ht
  have fw := u.valid.register.through_old hw
  rw [issue,u.valid.register.pay_blend hs ht.sound hw.sound e,
    u.sold.tender_add a u.license ft (fw.smul z), u.sold.tender_smul a u.license fw]
  rfl

end Scene.Passbook.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
