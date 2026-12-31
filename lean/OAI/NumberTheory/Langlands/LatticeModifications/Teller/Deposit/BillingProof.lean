module

public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Receipts
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Tuition
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Scalar
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Capped
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Team.Scheduled
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Paying out of a salary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Pillar Supply Wall Bakery

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}
    {D : Deposit s v Q}

private lemma earn (h : D.Posted) (uncharged : Uncut s)
    {n} {fee : Entry I Q.Yaw} {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ j, StepOp (Y j) E} (team : Schedule.SetUp s fee Y E)
    (t : D.teller.schedule.admits fee f) :
    Team s fee.width Y ∧ D.Tuition f fee.width fee.yaw := by
  obtain ⟨dim,-,l,stack,w,p,wins⟩ := t
  refine ⟨Team.scheduled uncharged team (fun j => (stack j).steps.mono (fun _ h => h.plain)),
    dim,l,w,p,fun j => ?_⟩
  obtain ⟨earn,-,raises⟩ := h.licensed _ l (stack j) (wins j)
  refine ⟨earn,fun c l b => ?_⟩
  obtain ⟨y,a,p,-⟩ := raises c l b
  exact ⟨y,a,p⟩

variable [Bakery.Kit] [WageKit] [Receipts]

private theorem bills_of (h : D.Posted) (b : Aboard s v.lamp) (u : Uncut s) :
    D.Bills where
  regular := h.toValid.regular
  scalar := by
    rintro d a k ⟨r,p,-,rfl,rfl,e⟩
    exact h.toValid.sun r (h.shift _ (mul_pos (by exact_mod_cast p) h.tiler.pos)) e
  separates scopeY _ _ sq := by
    cases sq
    exact h.toValid.separates ‹_› scopeY
  paid := by
    intro _ fee _ _ f y paid
    obtain ⟨team,t⟩ := earn h u y paid
    exact t.walks h.toValid team
  late := by
    intro d x a p _ fee _ _ f y hot c A m ft openA
    obtain ⟨team,t⟩ := earn h u y hot.1
    exact t.late h.toValid team (h.toValid.capped b) y.usage.spare.roleSpare
      hot.2 p c A m ft openA.spare
  quote := h.toValid.quote

theorem billingLaw : BillingLaw where
  bills := bills_of

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
