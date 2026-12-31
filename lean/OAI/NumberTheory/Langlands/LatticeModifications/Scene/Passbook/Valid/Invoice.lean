module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.TenderLinear

/-!
# Tendering invoices
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid

open Lab DG Peak

variable {σ : Type} {L : Lab σ} {A : Scene L} {d : Direction L}
    {P : A.Passbook d} {m : Seal.Mode} {dim : ℕ}
    [BookLaw] [SealLaw]
    (h : P.Valid m dim) (a : A.Ready)
    {θ} (t : A.Ticket m P.till.home d.old P.seed 1 θ)
include h a t

theorem late_script {s} (b : d.Eligible s) (Z) :
    P.till.home.late L d.old (P.till.register.pay s) (θ.h.obj Z) = P.issue m s Z := by
  have e := (h.tender s).via a h.license (h.valid.register.through_old b) t
  rw [DMap.collect_one] at e
  exact congrFun e Z

theorem late_invoice {p : Invoice d} (b : p.Eligible) (Z) :
    P.till.home.late L d.old
      (fun X => p.read (fun s => P.till.register.pay s X))
      (θ.h.obj Z) =
        p.read (fun s => P.issue m s Z) := by
  classical
  let u i : P.till.home.C.Obj → ℂ := P.till.register.pay (p.script i)
  unfold Invoice.read
  change P.till.home.late L d.old (fun X => ∑ i ∈ p.s, p.weight i * u i X) _ = _
  rw [show (fun X => ∑ i ∈ p.s, p.weight i * u i X) =
      ∑ i ∈ p.s, p.weight i • u i by ext; simp]
  suffices P.till.home.Through (d.old L.base) (∑ i ∈ p.s, p.weight i • u i) ∧
    P.till.home.late L d.old (∑ i ∈ p.s, p.weight i • u i) (θ.h.obj Z) =
    ∑ i ∈ p.s, p.weight i * P.issue m (p.script i) Z from this.2
  change ∀ i ∈ p.s, _ at b
  revert b
  induction p.s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty, Finset.sum_empty, h.license.late_zero]
    exact ⟨.zero .., rfl⟩
  | @insert i k ik ih =>
    intro b
    obtain ⟨g,e⟩ := ih (fun j jk => b j (by simp [jk]))
    have bi := b i (by simp)
    have f := h.valid.register.through_old bi
    rw [Finset.sum_insert ik, Finset.sum_insert ik]
    refine ⟨(f.smul _).add g, ?_⟩
    rw [h.license.late_add (f.smul _) g, Pi.add_apply, e, h.license.late_smul f, Pi.smul_apply,
      h.late_script a t bi]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid
