module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Earn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RaiseKit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


namespace Firm
variable (v : Firm s o h B)
include v

/-- Pay rate step at literal target yaw offset (no relaxation). -/
lemma flow {d : Entry I D} (hp : Sound s p) (hq : Sound s q) (tag : p.tag + d = q.tag)
    (raise : o.duo.Raises d.width d.yaw)
    (send : ∀ a, Zone o p a → ∀ b, (f.tape o.mask).Sends s
      (o.duo.cut a b) (o.duo.cut (a+d.yaw) (b||k))) :
    Wage s o h p q k f := by
  apply wage_direct
  intro a z
  refine ⟨a,?_⟩
  have e : a + q.tag.yaw = a + p.tag.yaw + d.yaw :=
    (congrArg (fun t : Entry I D => a + t.yaw) tag.symm).trans (add_assoc ..).symm
  rw [e]
  have z' : Zone o q (a + p.tag.yaw + d.yaw) := by
    show o.duo.zone _ _
    rw [← tag]
    exact raise _ _ z
  exact ⟨z',by rw [PIT.Heading.relax,sub_self]; exact v.valid.zero,
    fun c => (v.sends_iff hp hq z z' _ _ _).mp (send _ z c)⟩

lemma shot (r : Raisin s o h) {f : Shot M p.box} (hp : FreeParcel s p)
    (pay : o.Pays s s.Open k p f) :
    Earn s o h 1 p k f := by
  intro _ x l b c
  refine v.flow (dressed Parcel.one l b) (dressed hp l c) ?_ pay.raises ?_
  · simp
  · intro a z d
    exact r.paid pay hp x l c a (by simpa [Zone] using! z) d

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
