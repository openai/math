module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Propeller
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TesterBand
import OAI.NumberTheory.Langlands.StringDiagramTactic
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {n : ℕ} {i : I}
variable {Y : Fin n → I → Tokens}


private lemma writes_eta {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
    (x : Atom N G) (R : Graded N G) {F : AF N C} (A : Active F) {h : G} (e : h = 0) :
    (Posture.refl x).Writes (.refl x)
      (F.map ((tLUnit _).inv ≫ₐ castArrow rfl (congrArg R.v e.symm) R.unit.hom ▷ₐ _))
      (Ent.id R A x) := by
  subst h
  apply Posture.writes_refl (sub_self _).symm
  unfold Ent.id Ent.ofEq
  congr 1
  unfold Car.pure
  congr 1
  rw [← AF.map_seq]
  simp only [castArrow,Graded.eta, IsoA.trans,IsoA.symm,IsoA.tensor,IsoA.refl, Mor.aid_seq]
  congr 1
  strings


lemma writes_zero {q : Motion M n} (f : ∀ k, Op (Y k) (ped q)) (u) :
    (Posture.refl ((q i).atV u)).Writes (.refl _)
      (h := deg (Band.gains Y 0 i)) ((Band.ops f 0).val i)
      (Ent.id (M.R i) (M.bench i).A _) :=
  writes_eta _ _ _ deg_empty

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
