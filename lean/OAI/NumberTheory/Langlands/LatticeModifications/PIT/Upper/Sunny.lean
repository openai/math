module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program

/-!
Boot for scalar emissions. The last two arguments of sun_boot are available
as Batch.text_empty and Sun.heq_shot (SunPulse).
-/

lemma sun_support (s : Sun M) (r : Region M) (U : UFrame I) : s.shot.Uses U r :=
  show (Guard.ofRegion r).OK U s.shot from
    .of_forall fun i j _ _ => by
      exact Guard.accepts_regrade
        (Guard.ofRegion_safe r ((M.bench i).s.supports_passive (r i) (s.act i j))) (sub_zero _).symm

lemma legal_heq {p q : Batch M.N} {f : Shot M p} {g : Shot M q}
    (a : p = q) (b : HEq f g) (c : e.loom.Legal f) : e.loom.Legal g := by
  cases a; cases b; exact c

lemma sun_boot [RoofLaw] (b : e.Basic) {s : Sun M} {d k}
    (h : s.Emits e.st.U e.toOrders d k) (g : e.guard.OK e.st.U s.shot)
    (w : Batch.text M (fun _ => ∅) = Batch.unit M.N)
    (u : HEq s.shot (Pulse.shot s.pulse)) :
    Boot (Course.full e) e.unit (e.pure d) s.shot :=
  ((Word.pure e d).boot_pulse s.pulse (Course.basics_full False) b False.elim
    ⟨h.pulse, legal_heq w.symm u ⟨sun_support ..,g⟩⟩).of_heq rfl (Sheet.ext w rfl) u.symm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
