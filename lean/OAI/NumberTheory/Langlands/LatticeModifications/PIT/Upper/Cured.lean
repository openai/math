module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Share
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Spar.Pivot
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


open Lab

lemma cured [RoofLaw] {flat : Prop} {a : Crew M D} {d z}
    (w : a.Sound e flat) (o : Reserves e)
    (k : a.Cure e d z) : WindSafe e d z := by
  intro s p gap _ _ Y _ g i hi
  obtain ⟨q,r⟩ := o.word (e.head.lab s.val.tag)
  have eq : e.head.lab p.val.tag - e.head.lab q.tag = z := by rw [r]; exact gap
  clear gap
  subst z
  let F (b : Bool) :=
    qr (e.head.lab (p.val.tag + Entry.pure (if b then -d else 0)) - e.head.lab q.tag)
  obtain ⟨_,t⟩ := o.normal
  obtain ⟨_,thin,_⟩ := Supported.exists_thin (𝟙 p)
  obtain ⟨l,u,a,j,_,_,m⟩ := high w.basic k.2 _ (Set.finite_range F)
    t (own p).spare.roleSpare thin
  have S : Spar p l d := ⟨w.basic,k.1,u,j⟩
  have c := S.certified w q (fun v hv => by
    unfold Beyond positiveGap
    change e.head.cone.Pos (qr (e.head.lab (p.val.tag + (l.bump (Fin.tail v) + Entry.pure (if v 0 then -d else 0))) - _))
    rw [← add_assoc, add_right_comm, lab_add w.basic,add_sub_right_comm,map_add]
    exact m (Fin.tail v) hv (F (v 0)) (Set.mem_range_self _)) a i hi
  have v := vanish_at w o (Course.basics_full _) (rising_full w o)
    s q r (S.tipped g).some c
  exact ⟨fun _ _ => (DGCat.Shift.targetTri e.program.test.T _ Y i).injective (v.allEq _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
