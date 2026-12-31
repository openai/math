module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Raise

import OAI.NumberTheory.Langlands.DG.MapTrans
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Resolution on a rising course.
-/

open Program cpx

variable [RoofLaw] (b : e.Basic) {c : Course e}
  {h : Heading D ι} {t : Stamp M} {P Q : Set (Entry I D)}

def tags (P : Set (Entry I D)) (p : e.Packet) := p.val.tag ∈ P

include b

lemma reach_step (a : c.Stable) (w : Voyage.Step e h t c.invites P Q)
    (X : c.test.Tw.Obj) (k : Cover X (tags P)) : c.test.Reach X (tags Q) := by
  obtain ⟨A,o,i⟩ := owns_family _ (fun j => own (X.cell j))
  obtain ⟨r,d,C,_,_,_,F,_,s,m,Y,rfl⟩ := vessel X
  obtain ⟨l,v,z,u,_,g,f,_⟩ := w A o.spare.roleSpare r d
  have t : Tide l F :=
    ⟨b,v,fun x => (Away.symm u).of (by obtain ⟨j,h⟩ := m x; rw [← h]; exact i j),
     r,d,s,g⟩
  have w : c.test.Reach ((map (t.wave.obj ⊥)).obj Y) (tags Q) :=
    @Test.reach_of_cube _ c.test _ _ _ _ _ _ Y _ t.wave
      (fun v => inferInstanceAs (t.wave.obj v).Additive) (fun _ => t.band_null a z _)
      fun v hv j => by
        change ((t.band (Y.cell j)).obj v).val.tag ∈ Q
        rw [t.band_tag]; exact f _ (k j) _ hv
  let iso := (mapIso (Classical.choice t.base)).app Y
  exact w.pre iso.inv (by infer_instance)



lemma reach (a : c.Stable) (w : Voyage.Escorts e h t c.invites P Q)
    (X : c.test.Tw.Obj) (k : Cover X (tags P)) : c.test.Reach X (tags Q) := by
  induction w generalizing X with
  | done g => exact .refl (fun i => g (k i))
  | step w _ ih => exact (reach_step b a w X k).trans ih

theorem resolves (a : c.Rising) : c.test.Resolves := by
  obtain ⟨h,t,r⟩ := a
  rintro p ⟨z,u⟩
  rw [Test.resolvesOn_iff]
  intro X
  have w := r.climbs (Set.range (fun i => (X.cell i).val.tag))
    (Set.finite_range _) (by
      rintro _ ⟨i,rfl⟩
      exact (parcel (X.cell i)).approaches.supports) z
  exact (reach b r.toStable w X (fun i => ⟨_,rfl⟩)).trans
    fun _ k => .refl (fun i => u _ (k i).2)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
