module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Audit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Stability, basics and audit for a course on restricted rations
of cubes. Only requires sailing criteria.
-/

open Program

variable {h : Heading D ι} {t : Stamp M} {r : Reader M D}

lemma escorts_mono {p q : Launch M D → Prop} {P Q}
    (m : ∀ l : Launch M D, l.Local e → p l → q l)
    (x : Voyage.Escorts e h t p P Q) : Voyage.Escorts e h t q P Q := by
  induction x with
  | done d => exact .done d
  | step s _ ih =>
    refine .step ?_ ih
    intro _ a _ b
    obtain ⟨l,u,v,z⟩ := s _ a _ b
    exact ⟨l,u,m l u v,z⟩

theorem audited_sailing (b : e.Basic) (v : r.Sailing e h t) :
    ∃ c : Course e, c.Basics True ∧ Audit c h t r := by
  let w : Permit e h t r := ⟨b,v.via⟩
  let c : Course e := ⟨fun X => e.program.Tile X ∧ ∀ g : e.program.Runs X, w.Clears g.cube⟩
  have s : c.Stable :=
    ⟨fun _ => And.left,fun _ _ d g u _ => ⟨.wl g u d.1,(d.2 g).wl g u⟩⟩
  refine ⟨c,⟨s,?_,?_⟩,⟨s,v.fine,?_⟩,w,fun g d => d.2 g⟩

  · intro X z g
    refine ⟨(Course.basics_full True).zero X z g,fun _ x d => ac_zero fun i => ?_⟩
    rw [show i = ⊥ by funext j; exact Fin.elim0 j, IsZero.iff_id_eq_zero]
    exact v.rank_zero _ _ (g.ok ⊥) z x.at_stamp x.ok (d ⊥).1 (d ⊥).2
  · exact fun a k z g => ⟨k.tile,fun _ => (w.clears_iff g).mpr
      fun _ => v.pulse a _ k (z trivial)⟩
  · exact fun P f g x => escorts_mono
      (fun _ u k => ⟨invited b u,fun _ => clears_pivot b u w k⟩)
      (v.climbs P f g x)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
