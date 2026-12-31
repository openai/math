module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Stack
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Reassembling packet contexts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}

variable (w : e.Power)

private theorem part (z : Atom B.N G) (E : AF (box R e) W.C) (d : Decoder z.g E) :
    ∃ u : ∀ x : Atom B.N G, IsoA ((w.T.right z.aux) (E (bead R e x)))
      (e.eval ((x.mul z).val R)), ∀ x y (f : Mor (bead R e x) (bead R e y)),
      (w.T.right z.aux).map (E.map f) ≫ₐ (u y).hom =
      (u x).hom ≫ₐ ((entry f).wr z).eval := by
  let r (x) := e.eval.iso (rotate R x z)
  refine ⟨fun x => ((w.T.right z.aux).iso (d.iso x)).trans
    ((w.move _ _).trans (r x).symm), fun x y f => ?_⟩
  apply (r y).hom_monic.cancel.mp
  have s : ((entry f).wr z).eval ≫ₐ (r y).hom =
      (r x).hom ≫ₐ e.active.wr (fire z.g (entry f)) z.aux :=
    rotate_fire ..
  simp only [IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, s,
    IsoA.inv_hom, Mor.seq_aid, IsoA.inv_hom_seq]
  erw [← Mor.seq_assoc, ← (w.T.right _).map_seq, d.nat,
    (w.T.right _).map_seq, Mor.seq_assoc, w.wr_eq]

  rfl

theorem bundle (p : Pkt B.N G)
    (E : p.idx → AF (box R e) W.C) (d : ∀ i, Decoder (p.term i).g (E i)) :
    Nonempty (AI
      (stack fun i => (E i).seq (w.T.right (p.term i).aux))
      (context R e p)) := by
  choose u hu using fun i => part w (p.term i) (E i) (d i)
  let s (x) := (bipro.iso (fun i => u i x)).trans (unpack R e p x).iso.symm
  have hp (x i) :
      (s x).hom ≫ₐ (unpack R e p x).proj i = bipro.proj _ i ≫ₐ (u i x).hom := by
    simp [s]
  refine (spans R e.active).extend_iso _ _ s fun x y f =>
    (unpack R e p y).ext_in fun i => ?_
  change (bipro.map (fun i => (w.T.right (p.term i).aux).map ((E i).map f)) ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc, hp, bipro.map_proj_seq, hu]
  erw [Mor.seq_assoc (s x).hom, unpack_nat, raₐ% hp]

theorem dressed (v : G) (a : B.N) (E : AF (box R e) W.C) (d : Decoder v E) :
    Nonempty (AI (E.seq (w.T.right a)) (context R e (.atom v a))) := by
  obtain ⟨u⟩ := bundle w (.atom v a) (fun _ => E) (fun _ => d)
  refine ⟨AI.trans (AI.symm ?_) u⟩
  exact {
    app := fun _ => bipro.singleton _ ()
    natural := fun f => bipro.map_proj _ _
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Console
