module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Spar

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
The near edge recovers the original relief.
-/

open Program

namespace Spar

variable {p : e.Packet} {l : Launch M D} {d : D}
   (s : Spar p l d) (u : Bridge e.region (s.L.obj ⊥) e.unit)

def stem : MX M p.val.box (p.val.box.mul (s.L.obj ⊥).val.box) :=
  ((Rib.right _).inv.seq (u.g.wl _)).seq (.id _ _)

lemma stem_iso (b) :
    let f := stem s u
    let x := turn p d b
    let y := s.box.obj (front b ⊥)
    e.program.Go false x.val y.val f ∧ IsIso (e.program.arrow x y f) := by
  let x := turn p d b
  let a := sym (Edict.unit_compatible x)
  have r := (Loom.right s.basic.good x.val).2
  have g := Program.Go.wl e.unit.ok (s.L.obj ⊥).ok x.ok u.go'
  have k := Program.Go.seq (pair a).ok r g
  refine ⟨.seq (pair (s.ready b ⊥)).ok k (s.equal_go b ⊥),?_⟩
  change IsIso (e.program.arrow x (s.box.obj (front b ⊥))
    (((Rib.right x.val.box).inv.seq (u.g.wl x.val.box)).seq
      (MX.id M (pair (s.ready b ⊥)).val.box)))
  rw [← e.program.arrow_comp (p := x) (r := s.box.obj (front b ⊥))
      (q := pair (s.ready b ⊥)) k (s.equal_go b ⊥),
    ← e.program.arrow_comp (p := x) (q := pair a) (r := pair (s.ready b ⊥)) r g,← whisk_arrow a (s.ready b ⊥) u.go']

  change IsIso (((Edict.right s.basic x).inv ≫
    (whiskIso a (s.ready b ⊥) u.iso.symm).hom) ≫ (s.align b ⊥).hom)
  infer_instance

include s
lemma over_same : (((l.band d).map over).wl p.val.box).Same e.st.U (MX.id _ _) := by
  have h := ((launch_runs s.basic s.lic).comm.id ⊥).wl p.val.box
  rw [MX.wl_id] at h; exact h


abbrev arrow (p : e.Packet) (d : D) :=
  e.program.arrow p (tilt p (-d)) (MX.id _ _)

lemma edge_sq :
    ∃ (a : p ≅ s.box.obj (front false ⊥))
      (j : tilt p (-d) ≅ s.box.obj (front true ⊥)),
      arrow p d ≫ j.hom = a.hom ≫ s.box.map (Cube.hom over) := by
  obtain ⟨v⟩ := pedestal s.basic s.lic (.of_forall fun _ => le_rfl) s.basic.bank
  let h (b) := e.program.arrow (turn p d b) (s.box.obj (front b ⊥)) (stem s v)
  have iso (b) : IsIso (h b) := (s.stem_iso v b).2
  let m (b) := @asIso _ _ _ _ (h b) (iso b)
  refine ⟨m false,m true,?_⟩
  rw [s.box_map, e.program.arrow_congr (s.box.obj (front false ⊥))
    (s.box.obj (front true ⊥)) s.over_same]
  exact Program.arrow_square (relax s.basic s.eff p)
    ((s.box_go over).congr s.over_same)
    (s.stem_iso v false).1 (s.stem_iso v true).1 (same_sq (stem s v)).symm

lemma tipped [RoofLaw] {Y g} (w : e.program.test.T.triCat.tri
    (e.program.test.gen.map (arrow p d)) (g : _ ⟶ Y)) :
    Nonempty (Y ≅ e.program.test.q.ob (rest s.box)) := by
  obtain ⟨a,j,t⟩ := s.edge_sq
  refine suffix_iso _ _ s.null w
    ⟨e.program.test.gen.mapIso a,e.program.test.gen.mapIso j,?_⟩
  rw [Functor.mapIso_hom,Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp,t]

end Spar

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
