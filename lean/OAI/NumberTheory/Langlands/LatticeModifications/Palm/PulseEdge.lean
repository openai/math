module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pulses
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt

/-!
# At a pair of seed vertices the vertical arrow represents the tilt mark
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Chord PIT Collapse

section
variable {C : DGCat.{0}} {m : Mark C}

private theorem passes {A B X Y Z : C.Obj}
    {f : A ⟶ B} {g : X ⟶ Y} (i : X ≅ A) (j : Y ≅ B)
    (u : Z ≅ X) (v : Y ≅ m.obj Z)
    (c : g ≫ j.hom = i.hom ≫ f)
    (e : m.arrow Z = u.hom ≫ g ≫ v.hom) : Pulses m f := by
  refine ⟨j.symm ≪≫ v ≪≫ m.h.mapIso (u ≪≫ i), ?_⟩
  change f ≫ j.inv ≫ v.hom ≫ m.h.map (u ≪≫ i).hom = _
  rw [← cancel_epi (u ≪≫ i).hom, m.naturality, e, Iso.trans_hom u i, Category.assoc,
    ← Category.assoc i.hom, ← c, Category.assoc, j.hom_inv_id_assoc]
  simp only [Category.assoc]

variable {D : Type} [AddCommGroup D] {eff : D → Prop} {G : Graph}
    {x : (G.box (relief eff)).Rep C.Obj}

theorem pulses_tilt {r : Tilt eff} {s : Streak C} (coach : r.Guides s x) (hit : s.Hits m)
    (p : G.Obj) {a b} (e : (relief eff).edge a b)
    (h : a + r.off 1 = b) : Pulses m (x.map (.vertical p e)) := by
  suffices ∀ (y z : D) (d : (relief eff).edge y z),
      a + r.off 0 = y → a + r.off 1 = z → Pulses m (x.map (.vertical p d))
    from this _ _ e (by rw [r.zero, add_zero]) h
  rintro _ _ ⟨_⟩ rfl rfl
  obtain ⟨c⟩ := coach
  obtain ⟨u,v,t⟩ := hit (x.obj (p,a))
  exact passes (Graph.Rep.isoAt (c.app 0) (p,a)) (Graph.Rep.isoAt (c.app 1) (p,a))
    u v (c.nat Chord.all (p,a)) t

end

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
