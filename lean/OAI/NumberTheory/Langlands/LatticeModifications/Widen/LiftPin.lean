module

public import OAI.NumberTheory.Langlands.LatticeModifications.Widen.Mate
import OAI.NumberTheory.Langlands.CuffHeart
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Pin lifting along displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Widen

open CategoryTheory DG TriCat Graph

variable {G : Graph} {C D : DGCat.{0}} [Stable C] [Stable D]
    {X Y : G.Rep C.Obj} {F : C ⟶ D}

/-- Pinned, with companions from graph loops too. -/
def TwinPin (q : X ⟶ Y) : Prop :=
  ∀ i, ∃ e d : G.edge i i,
    CuffPair (C := C.triCat) (X.map e) (q.app i) (X.map d)

lemma TwinPin.pinned {q : X ⟶ Y} (h : TwinPin q) : Pinned q := by
  intro i
  obtain ⟨_, _, k⟩ := h i
  exact ⟨_, k.cuff⟩

lemma lift_pin
    (m : Jointly X fun P => ∃ Q s, F.Shows P Q s)
    {W : G.Rep D.Obj} {q' : X.post F.h ⟶ W} (k : TwinPin q') :
    ∃ (Y : G.Rep C.Obj) (q : X ⟶ Y), Pinned q ∧ Nonempty (Y.post F.h ≅ W) := by
  choose p d hd using k
  have vertex i : ∃ (A : C.Obj) (q : X.obj i ⟶ A) (e : F.obj A ≅ W.obj i),
      Cuff (C := C.triCat) (X.map (p i)) q ∧ F.h.map q ≫ e.hom = q'.app i := by
    obtain ⟨_, _, hi, _, _, _, hf⟩ := m i i
    obtain ⟨A, q, e, h, he⟩ := hf.display'.lift_cuffPair hi
      (p := X.map (p i)) (d := X.map (d i)) (hd i)
    exact ⟨A, q, e, h.cuff, he⟩
  choose A q e h he using vertex

  have nat {i j} (f : G.edge i j) :
      F.h.map (X.map f ≫ q j) ≫ (e j).hom =
        F.h.map (q i) ≫ (e i).hom ≫ W.map f := by
    rw [← Category.assoc (F.h.map (q i)), F.h.map_comp, Category.assoc, he, he]
    exact q'.naturality f

  have arrow (i j) (f : G.edge i j) :
      ∃ g : A i ⟶ A j, X.map f ≫ q j = q i ≫ g ∧
        F.h.map g ≫ (e j).hom = (e i).hom ≫ W.map f := by
    obtain ⟨_, _, hi, hj, _, _, hf⟩ := m i j
    have ly := (h j).chain.low hj.2
    have zero : X.map (p i) ≫ X.map f ≫ q j = 0 := by
      apply hf.display'.short_zero hi.1 ly
      rw [← cancel_mono (e j).hom, F.h.map_comp, Category.assoc, nat,
        ← Category.assoc, ← F.h.map_comp, (h i).pq, F.exact.map_zero]
      simp
    obtain ⟨g, hg⟩ := (h i).desc hi.1 ly zero
    refine ⟨g, hg.symm, ?_⟩
    apply ((h i).chain.map F.exact).cancel (hf.high hi.1)
      ((hd j).chain.low (hf.low hj.2))
    rw [← Category.assoc, ← F.h.map_comp, hg, nat]

  choose g hg hg' using arrow
  exact ⟨⟨A, fun f => g _ _ f⟩, ⟨q, fun f => hg _ _ f⟩, fun i => ⟨_, h i⟩,
    ⟨Rep.isoMk e fun f => hg' _ _ f⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Widen
