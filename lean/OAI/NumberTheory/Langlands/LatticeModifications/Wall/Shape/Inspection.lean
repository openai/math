module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ticket

/-!
# Inspectors exist after a faithfully flat cover
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Shape _root_.CategoryTheory

namespace Shape

variable {R : Roster} (S : Shape R) {A B : R.Alg}

def WithCover (P : ∀ (B : R.Alg) [PerfectRing B R.p], (A ⟶ B) → Prop) : Prop :=
  ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
    φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧ P B φ

lemma cover_many [PerfectRing A R.p]
    (P : ∀ (B : R.Alg) [PerfectRing B R.p], (A ⟶ B) → R.I → Prop)
    (map : ∀ {B C : R.Alg} [PerfectRing B R.p] [PerfectRing C R.p] (φ : A ⟶ B) (g : B ⟶ C) i,
      P B φ i → P C (φ ≫ g) i)
    (cov : ∀ {B : R.Alg} [PerfectRing B R.p] (φ : A ⟶ B) i,
      WithCover (fun _ _ g => P _ (φ ≫ g) i)) :
    WithCover (fun _ _ φ => ∀ i, P _ φ i) := by
  classical
  have (s : Finset R.I) : WithCover (fun _ _ φ => ∀ i ∈ s, P _ φ i) := by
    induction s using Finset.induction with
    | empty => exact ⟨_,inferInstance,𝟙 _,.id _,fun q => ⟨q,primeMap_id q⟩,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨B,_,φ,hφ,hφ',ps⟩ := ih
      obtain ⟨C,_,g,hg,hg',pi⟩ := cov φ i
      refine ⟨C,inferInstance,φ ≫ g,hφ.comp hg, ?_, ?_⟩
      · exact hφ'.comp hg'
      · intro j hj
        rcases Finset.mem_insert.mp hj with e|hj
        · cases e; exact pi
        · exact map φ g _ (ps j hj)
  simpa using this Finset.univ


private theorem gather [LocalMarkerAPI R.p R.k R.n R.E] [PerfectRing A R.p]
    (x : S.atlas ⊤ A) :
    WithCover (fun _ _ φ => ∀ i, Nonempty (Marker (S.fileSlot ((S.atlas ⊤).map φ x) i))) := by
  apply cover_many
  · rintro B C _ _ φ g i ⟨m⟩
    rw [Space.map_comp,fileSlot,Hom.naturality]
    refine ⟨{ pick := fun f h => m.pick (g ≫ f) (by rwa [Space.map_comp])
              atlas_pick := ?_
              map_pick := ?_ }⟩
    · intro _ _ f h
      rw [Marker.atlas_pick, Space.map_comp]
    · intro _ _ _ _ f f' h h'
      exact (m.map_pick _ f' _ (by rw [Category.assoc, Space.map_comp]; exact h')).trans
        (by congr 1)
  · intro B _ φ i
    obtain ⟨C,g,_,hg,hg',m⟩ := LocalMarkerAPI.choose (S.fileSlot ((S.atlas ⊤).map φ x) i)
    exact ⟨C,inferInstance,g,hg,hg',by dsimp only; rw [Space.map_comp,fileSlot,Hom.naturality]; exact m⟩

lemma basic_of_markable [PerfectRing A R.p] (x : S.atlas ⊤ A) (i)
    (h : S.Markable x i) (q) :
    point (S.fileSlot x i) q ∈ uAtlas.basic _ _ _ _ _ := by
  obtain ⟨g,h⟩ := h
  exact ⟨point h.ticket q,by simp [h.atlas_ticket]⟩

private theorem inspector_of_marker (x : S.atlas ⊤ A)
    (m : ∀ i, Marker (S.fileSlot x i)) : ∃ z : Inspector S A, z.x = x := by
  have bas {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) (i)
      (h : S.Markable ((S.atlas ⊤).map f x) i) (q) :
      point ((uAtlas ..).map f (S.fileSlot x i)) q ∈ uAtlas.basic _ _ _ _ _ := by
    rw [fileSlot, ← Hom.naturality]
    exact S.basic_of_markable _ i h q
  choose g hg eq using fun {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) i
      (h : S.Markable ((S.atlas ⊤).map f x) i) =>
    S.exists_ticket ((S.atlas ⊤).map f x) i ((m i).pick f (bas f i h))
      (by rw [Marker.atlas_pick]; exact (Hom.naturality ..).symm)
  refine ⟨⟨x,g,hg,?_⟩,rfl⟩
  intro B C _ _ f f' f'' e i h h'
  subst f''
  apply S.g_of_ticket_eq (h := (hg f i h).map f') (h' := hg _ _ h')
  rw [← (hg f i h).map_ticket, eq, eq]
  exact (m i).map_pick ..

lemma inspect [LocalMarkerAPI R.p R.k R.n R.E] [PerfectRing A R.p] (x : S.atlas ⊤ A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧
      ∃ z : Inspector S B, z.x = (S.atlas ⊤).map φ x := by
  obtain ⟨B,_,φ,h,h',m⟩ := S.gather x
  exact ⟨B,inferInstance,φ,h,h',S.inspector_of_marker _ (fun i => (m i).some)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
