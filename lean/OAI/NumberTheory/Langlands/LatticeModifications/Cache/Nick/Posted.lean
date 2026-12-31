module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! # Posted comparisons -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
open CategoryTheory DG

variable {X X' X'' Y Y' Y'' Z Z' : DGCat.{0}} {M : Type}

/-- Compare after posting both legs to a common target. -/
def Posted (a : Nick M X Y) (b : Nick M X' Y')
    (F : X ⟶ X') (L : Y ⟶ Z) (R : Y' ⟶ Z) : Prop :=
  Nonempty (a.post L.rep ≅ (b.post R.rep).pre F.rep)

attribute [local irreducible] Nick.post Nick.pre

variable {a : Nick M X Y} {b : Nick M X' Y'} {c : Nick M X'' Y''}
variable {F : X ⟶ X'} {G : X' ⟶ X''} {L : Y ⟶ Z} {R : Y' ⟶ Z} {S : Y'' ⟶ Z}

lemma posted_id {T : Y ⟶ Y'} : a.Posted b F T (𝟙 Y') ↔ a.Square b F T :=
  ⟨fun p => ⟨p.some ≪≫ preIso b.postId _⟩, fun p => ⟨p.some ≪≫ preIso b.postId.symm _⟩⟩

lemma Posted.refl (a : Nick M X Y) (L : Y ⟶ Z) : a.Posted a (𝟙 _) L L :=
  ⟨(a.post _).preId.symm⟩

lemma Posted.trans (p : a.Posted b F L R) (q : b.Posted c G R S) :
    a.Posted c (F ≫ G) L S :=
  ⟨p.some ≪≫ preIso q.some _ ≪≫ (preComp ..).symm⟩


lemma Posted.symm (p : a.Posted b F L R) [IsIso F] : b.Posted a (inv F) R L :=
  let d := b.post R.rep
  have e : d.pre (DMap.rep (inv F ≫ F)) ≅ d := by
    rw [IsIso.inv_hom_id]
    exact d.preId
  ⟨e.symm ≪≫ d.preComp F (inv F) ≪≫ preIso p.some.symm _⟩

lemma Posted.post (p : a.Posted b F L R) (T : Z ⟶ Z') :
    a.Posted b F (L ≫ T) (R ≫ T) :=
  ⟨a.postComp .. ≪≫ postIso p.some _ ≪≫ (eqToIso (pre_post ..)).symm ≪≫
    preIso (b.postComp ..).symm _⟩

lemma Square.posted {K : Y ⟶ Y'} (p : a.Square b F K) (T : Y' ⟶ Z) :
    a.Posted b F (K ≫ T) T := by
  simpa only [Category.id_comp] using (posted_id.mpr p).post T

lemma posted_iff {l : Enh Y Z} {r : Enh Y' Z}
    (h : L = DMap.mk l) (k : R = DMap.mk r) :
    a.Posted b F L R ↔ Nonempty (a.post l ≅ (b.post r).pre F.rep) := by
  subst L R
  let u := a.postChange (DMap.mkRepIso l)
  let v := preIso (b.postChange (DMap.mkRepIso r)) F.rep
  exact ⟨fun p => ⟨u.symm ≪≫ p.some ≪≫ v⟩, fun p => ⟨u ≪≫ p.some ≪≫ v.symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
