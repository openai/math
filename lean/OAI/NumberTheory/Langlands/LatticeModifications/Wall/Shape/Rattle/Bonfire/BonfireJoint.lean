module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire

/-!
# Joint relative ampleness of the hot pigments

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle.Bonfire

private lemma product
    {k : Type} [CommRing k] {X Y : Space k} {G : GD Y}
    (π : Y ⟶ X) {ι : Type*} (f : ι → EStamp G) (I : ι → QIdeal X)
    (h : ∀ i, (f i).ideal = (I i).pull π) (S : Finset ι) :
    ∃ s : EStamp G, s.ideal = ∏ i ∈ S, (f i).ideal ∧
      s.L.cls = ∑ i ∈ S, (f i).L.cls ∧ s.ideal = (∏ i ∈ S, I i).pull π := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,QIdeal.pull_one]
    exact ⟨⟨.one _,𝟙 _⟩,QIdeal.Stamp.ideal_one,rfl,QIdeal.Stamp.ideal_one⟩
  | insert i S hi ih =>
    obtain ⟨s,e,a,b⟩ := ih
    refine ⟨(f i).mul s,?_,?_,?_⟩
    · rw [EStamp.mul_ideal,e,Finset.prod_insert hi]
    · rw [EStamp.mul_L,ELine.cls_mul,a,Finset.sum_insert hi]
    · rw [EStamp.mul_ideal,h,b,Finset.prod_insert hi,QIdeal.pull_mul]

lemma joint [BlowupAPI] {R : Roster} {S : Shape R} {A : Ordnance S}
    {r : S.Rattle} {o : r.Spark A} (b : r.Bonfire o) :
    ∃ s : EStamp b.f.M.gd, s.ideal = ∏ z : r.Hot, (b.f.stamp z).ideal ∧
      s.L.cls = ∑ z, (b.f.stamp z).L.cls ∧ RelAmple b.f.M.map s.L.val := by
  obtain ⟨s,e,a,d⟩ := product b.f.M.map b.f.stamp (·.hub o) b.sound.ideal Finset.univ
  exact ⟨s,e,a,BlowupAPI.ample b.blowup s.stamp d⟩

end Shape.Rattle.Bonfire

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
