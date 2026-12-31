module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire

/-! Bonfire applicability, including joint tightness. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire
open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
    {o : r.Spark A} (b : r.Bonfire o)

lemma ship : b.f.Ship := by
  intro z
  change (b.coal z).u.Vertical _
  exact (b.coal z).ink_u ▸ (b.coal z).vertical _

lemma speed [BlowupAPI] : b.f.Speed := by
  classical
  have partialSpeed (s : Finset r.Hot) :
      ∃ e : EStamp b.f.M.gd, e.L.cls = (∑ z ∈ s, (b.f.stamp z).L.cls) ∧
        e.ideal = (∏ z ∈ s, z.hub o).pull b.f.M.map := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.prod_empty]
      exact ⟨⟨.one _, 𝟙 _⟩,rfl,QIdeal.Stamp.ideal_one⟩
    | @insert z _ hz ih =>
      rw [Finset.sum_insert hz, Finset.prod_insert hz]
      obtain ⟨e,c,i⟩ := ih
      refine ⟨(b.f.stamp z).mul e, by rw [EStamp.mul_L, ELine.cls_mul, c], ?_⟩
      rw [EStamp.mul_ideal, i, QIdeal.pull_mul]
      exact congrArg (· * _) (b.sound.ideal z)
  obtain ⟨e,c,i⟩ := partialSpeed Finset.univ
  exact ⟨_,_,c,b.blowup.ample e.stamp i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire
