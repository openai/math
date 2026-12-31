module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
import OAI.NumberTheory.Langlands.AG.IsBlowup.Free
import OAI.NumberTheory.Langlands.AG.NormalExtension
import OAI.NumberTheory.Langlands.AG.Factor

/-! # Fusing two blowups blows up the product ideal -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

namespace Model

variable [ChartedAPI R.k] {M N Z : Model O T} {I J : QIdeal O.space}

private lemma center_retract {X : Space R.k} {m : X ⟶ O.space} (b : IsBlowup I m)
    (z : Z.Valid) (p : (I.pull Z.map).Principal) (d : Dense (I.pull Z.map).good)
    {a} (e : a ≫ Z.map = m) :
    IsBlowup I Z.map where
  domain := z.charted
  target := b.target
  fg := b.fg
  principal := p
  dense := d
  universal g t q dg := by
    obtain ⟨u,h,_⟩ := b.universal _ z.charted.blowTest p d
    have sq : u ≫ a = 𝟙 _ :=
      z.iso.lift_unique z.proper.separated z.charted.reduced z.dense
        (by rw [Category.assoc, e, h]) rfl
    obtain ⟨v,w,hv⟩ := b.universal g t q dg
    refine ⟨v ≫ a, by dsimp only; rw [Category.assoc,e,w], fun c hc => ?_⟩
    rw [← hv (c ≫ u) (by simpa only [Category.assoc,h] using hc),Category.assoc,sq]
    rfl

theorem Fused.blowup [LandAPI S] [BlowupAPI]
    (f : Fused M N Z) (z : Z.Valid) (o : PerfectQP O.space)
    (l : O.generic ⊆ I.good) (r : O.generic ⊆ J.good)
    (left : IsBlowup I M.map) (right : IsBlowup J N.map) :
    IsBlowup (I * J) Z.map := by
  obtain ⟨X,m,b⟩ := o.charted.exists_blowup (left.fg.mul right.fg)
  have := (b.proper.rep.domain o).qcSepScheme
  obtain ⟨i,j⟩ := QIdeal.principal_factor (I := I.pull m) (J := J.pull m)
    b.domain.reduced (b.fg.pull _) b.principal b.dense
  have d := b.dense_preimage z.layer.habit.dense
  obtain ⟨a,e⟩ := f.universal m b.domain d
    (left.universal m b.domain.blowTest i (by
      rw [QIdeal.good_pull]
      exact d.mono (Set.preimage_mono l))).exists
    (right.universal m b.domain.blowTest j (by
      rw [QIdeal.good_pull]
      exact d.mono (Set.preimage_mono r))).exists
  refine center_retract b z ?_ ?_ e
  · obtain ⟨u,_,hu⟩ := f.left
    obtain ⟨v,_,hv⟩ := f.right
    rw [QIdeal.pull_mul]
    apply QIdeal.Principal.mul
    · rw [← hu]; exact left.principal.pull _
    · rw [← hv]; exact right.principal.pull _
  · rw [QIdeal.good_pull, QIdeal.good_mul]
    exact z.dense.mono (Set.preimage_mono (Set.subset_inter l r))

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
