module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
public import OAI.NumberTheory.Langlands.AG.GD.Temple
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Temples seen at a cell via projectivity of its ray.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Lamp

variable {R : Roster} {S : Shape R}

-- Same argument as `Bed`, repeated for `GD` to cut imports.
open Reframe Shape in
lemma actor_cart {X Y : Space R.k} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
    {l} {P : Reframe l q} {Q : Reframe l r} {f : X ⟶ Y} (e : P.Equivariant Q f) :
    e.map.Cart := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b h h'
    have ha : Actor.lower le_rfl a.actor = Actor.lower le_rfl b.actor :=
      congrArg Reframe.Arrow.actor h
    exact Reframe.Arrow.ext h' ((Actor.lower_refl _).symm.trans (ha.trans (Actor.lower_refl _)))
  · intro A a x h
    change a.src = f.app x at h
    refine ⟨⟨x,a.actor,?_⟩, Reframe.Arrow.ext h.symm (Actor.lower_refl _), rfl⟩
    rw [← e.inputs, ← h]
    exact a.fits

lemma glint_temple [GD.TempleAPI R.k] {A : Ordnance S} (b : A.Body)
    {r : Reed S} (v : r.Valid)
    (X : A.Cell r.layer) {Z : Space R.k} {G : GD Z} {f}
    (g : GD.Map G X.farm.special.gd f)
    (t : (g.trans X.glint).Temple) : g.Temple := by
  have s : IsPullback X.M.spIncl X.M.special.map X.M.map r.layer.spIncl :=
    pb.isPullback ..
  have q : IsPullback r.layer.spIncl r.openDry (𝟙 _) (inv r.openDry ≫ r.layer.spIncl) :=
    .of_vert_isIso ⟨by rw [Category.comp_id, IsIso.hom_inv_id_assoc]⟩
  have sq := s.paste_vert q
  rw [Category.comp_id] at sq
  obtain ⟨L,hL⟩ := X.nice.ample
  exact GD.TempleAPI.projective t (b.day X).chart v.chart
    ((actor_cart X.M.special.equivariant).trans (actor_cart r.openDry_equivariant))
    (L.line.pull X.M.equivariant_spIncl.map)
    (hL.base sq) (X.nice.proper.universallyClosed.base sq)

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
