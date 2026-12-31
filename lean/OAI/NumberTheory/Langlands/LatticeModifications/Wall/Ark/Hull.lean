module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.GD.FreshHull

/-! Closed hull in the flight-space base. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set

variable {R : Roster} {S : Shape R} {l : ℕ∞}

lemma cart {X Y : Space R.k} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
    {P : Reframe l q} {Q : Reframe l r} {f : X ⟶ Y}
    (hf : P.Equivariant Q f) : hf.map.Cart := by
  apply isPullback_of_app hf.map.square_src
  · intro A a b h k
    apply Reframe.Arrow.ext k
    have e := congrArg Reframe.Arrow.actor h
    change Shape.Actor.lower hf.le a.actor = Shape.Actor.lower hf.le b.actor at e
    rwa [Shape.Actor.lower_refl, Shape.Actor.lower_refl] at e
  · intro A b x e
    have h : b.actor.Fits (q.app x) := by
      rw [← hf.inputs, ← e]
      exact b.fits
    exact ⟨⟨x,b.actor,h⟩,Reframe.Arrow.ext e.symm (Shape.Actor.lower_refl _),rfl⟩

lemma pixels {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k}
    {G : GD X} {H : GD Y} (hx : Charted X) (hy : Charted Y) (ho : IsOpenMap (ptMap H.src))
    {f : X ⟶ Y} {F : G.Map H f} (hc : F.Cart)
    (s : G.Pixel) {n} (hd : DimLE s.space n) :
    ∃ t : H.Pixel, DimLE t.space n ∧ MapsTo (ptMap f) s.set t.set := by
  let t : H.Pixel :=
    ⟨closure (ptMap f '' s.set),isClosed_closure,(hc.image s.stable).closure ho⟩
  refine ⟨t, ?_, fun _ h => subset_closure ⟨_,h,rfl⟩⟩
  have hs : Charted s.space := hx.red s.closed.isLocallyClosed
  have ht : Charted t.space := hy.red t.closed.isLocallyClosed
  have htc : ClosedImm t.inc := hy.red_closed t.closed
  obtain ⟨g,e⟩ := hs.reduced.exists_red_lift (T := t.set) (s.inc ≫ f) (by
    rintro _ ⟨x,rfl⟩; rw [ptMap_comp]
    exact subset_closure ⟨_,by rw [← s.range]; exact ⟨x,rfl⟩,rfl⟩)
  refine hs.dimLE_dense ht (f := g) ?_ hd
  let i := ptMap t.inc
  let M := closure (range (ptMap g))
  have hi : IsClosed (i '' M) := htc.universallyClosed.isClosedMap _ isClosed_closure
  have hm : t.set ⊆ i '' M := by
    refine closure_minimal ?_ hi
    rw [← s.range]
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨ptMap g x,subset_closure ⟨x,rfl⟩, by unfold i; rw [← ptMap_comp,e,ptMap_comp]⟩
  intro x
  have hx : i x ∈ t.set := by rw [← t.range]; exact ⟨x,rfl⟩
  obtain ⟨y,hy',e⟩ := hm hx
  rwa [ChartDimAPI.injective_pt (ChartDimAPI.closed_immersion htc) e.symm]

variable [ChartDimAPI R.k] {O : Layer S} [NeZero O.level] [S.OrbitLaw]

lemma pixel_bot (base : Charted (S.atlas O.level)) (ho : IsOpenMap (ptMap (S.gd O.level).src))
    (Y : Special O) (hy : Charted Y.space)
    (s : Y.gd.Pixel) (hd : DimLE s.space (S.overhead O.level - 1)) :
    s = ⊥ := by
  obtain ⟨t,ht,hi⟩ := pixels hy base ho (cart Y.equivariant_base) s hd
  apply le_bot_iff.mp
  intro x hx
  exfalso
  have h := hi hx
  rw [← t.range] at h
  obtain ⟨z,_⟩ := h
  exact Shape.OrbitLaw.lower (X := t.space) (base.red t.closed.isLocallyClosed) (ht.mono (by omega)) ⟨z⟩
    (base.red_closed t.closed) (by rw [t.range]; exact t.stable) ht

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
