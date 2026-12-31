module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

/-!
# Selecting root badges

The closure of the base image of each terminal hull is again a bottom
orbit closure. Group by those closures, rather than by badges, to get a
disjoint list.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Cup Space _root_.CategoryTheory Set

private lemma eye_down {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k} {G : GD X}
    {H : GD Y} {d} {s : Set X.Pt} (e : G.Eye d s) (a : G.Bed d) (b : H.Bed d)
    {f : X ⟶ Y} {F : G.Map H f} (c : Cart F) :
    H.Eye d (closure (ptMap f '' s)) := by
  have eq : ptMap f '' s = range (ptMap ((X.red s).ι ≫ f)) := by
    simpa only [range_comp, range_red] using
      congrArg range (show ptMap f ∘ ptMap (X.red s).ι = _ from
        funext fun x => (ptMap_comp _ f x).symm)
  have r := cart_red a.charted a.fresh.toAiry e.closed e.stable
  refine ⟨isClosed_closure, ?_, ?_, (e.irred.image _ (continuous_ptMap f).continuousOn).closure⟩
  · rw [eq]
    exact (r.trans c).stable.close b.charted b.fresh.toAiry
  · rw [eq]
    exact (Slim.closure_range_image (a.charted.red e.closed.isLocallyClosed) b.charted _
      e.dim).dim_red b.charted isClosed_closure
variable {R : Roster} {S : Shape R} [ChartDimAPI R.k] [S.BedAPI]
variable {O : Layer S} [NeZero O.level] {X : Farm O}

lemma Farm.Ladder.ends_of (hx : Charted X.special.space) {r : X.Ladder}
    (e : ∀ x, r.step x = 0 →
      X.special.gd.Eye (S.overhead O.level) (X.special.gd.hull {x}))
    (canopy : ∀ t, (S.gd O.level).Eye (S.overhead O.level) t →
      ∃ b : Badge S (baseAlg R.k), b.canopy O.level = t) :
    r.Ends := by
  intro P hp
  let T (x) := closure (ptMap X.special.base '' X.special.gd.hull {x})
  let C := T '' {x ∈ P | r.step x = 0}
  have := ((hp.sep (fun x => r.step x = 0)).image T).fintype
  let i := (Fintype.equivFin C).symm
  have ey (j) : (S.gd O.level).Eye (S.overhead O.level) (i j).val := by
    obtain ⟨x,⟨_,ex⟩,eq⟩ := (i j).2
    exact eq ▸ eye_down (e x ex) (X.special.bed hx) (S.bed _) X.special.equivariant_base.actor_cart
  choose b hb using fun j => canopy _ (ey j)
  refine ⟨_,b,⟨?_,fun j => (hb j).symm ▸ (ey j).irred,
    fun j => ?_⟩,?_⟩
  · intro j k ne
    rw [hb, hb]
    refine disjoint_left.mpr fun x jx kx => ne <| i.injective <| Subtype.ext ?_
    exact (S.bed _).hit_eq (ey _) (ey _) ⟨_,jx,kx⟩
  · rw [hb]
    exact (ey j).dim
  intro z hz ez
  obtain ⟨j, hj⟩ := i.surjective ⟨_, mem_image_of_mem T (show z ∈ _ from ⟨hz,ez⟩)⟩
  refine ⟨j,?_⟩
  rw [hb,hj]
  exact fun x hx => subset_closure (mem_image_of_mem _ hx)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
