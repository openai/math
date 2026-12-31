module

import OAI.NumberTheory.Langlands.AG.Spread

public import OAI.NumberTheory.Langlands.Grove
import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Jointly lift cycles along all the projections of a lens. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space Cup

variable {k : Type} [Field k] [ChartDimAPI k]
  {X Y Z : Space k} {d : ℤ}
  {G : GD Y} {H : GD X} {I : GD Z}
  {f : X ⟶ Y} {g : Z ⟶ Y}

private lemma scope (b : G.Bed d) (hx : Cup.Stage G H f) (hd : DimLE X d)
    (hi : IrreducibleSpace X.Pt) :
    G.Eye d (Set.range (ptMap f)) := by
  have hc := hx.proper.universallyClosed.isClosedMap.isClosed_range
  refine ⟨hc,hx.stable,(Slim.range hx.charted b.charted hd _).dim_red b.charted hc,?_⟩
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (continuous_ptMap _).continuousOn

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]

private lemma lensLoad (b : G.Bed d) (hx : Cup.Stage G H f) (hd : DimLE X d)
    (hi : IrreducibleSpace X.Pt)
    {s} (h : G.Eye d s) (e : Set.range (ptMap f) = s) :
    ∃ t, PQPProper t ∧ t ≫ (Y.red s).ι = f ∧
      Function.Bijective (ECy.push (n := d) t) := by
  have ht := b.charted.red h.closed.isLocallyClosed
  have jc := b.charted.red_closed h.closed
  have ji := spread_irred jc.pt.isInducing (by rw [range_red]; exact h.irred)
  have nt : ∃ x : (Y.red s).space.Pt, HasDim x d := by
    by_contra! hn
    apply b.floor h.closed h.stable h.irred.nonempty
    apply Slim.of_dim_red b.charted h.closed
    have hm : Slim (Set.univ : Set (Y.red s).space.Pt) (d-1) :=
      .of_miss (by rw [sub_add_cancel]; exact h.dim)
        (fun x _ => by rw [sub_add_cancel]; exact hn x)
    rwa [Slim,dimSet_univ] at hm
  obtain ⟨t,eq⟩ := hx.charted.reduced.exists_red_lift f e.subset
  have hp := proper_of_factor hx.proper jc.mono eq
  have ht' : Hits t d := by
    intro y _
    obtain ⟨x,hx⟩ := e.symm.subset ((range_red s).subset (Set.mem_range_self y))
    exact ⟨x,jc.pt.injective (by rw [← ptMap_comp,eq,hx])⟩
  obtain ⟨w,hw⟩ := ECyAPI.exists_profile hx.charted hd (fun _ => 1)
  have hw' : w.Positive := fun x hx => by rw [hw x hx];norm_num
  have hv := hw'.push ht hx.charted hp h.dim hd ht'
  refine ⟨_,hp,eq,?_,?_⟩
  · obtain ⟨y,hy⟩ := nt
    intro z z' e
    obtain ⟨r,rfl,_⟩ := ECy.positive_surj hx.charted hd hw' hi z
    obtain ⟨r',rfl,_⟩ := ECy.positive_surj hx.charted hd hw' hi z'
    have a := congrArg (ECy.coeff y) e
    rw [map_smul,map_smul,map_smul,map_smul] at a
    rw [mul_right_cancel₀ (hv y hy).ne' a]
  · intro z
    obtain ⟨r,rfl,_⟩ := ECy.positive_surj ht h.dim hv ji z
    exact ⟨_,(ECy.push t).map_smul r w⟩

lemma lensReload (b : G.Bed d)
    (hx : Cup.Stage G H f) (hd : DimLE X d) (hi : IrreducibleSpace X.Pt)
    (hz : Cup.Stage G I g) (hu : DimLE Z d) (hv : IrreducibleSpace Z.Pt)
    (hne : (Set.range (ptMap g) ∩ Set.range (ptMap f)).Nonempty)
    (c : ECy X d) :
    ∃ w, ∀ p : Z ⟶ X, PQPProper p → p ≫ f = g → ECy.push p w = c := by
  have h := scope b hx hd hi
  obtain ⟨t,hp,ht,hb⟩ := lensLoad b hx hd hi h rfl
  obtain ⟨u,_,eq,hb'⟩ := lensLoad b hz hu hv h (b.hit_eq (scope b hz hu hv) h hne)
  obtain ⟨w,hw⟩ := hb'.2 (ECy.push t c)
  have := (b.charted.red_closed h.closed).mono
  refine ⟨w,fun p hpr e => hb.1 ?_⟩
  have ep : p ≫ t = u :=
    (cancel_mono (Y.red (Set.range (ptMap f))).ι).mp
      (by rw [Category.assoc,ht,e,eq])
  rw [← ECy.push_comp hpr hp,ep,hw]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
