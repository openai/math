module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
Descending a closed piece along a Course.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open Langlands.AG Space


open CategoryTheory.Limits

/-- Pullback via point containment. -/
lemma cirrus {k : Type} [CommRing k] {X G T U : Space k}
    {r : G ⟶ T} {f : X ⟶ T} {a : U ⟶ G} (b : U ⟶ X) (w : a ≫ r = b ≫ f)
    (ha : ClosedImm a) (hf : ClosedImm f)
    (rg : ptMap r ⁻¹' Set.range (ptMap f) ⊆ Set.range (ptMap a))
    (red : Reduced (pb r f)) :
    IsPullback a b r f := by
  obtain ⟨j,ej⟩ := ha.exists_lift red (pb.fst r f) (by rw [(pb.isPullback ..).range_ptMap]; exact rg)
  have := hf.mono
  have := ha.mono
  have ej' : j ≫ b = pb.snd .. := by
    rw [← cancel_mono f,Category.assoc,← w,← Category.assoc,ej,(pb.isPullback ..).w]
  exact .mk' w (fun _ _ _ h _ => (cancel_mono a).mp h)
    (fun _ g h e => ⟨pb.lift g h e ≫ j, by rw [Category.assoc,ej,pb.lift_fst],
      by rw [Category.assoc,ej',pb.lift_snd]⟩)

namespace Course
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChartDimAPI k]
    {G T U : Space k} {r : G ⟶ T} {α : Op r} {d : ℤ}

/-- Saturated range descends. -/
lemma descends (c : Course α d) (ht : Charted T) (hu : Charted U)
    {a : U ⟶ G} (ha : ClosedImm a)
    (sat : ptMap r ⁻¹' Set.range (ptMap (a ≫ r)) ⊆ Set.range (ptMap a)) :
    ∃ (X : Space k) (f : X ⟶ T) (b : U ⟶ X),
      Charted X ∧ ClosedImm f ∧ IsPullback a b r f := by
  let s := Set.range (ptMap (a ≫ r))
  have hs : IsClosed s := by
    refine (c.breeze.isOpenMap.isQuotientMap (continuous_ptMap _) c.surj).isClosed_preimage.mp ?_
    have w : ptMap r ⁻¹' s = Set.range (ptMap a) := sat.antisymm (by
      rintro _ ⟨x,rfl⟩
      exact ⟨x,ptMap_comp ..⟩)
    rw [w]
    exact ha.finiteMap.universallyClosed.isClosedMap.isClosed_range
  have hd := ht.red hs.isLocallyClosed
  have hf := ht.red_closed hs
  obtain ⟨b,e⟩ := hu.reduced.exists_red_lift (a ≫ r) (Set.Subset.refl s)

  exact ⟨_,_,b,hd,hf,cirrus b e.symm ha hf (by rw [range_red]; exact sat)
    (c.stays (pb.isPullback ..) hd).reduced⟩

end Course

lemma saturated_of_ride {k : Type} [CommRing k] {G T U : Space k} {r : G ⟶ T}
    {a : U ⟶ G}
    (ride : ∀ (W : Space k) (u : W ⟶ U) (v : W ⟶ G), u ≫ a ≫ r = v ≫ r →
      Set.range (ptMap v) ⊆ Set.range (ptMap a)) :
    ptMap r ⁻¹' Set.range (ptMap (a ≫ r)) ⊆ Set.range (ptMap a) := by
  rw [← (pb.isPullback ..).range_ptMap]
  exact ride _ _ _ (pb.isPullback ..).w.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
