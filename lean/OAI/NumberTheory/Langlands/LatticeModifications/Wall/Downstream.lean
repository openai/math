module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course

/-!
Local course assembly
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z U V : Space k} {f : Y ⟶ X}

section
omit [ChowBM k] [Biv (Space k)]
lemma Breeze.of_cover (h : ∀ x : X.Pt, ∃ Z, ∃ i : Z ⟶ Y, Breeze (i ≫ f) ∧
      ptMap f ⁻¹' {x} ⊆ Set.range (ptMap i)) : Breeze f where
  isOpenMap s hs := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨_,i,b,r⟩ := h (ptMap f y)
    refine ⟨_,?_,b.isOpenMap _ (hs.preimage (continuous_ptMap i)),?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,hz,(ptMap_comp ..).symm⟩
    · obtain ⟨z,rfl⟩ := r (show y ∈ _ from rfl)
      exact ⟨_,hy,ptMap_comp ..⟩
  fiber x := by
    obtain ⟨_,i,b,r⟩ := h x
    rw [← Set.image_preimage_eq_of_subset r,
      ← Set.preimage_comp, ← show ptMap (i ≫ f) = ptMap f ∘ ptMap i from funext (ptMap_comp i f)]
    exact (b.fiber x).image _ (continuous_ptMap _).continuousOn
end

def Currents (α : Op f) (d : ℤ) : Prop :=
  ∀ x : X.Pt, ∃ (U V : Space k) (u : U ⟶ X) (v : V ⟶ Y) (g : V ⟶ U)
    (s : IsPullback v g f u), OpenImm u ∧ x ∈ Set.range (ptMap u) ∧ Course (α.base s) d

namespace Currents

open Langlands

variable {α : Op f} {d : ℤ} (h : Currents α d)
include h

lemma base {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U} (s : IsPullback v g f u) :
    Currents (α.base s) d := by
  intro z
  obtain ⟨_,_,u',v',g',t,o,e,c⟩ := h (ptMap u z)
  obtain ⟨_,a,b,r⟩ := obtain_pb u u'
  obtain ⟨_,k,l,q⟩ := obtain_pb g a
  refine ⟨_,_,_,_,_,q,o.base r.flip,by rw [r.range_ptMap]; exact e,?_⟩
  obtain ⟨k',v1,v2⟩ := t.exists_lift (k ≫ v) (l ≫ b) (by
    rw [(q.paste_horiz s).w,r.w,Category.assoc])
  have p : IsPullback k' l g' b :=
    .of_right (by rw [v1,← r.w]; exact q.paste_horiz s) v2 t
  have a := c.base p
  rw [Op.base_base] at a ⊢
  exact (congrArg (Course · d) (Op.base_congr α v1 r.w.symm)).mp a

lemma breeze : Breeze f := by
  apply Breeze.of_cover
  intro x
  obtain ⟨_,_,_,v,_,t,o,e,c⟩ := h x
  refine ⟨_,v,?_,?_⟩
  · rw [t.w]
    exact c.breeze.comp (.of_openImm o)
  · rw [t.range_ptMap]
    exact Set.preimage_mono (Set.singleton_subset_iff.mpr e)

variable [Orientation k] [FlatCyclesAPI k] [ChartDimAPI k] [ChartChow k] [ChartChowAPI k]

lemma wet (hx : PerfectQP X) (hy : PerfectQP Y) (deg : α.HasDegree (-d)) :
    Wet α d := by
  have := hx.good
  have := hy.good
  refine Wet.of_cover deg fun y => ?_
  obtain ⟨_,_,u,v,g,t,o,e,c⟩ := h (ptMap f y)
  have p := hx.openImm o
  have := p.good
  have ov := o.base t.flip
  have := (hy.openImm ov).good
  refine ⟨_,inferInstance,v,_,_,by rw [t.range_ptMap]; exact e, .flat ov.bsmooth.flat,?_⟩
  rw [← flatOp_base o.bsmooth.flat t.flip,
    ← Op.interchange α _ (.of_good _) o.bsmooth.rep t rfl t.w.symm, add_comm]
  apply (Wet.flat o.bsmooth.flat).comp _ t.w.symm
  simpa only [Op.base_id] using c.wet (.id_horiz _) p

lemma course (hx : PerfectQP X) (hy : PerfectQP Y) (deg : α.HasDegree (-d)) (z : ZarSurj f) :
    Course α d where
  rep := fun _ _ _ _ _ s hu => hy.pullback hu hx.charted s
  cover := z.fpqc
  degree := deg
  stays s hu := hy.charted.pullback hu hx.charted s
  gust s := (h.base s).breeze
  wet s hu := (h.base s).wet hu (hy.pullback hu hx.charted s) (deg.base s)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Currents
