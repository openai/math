module

public import OAI.Yamabe.Cohomology.ConvexCohomology
import OAI.Yamabe.Cohomology.CompactSupports

namespace OAI

/-!
# Compactly supported computation on convex charts
-/

noncomputable section

public section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Topology Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a chart whose image is convex, every compactly supported cocycle
represents a unique multiple of the Thom class of a point. -/
theorem thom_unique_pull (o : LinearOrientation E) (i : C(X,E)) (hi : IsOpenEmbedding i)
    (hc : Convex ℝ (range i)) (x : X)
    (a : cochainComplex X) (hk : IsCompact (supp a)) (hd : (cochainComplex X).d a = 0) :
    ∃! q : ℚ, ∃ b : cochainComplex X, IsCompact (supp b) ∧
      (cochainComplex X).d b = a - q • cochainComplex.pull i (thom o (i x)) := by
  have hk' := compactSupport.closed hk i
  obtain ⟨q,⟨b,bk,bs,db⟩,hun⟩ :=
    thom_unique o (i x) hi.isOpen_range hc (mem_range_self _) (cochainComplex.push i a)
      (compactSupport.push hk hi) (cochainComplex.supp_push_subset ..) (by rw [cochainComplex.d_push hi hk', hd, map_zero])
  refine ⟨q, ⟨cochainComplex.pull i b, compactSupport.pull_open bk hi bs, ?_⟩, ?_⟩
  · rw [cochainComplex.d_pull, db, map_sub, map_smul, cochainComplex.pull_push hi hk']
  · rintro q' ⟨c,ck,dc⟩
    refine hun q' ⟨cochainComplex.push i c, compactSupport.push ck hi, cochainComplex.supp_push_subset .., ?_⟩
    rw [cochainComplex.d_push hi (compactSupport.closed ck i), dc, map_sub, map_smul, cochainComplex.push_pull hi]
    exact (supp_thom ..).trans (singleton_subset_iff.mpr (mem_range_self _))

theorem thom_move_pull (o : LinearOrientation E) (i : C(X,E)) (hi : IsOpenEmbedding i)
    (hc : Convex ℝ (range i)) (x y : X) :
    ∃ b : cochainComplex X, IsCompact (supp b) ∧
      (cochainComplex X).d b = cochainComplex.pull i (thom o (i x)) - cochainComplex.pull i (thom o (i y)) := by
  obtain ⟨b,bs,db⟩ := thom_move o (i x) (i y)
  have hk : IsCompact (segment ℝ (i x) (i y)) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have bk : compactSupport b := compactSupport.of_subset hk bs
  exact ⟨cochainComplex.pull i b,
    bk.pull_open hi (bs.trans (hc.segment_subset (mem_range_self _) (mem_range_self _))),
    by rw [cochainComplex.d_pull, db, map_sub]⟩

end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
