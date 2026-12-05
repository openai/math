module
public import OAI.Yamabe.Manifolds.Bundle.RadialGauge

namespace OAI

/-! Center of radial frame. -/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : Bundle E G} {A : Connection E G} {s : Set E} {c x : E} {n : ℕ∞}

/-- In the radial frame the entire potential vanishes at the center. -/
theorem SmoothConnectionOn.potentialWithin_radial_center (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s) (hc : StarConvex ℝ c s)
    (hn : 1 ≤ n) (hcs : c ∈ s) :
    P.potentialWithin (P.radial A c) A s c = 0 := by
  let L := P.potentialWithin (P.radial A c) A s c
  apply (uniqueDiffOnLeaves_selfModel.mp hs c hcs).eq
    L.hasFDerivAt.hasFDerivWithinAt
  refine (hasFDerivWithinAt_const (L c) c s).congr ?_ rfl
  intro x hx
  let δ : ℝ → E := AffineMap.lineMap c x
  have hd : Smooth 1 δ := (radial_smooth c).comp (smooth_const.prodMk smooth_id)
  have hm := radial_maps hc hx
  have h := hA.admissiblePath hs (hP.of_le le_add_self) hd.smoothOn hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hu := uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one))
  have heq := Parallel.potential h.horizontal_radial 0 h0
  rw [potentialWithin_pullWithin h0 hu hs (h.smooth_path _ h0) hm
      (((hA.smoothFrameOn_radial hs hP hc).of_le hn) _ (hm h0)), Connection.pullWithin_apply,
      diffWithin_eq_diff h0 hu (hd 0)] at heq
  have hδ : diff δ 0 1 = x - c := by
    rw [diff_selfModel]
    exact AffineMap.hasDerivAt_lineMap.deriv
  simpa [δ, hδ, sub_eq_zero] using DFunLike.congr_fun heq (1 : ℝ)

end Yamabe.Manifolds.Bundle

end

end

end OAI
