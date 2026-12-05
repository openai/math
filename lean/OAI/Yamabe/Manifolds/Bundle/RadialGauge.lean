module

public import OAI.Yamabe.Manifolds.Bundle.TransportDependence
public import Mathlib.Analysis.Convex.Star
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
# The radial (synchronous) frame
-/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : Bundle E G} {A : Connection E G} {s : Set E} {c x : E} {n : ℕ∞}

theorem radial_self (A : Connection E G) (h : P.frame c c = 1) :
    P.radial A c c = 1 := by
  unfold radial
  rw [show (AffineMap.lineMap c c : ℝ → E) = fun _ => c by
        ext; simp []]
  exact parallelTransportAlong_const c h A 0 1

theorem radial_maps (hc : StarConvex ℝ c s) (hx : x ∈ s) :
    MapsTo (AffineMap.lineMap c x) (Icc (0 : ℝ) 1) s := by
  intro t ht
  rw [AffineMap.lineMap_apply_module]
  exact hc hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

theorem radial_smooth (c : E) :
    Smooth n (fun z : E × ℝ => AffineMap.lineMap c z.1 z.2) := by
  simp only [AffineMap.lineMap_apply_module]
  exact ((smooth_const.sub smooth_snd).smul smooth_const).add (smooth_snd.smul smooth_fst)

/-- If the start is fixed, regularity of transport is also expressed
as regularity of a frame on the endpoint pullback. -/
theorem SmoothBundleMapOn.smoothFrameOn_fixed
    {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
    {P : Bundle X G} {Q : Bundle T G} {start : T → X} {c : X} {f : T → G} {S : Set T}
    (hf : (P.pull start).SmoothBundleMapOn Q n f S) (he : ∀ t ∈ S, start t = c) :
    Q.SmoothFrameOn n f S := by
  have h₀ : (P.pull start).SmoothFrameOn n (fun _ => (1 : G)) S := by
    intro t ht
    exact (smoothWithin_const (y := (P.frame c c)⁻¹ * 1)).congr
      (fun y hy => by simp [he t ht, he y hy]) (by simp [he t ht])
  simpa only [mul_one] using hf.act h₀

theorem SmoothConnectionOn.smoothFrameOn_radial (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s) (hc : StarConvex ℝ c s) :
    P.SmoothFrameOn n (P.radial A c) s := by
  have h := hA.smoothBundleMapOn_parallelTransport (S := s) (γ := fun x => AffineMap.lineMap c x) hs hP
    (radial_smooth c).smoothOn (fun _ h => radial_maps hc h.1 h.2)
  have hf := h.smoothFrameOn_fixed (c := c) (fun x _ => by simp)
  simp only [AffineMap.lineMap_apply_one] at hf
  exact hf

theorem AdmissiblePath.radial_lineMap
    (h : P.AdmissiblePath A (AffineMap.lineMap c x) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.radial A c (AffineMap.lineMap c x t) =
      P.parallelTransportAlong A (AffineMap.lineMap c x) 0 t := by
  let r := fun a => a * t
  unfold radial
  rw [show (AffineMap.lineMap c (AffineMap.lineMap c x t) : ℝ → E) =
      (AffineMap.lineMap c x) ∘ r from funext fun _ => AffineMap.lineMap_lineMap_right ..,
      h.parallelTransport_comp (convex_Icc ..)]
  · simp [r]
  · exact smoothOn_id.mul smoothOn_const
  · exact fun _ ha => ⟨mul_nonneg ha.1 ht.1,
      (mul_le_of_le_one_right ha.1 ht.2).trans ha.2⟩

theorem AdmissiblePath.horizontal_radial
    (h : P.AdmissiblePath A (AffineMap.lineMap c x) (Icc 0 1)) :
    P.Horizontal A (AffineMap.lineMap c x)
      (P.radial A c ∘ AffineMap.lineMap c x) (Icc 0 1) :=
  Parallel.congr
    (h.horizontal (convex_Icc ..) (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc zero_lt_one))
      (left_mem_Icc.mpr zero_le_one))
    (fun _ ht => h.radial_lineMap ht) (fun _ _ => rfl)

theorem SmoothConnectionOn.potentialWithin_radial (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s) (hc : StarConvex ℝ c s)
    (hn : 1 ≤ n) (hx : x ∈ s) :
    P.potentialWithin (P.radial A c) A s x (x - c) = 0 := by
  let δ : ℝ → E := AffineMap.lineMap c x
  have hd : Smooth 1 δ := (radial_smooth c).comp (smooth_const.prodMk smooth_id)
  have hm := radial_maps hc hx
  have h := hA.admissiblePath hs (hP.of_le le_add_self) hd.smoothOn hm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hu := uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one))
  have heq := Parallel.potential h.horizontal_radial 1 h1
  rw [potentialWithin_pullWithin h1 hu hs (h.smooth_path _ h1) hm
      (((hA.smoothFrameOn_radial hs hP hc).of_le hn) _ (hm h1)), Connection.pullWithin_apply,
      diffWithin_eq_diff h1 hu (hd 1)] at heq
  have e := DFunLike.congr_fun heq (1 : ℝ)
  have hδ : diff δ 1 1 = x - c := by
    rw [diff_selfModel]
    exact (AffineMap.hasDerivAt_lineMap (a := c) (b := x) (x := (1 : ℝ))).deriv
  change P.potentialWithin (P.radial A c) A s (δ 1) (diff δ 1 1) = 0 at e
  rwa [hδ, show δ 1 = x by simp [δ]] at e

end Yamabe.Manifolds.Bundle

end

end

end OAI
