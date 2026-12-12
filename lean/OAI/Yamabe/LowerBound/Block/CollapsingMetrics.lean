module

public import OAI.Yamabe.LowerBound.Block.ProductRegion
public import OAI.Yamabe.LowerBound.ArcBand
public import OAI.Yamabe.LowerBound.CornerCollapse
public import OAI.Yamabe.Surgery.CornerFrames
import OAI.Yamabe.LowerBound.Block.ChartStability
import OAI.Yamabe.LowerBound.Block.QuotientCharts
import OAI.Yamabe.LowerBound.Block.ProductCometric
import OAI.Yamabe.LowerBound.Block.Descent
import OAI.Yamabe.LowerBound.CornerProjection
import OAI.Yamabe.MetricCollapse.VerticalCoordinates
import OAI.Yamabe.MetricCollapse.LocalDecomposition
import OAI.Yamabe.Surgery.CornerCoord.Box
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Tactic.Linarith

/-!
Choose common collar and depth parameters to construct a collapsing block metric suitable for
both surgeries.
-/

namespace OAI

namespace Yamabe.LowerBound.Block

open Set Filter Topology Manifolds Surgery MetricCollapse BlockPoint
open scoped Yamabe.NormedInstances

variable {ρ d : ℝ} {x : CornerCoordinates} {V : Submodule ℝ CornerCoordinates}

/-! ## Uniformity on the whole manifold -/

theorem hasAdaptedChart_interior {y : BlockPoint} (hy : y ∈ interior core) :
    HasAdaptedChart ρ 0 (blockMap y) := by
  -- Both boundary coordinates are positive; arbitrary charts are fine.
  have chart (z : Pants) : ∃ (f : ℝ × ℝ → Pants), ∃ i, f i = z ∧ LocalDiffeomorphismAt ⊤ f i := by
    obtain ⟨w, hw, he⟩ := Pants.mem_panel_pick z
    exact ⟨_, _, he, Pants.localDiffeomorphismAt_panel _ hw⟩
  obtain ⟨b, u, v⟩ := y
  obtain ⟨f, i, rfl, hf⟩ := chart u
  obtain ⟨g, j, rfl, hg⟩ := chart v
  let p := BlockPoint.mk b ∘ Prod.map f g
  change p (i, j) ∈ interior core at hy
  have hd : 3 * 0 < depth (p (i, j)) := by rw [mul_zero, depth_pos]; exact hy
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hd
  have hp : AdaptedChart ρ 0 (Submodule.prod ⊥ ⊥) p (i, j) :=
    .prod _ (.chart hf (.inl hd₁)) (.chart hg (.inl hd₂))
  exact ⟨blockMap ∘ p, _, (i, j),
    ⟨(localDiffeomorphismAt_blockMap (interior_subset hy)).comp hp.localDiffeomorphismAt,
      fun z hz he => ⟨p, hp, (blockMap_interior hy hz).mp he.symm, .rfl⟩⟩, rfl⟩

theorem hasAdaptedChart_zero (hr : 0 < ρ) (z : blockManifold) : HasAdaptedChart ρ 0 z := by
  obtain ⟨y, hy, rfl⟩ := blockMap_surjective z
  rcases core_cases hy with h | ⟨e, h⟩ | ⟨e, h⟩ | ⟨s, w, h, rfl⟩
  · exact hasAdaptedChart_interior h
  · exact hasAdaptedChart_single hr (.inl h)
  · exact hasAdaptedChart_single hr (.inr h)
  · exact hasAdaptedChart_sector hr s h

-- Repackage with (d, ε) as a single parameter.
theorem HasAdaptedLifts.persist {φ : CornerCoordinates → blockManifold}
    (h : HasAdaptedLifts ρ d φ V x) :
    ∀ᶠ p in 𝓝 ((d, 0), x), HasAdaptedLifts ρ p.1.1 φ V p.2 (thickenedCore p.1.2) := by
  have t : Tendsto (fun p => (p.1.2, p.1.1, p.2)) (𝓝 ((d, 0), x)) (𝓝 ((0 : ℝ), d, x)) :=
    continuousAt_fst.snd.prodMk_nhds (continuousAt_fst.fst.prodMk_nhds continuousAt_snd)
  exact t.eventually h.extend

theorem hasAdaptedChart_all (hr : 0 < ρ) :
    ∀ᶠ q in 𝓝 (0, 0), ∀ z, HasAdaptedChart ρ q.1 z (thickenedCore q.2) := by
  suffices ∀ᶠ q in 𝓝 (0, 0), ∀ z ∈ univ, HasAdaptedChart ρ q.1 z (thickenedCore q.2) by
    simpa only [mem_univ, true_implies] using this
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro z _
  obtain ⟨φ, W, w, h, rfl⟩ := hasAdaptedChart_zero hr z
  apply (LocalDiffeomorphismAt.id.prodMap h.localDiffeomorphismAt).localHomeomorphismAt.eventually_iff.mpr
  exact h.persist.mono fun p hp => ⟨φ, W, p.2, hp, rfl⟩

/-! ## Uniformity in angular charts -/

-- HasAdaptedLifts charts remain clean after a period.
theorem HasAdaptedLifts.same_cornerProjection {φ : CornerCoord → blockManifold} {K : Set BlockPoint}
    (h : HasAdaptedLifts ρ d (φ ∘ cornerProjection) V x K) {y : CornerCoordinates} (e : cornerProjection x = cornerProjection y) :
    HasAdaptedLifts ρ d (φ ∘ cornerProjection) V y K := by
  let v := x - y
  have e' : y + v = x := by simp [v]
  have hv : cornerProjection v = 0 := by
    rw [← add_right_inj (cornerProjection y), ← cornerProjection_add, e', e, add_zero]
  let shift (w : CornerCoordinates) := w + v
  have es : shift y = x := e'
  have ev : VerticalChange V V shift y := .add_right v
  have he : φ ∘ cornerProjection = (φ ∘ cornerProjection) ∘ shift := by
    funext
    simp [shift, cornerProjection_add, hv]
  rw [← es] at h
  rw [he]
  refine ⟨h.localDiffeomorphismAt.comp ev.localDiffeomorphismAt, ?_⟩
  intro z hz ez
  obtain ⟨p, hp, hpz, hg⟩ := h.lift z hz ez
  exact ⟨p ∘ shift, hp.comp ev, hpz, hg.comp_tendsto ev.localDiffeomorphismAt.continuousAt⟩

-- Uniformity over a compact set in the wrapped coordinates.
theorem hasAdaptedLifts_all {S : Set CornerCoord} (hS : IsCompact S)
    {φ : CornerCoord → blockManifold} (h : ∀ w, cornerProjection w ∈ S → HasAdaptedLifts ρ d (φ ∘ cornerProjection) V w) :
    ∀ᶠ q in 𝓝 (d, 0), ∀ w, cornerProjection w ∈ S → HasAdaptedLifts ρ q.1 (φ ∘ cornerProjection) V w (thickenedCore q.2) := by
  suffices ∀ᶠ q in 𝓝 (d, 0), ∀ z ∈ S, ∀ w, z = cornerProjection w →
      HasAdaptedLifts ρ q.1 (φ ∘ cornerProjection) V w (thickenedCore q.2) from
    this.mono fun _ h' w hw => h' _ hw w rfl
  apply hS.eventually_forall_of_forall_eventually
  intro z hz
  obtain ⟨y, rfl⟩ := cornerProjection_surjective z
  apply (LocalDiffeomorphismAt.id.prodMap (localDiffeomorphismAt_cornerProjection y)).localHomeomorphismAt.eventually_iff.mpr
  exact (h y hz).persist.mono fun _ h' _ e => h'.same_cornerProjection e

theorem hasAdaptedLifts_near_corner (hr : 0 < ρ) :
    ∀ᶠ q in 𝓝 (0, 0), ∀ w, (cornerProjection w).OnCore →
      HasAdaptedLifts ρ q.1 (exceptionalChart ∘ cornerProjection) (angularSubspace.prod angularSubspace) w (thickenedCore q.2) :=
  hasAdaptedLifts_all CornerCoord.isCompact_onCore fun _ hw => (hasAdaptedLifts_exc hr hw).1

-- After choosing d, choose a small compact strip in the arc tube.
theorem hasAdaptedLifts_arcBand (hd : 0 < d) (hdr : 3 * d < ρ) :
    ∃ u : ℝ, 0 < u ∧ 2 * u < ArcTorus.radius / 4 ∧
      ∀ᶠ ε in 𝓝 0, ∀ w : CornerCoordinates, |w.1.1| < ArcTorus.radius / 2 → u < w.2.1 → w.2.1 < 2 * u →
        HasAdaptedLifts ρ d (ArcTorus.tube ∘ cornerProjection) (Submodule.prod ⊥ angularSubspace) w (thickenedCore ε) ∧
          NearBoundary d (ArcTorus.tube (cornerProjection w)) := by
  have hR := ArcTorus.tube_spec.pos
  obtain ⟨u, hu, hu'⟩ := exists_between
    (show (0 : ℝ) < min (d / 16) (ArcTorus.radius / 8) from
      lt_min (by linarith only [hd]) (by linarith only [hR]))
  obtain ⟨hs, hr⟩ := lt_min_iff.mp hu'
  refine ⟨u, hu, by linarith only [hr], ?_⟩
  let S : Set CornerCoord :=
    (Icc (-(ArcTorus.radius / 2)) (ArcTorus.radius / 2) ×ˢ univ) ×ˢ (Icc u (2 * u) ×ˢ univ)
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)
  have h w (hw : cornerProjection w ∈ S) :
      HasAdaptedLifts ρ d (ArcTorus.tube ∘ cornerProjection) (Submodule.prod ⊥ angularSubspace) w ∧ NearBoundary d (ArcTorus.tube (cornerProjection w)) := by
    have hpos : 0 < (cornerProjection w).2.1 := hu.trans_le hw.2.1.1
    have hz : cornerProjection w ∈ ArcTorus.zone :=
      ⟨(abs_le.mpr hw.1.1).trans_lt (by linarith only [hR]),
        (abs_of_pos hpos).trans_lt (hw.2.1.2.trans_lt (by linarith only [hr, hR]))⟩
    exact hasAdaptedLifts_tube hdr hz hpos (hw.2.1.2.trans_lt (by linarith only [hs]))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hasAdaptedLifts_all hS fun w hw => (h w hw).1)] with ε hε w hp h₁ h₂
  have hw : cornerProjection w ∈ S := ⟨⟨abs_le.mp hp.le, trivial⟩, ⟨h₁.le, h₂.le⟩, trivial⟩
  exact ⟨hε w hw, (h w hw).2⟩

/-! ## Assembly -/

/-- From stretchable pants obtain a collapse model on the whole closed
block manifold, product on the deep parts in both blocks, with room for
both surgeries. -/
public theorem exists_model (h : AdmitsStretch) :
    ∃ s d g, CollapsingModel s d g ∧ CollapsesAtCorner exceptionalChart s ∧ CollapsesOnArc s := by
  obtain ⟨r, hr, -, hg⟩ := h

  -- Choose the depth threshold small, so all points are covered
  -- and the exceptional chart is clean on its core.
  have hbase := (hasAdaptedChart_all hr).and (hasAdaptedLifts_near_corner hr)
  rw [nhds_prod_eq] at hbase
  have hr' : ∀ᶠ d in 𝓝 0, 3 * d < r :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨d, hd, hdr, hbase'⟩ := (eventually_mem_nhdsWithin.and
    ((hr'.and hbase.curry).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < d at hd
  obtain ⟨g, hg⟩ := hg d hd hdr
  obtain ⟨u, hu, hu', harc⟩ := hasAdaptedLifts_arcBand hd hdr

  -- Make ε small depending on prior choices.
  obtain ⟨ε, hε, ht, ⟨hall, hexc⟩, harc⟩ :=
    (eventually_mem_nhdsWithin.and ((descendedFamily_spec hd).and
      ((hbase'.and harc).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < ε at hε
  obtain ⟨s, hraw, hdeep⟩ := exists_blockFamily hg hε
  obtain ⟨htrace, hclean⟩ := ht hraw

  -- Every point in some clean chart: initially positive and locally decomposable with active collapse near the boundary.
  have hlocal (z : blockManifold) {p : Prop} (hp : p → NearBoundary d z) :
      InitiallyPositive (descendedFamily s z) ∧ DecomposableAt (descendedFamily s) z p := by
    obtain ⟨φ, W, w, hc, rfl⟩ := hall z
    obtain ⟨hh, hta⟩ := hclean hc
    exact ⟨hh, _, inferInstance, inferInstance, inferInstance, φ, w, W, rfl, hc.localDiffeomorphismAt, hta.mono hp⟩

  refine ⟨descendedFamily s, d, g, ?_, ?_, ?_⟩
  · refine ⟨fun z => hlocal z False.elim, ⟨r, hg⟩,
      fun y hy => (htrace y hy.le).trans (hdeep y hy), fun z hz => ?_⟩
    obtain ⟨y, hy, he⟩ := blockMap_surjective z
    exact (hlocal z (p := True) fun _ =>
      ⟨y, hy, he, le_of_not_gt fun hgt => hz ⟨y, hgt, he⟩⟩).2
  · intro w h₁ h₂
    have hw : (cornerProjection w).OnCore := ⟨h₁, h₂⟩
    obtain ⟨y, hy, he, hdep⟩ := (hasAdaptedLifts_exc hr hw).2
    exact (hclean (hexc w hw)).2.mono fun _ => ⟨y, hy, he, hdep.trans hd.le⟩
  · refine ⟨u, hu, hu', fun w hp h₁ h₂ => ?_⟩
    obtain ⟨hc, hw⟩ := harc w hp h₁ h₂
    exact (hclean hc).2.mono fun _ => hw

end Yamabe.LowerBound.Block

end OAI
