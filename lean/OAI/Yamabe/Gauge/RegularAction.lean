module

public import OAI.Yamabe.Gauge.ActionOperations
public import OAI.Yamabe.Manifolds.Lie.Product
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

namespace OAI

/-!
# Regularity hypotheses on gauge actions
-/

@[expose] public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Gauge

open scoped Yamabe.NormedInstances

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H F : Type*} [Group H] [TopologicalSpace H] [Space H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (ρ : SmoothRepresentation G E) (σ : SmoothRepresentation G F) (φ : H →G G)
variable {a : AffineAction G E} {b : AffineAction G F}

theorem HasBumps.of_bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] : HasBumps E := by
  intro s hs
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let f : ContDiffBump (0 : E) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨f, smooth_iff.mpr f.contDiff, f.eventuallyEq_one, ?_⟩
  rwa [f.tsupport_eq]

theorem HasBumps.of_inducing (h : HasBumps E) (L : F →L[ℝ] E) (hL : IsInducing L) :
    HasBumps F := by
  intro s hs
  rw [hL.nhds_eq_comap, map_zero] at hs
  obtain ⟨u, hu, hus⟩ := mem_comap.mp hs
  obtain ⟨f, hf, h1, hfu⟩ := h u hu
  refine ⟨f ∘ L, hf.comp (smooth_iff.mpr L.contDiff), ?_, fun x hx => ?_⟩
  · exact h1.comp_tendsto (by simpa using L.continuous.tendsto 0)
  · exact hus (hfu (tsupport_comp_subset_preimage f L.continuous hx))

theorem HasBumps.of_equiv (h : HasBumps E) (L : F ≃L[ℝ] E) : HasBumps F :=
  h.of_inducing L L.toHomeomorph.isInducing

theorem HasBumps.prod (he : HasBumps E) (hf : HasBumps F) : HasBumps (E × F) := by
  intro s hs
  rw [nhds_prod_eq] at hs
  obtain ⟨u, hu, v, hv, hs⟩ := mem_prod_iff.mp hs
  obtain ⟨f, hf', h1, hfu⟩ := he u hu
  obtain ⟨g, hg, h2, hgv⟩ := hf v hv
  refine ⟨(f ∘ Prod.fst) * (g ∘ Prod.snd),
    smooth_iff.mpr ((hf'.comp smooth_fst).contDiff.mul (hg.comp smooth_snd).contDiff), ?_, ?_⟩
  · filter_upwards [(continuous_fst.tendsto 0).eventually h1,
      (continuous_snd.tendsto 0).eventually h2] with x hx hy
    change f x.1 * g x.2 = 1
    rw [hx, hy]
    exact one_mul _
  · intro x hx
    refine hs ⟨hfu ?_, hgv ?_⟩
    · exact tsupport_comp_subset_preimage f continuous_fst (tsupport_mul_subset_left hx)
    · exact tsupport_comp_subset_preimage g continuous_snd (tsupport_mul_subset_right hx)

theorem isCompactOperator_pair {X Y Z : Type*} [Zero X]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z} (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (fun x => (f x, g x)) := by
  obtain ⟨K, hK, hf⟩ := hf
  obtain ⟨L, hL, hg⟩ := hg
  exact ⟨K ×ˢ L, hK.prod hL, inter_mem hf hg⟩

namespace SmoothRepresentation

variable [LieGroup G]

theorem CompactDerivative.prod {ρ : SmoothRepresentation G E} {σ : SmoothRepresentation G F}
    (hr : ρ.CompactDerivative) (hs : σ.CompactDerivative) :
    (ρ.prod σ).CompactDerivative := by
  intro x
  rw [prod_d]
  exact isCompactOperator_pair (hr _) (hs _)

theorem compactDerivative_of_fin [FiniteDimensional ℝ (Lie G)] : ρ.CompactDerivative :=
  fun _ => isCompactOperator_of_locallyCompactSpace_rng _

theorem compactDerivative_of_fin' [FiniteDimensional ℝ E] : ρ.CompactDerivative :=
  fun _ => isCompactOperator_of_locallyCompactSpace_dom _

variable (G E) in
theorem compactDerivative_triv : (triv G E).CompactDerivative := by
  intro x
  rw [triv_d]
  exact isCompactOperator_zero

end SmoothRepresentation

namespace AffineAction

theorem SequentiallyProper.prod (ha : a.SequentiallyProper) (b : AffineAction G F) :
    (a.prod b).SequentiallyProper := by
  intro g x y z h k
  exact ha h.fst_nhds k.fst_nhds

theorem SequentiallyProper.prod' (hb : b.SequentiallyProper) (a : AffineAction G E) :
    (a.prod b).SequentiallyProper := by
  intro g x y z h k
  exact hb h.snd_nhds k.snd_nhds

theorem SequentiallyProper.external {c : AffineAction H F} (ha : a.SequentiallyProper)
    (hc : c.SequentiallyProper) :
    (a.external c).SequentiallyProper := by
  intro g x y z h k
  obtain ⟨φ, e, hφ, hg⟩ := ha (g := fun n => (g n).1) h.fst_nhds k.fst_nhds
  obtain ⟨ψ, f, hψ, hg'⟩ := hc (g := fun n => (g (φ n)).2)
    (h.snd_nhds.comp hφ.tendsto_atTop) (k.snd_nhds.comp hφ.tendsto_atTop)
  exact ⟨_, _, hφ.comp hψ, (hg.comp hψ.tendsto_atTop).prodMk_nhds hg'⟩

theorem SequentiallyProper.pull (ha : a.SequentiallyProper) (φ : H →G G) (he : IsClosedEmbedding φ) :
    (a.pull φ).SequentiallyProper := by
  intro g x y z h k
  obtain ⟨ψ, b, hψ, hg⟩ := ha (g := φ ∘ g) h k
  obtain ⟨b, rfl⟩ := he.isClosed_range.mem_of_tendsto hg
    (Eventually.of_forall (fun _ => ⟨_, rfl⟩))
  exact ⟨ψ, b, hψ, he.isInducing.tendsto_nhds_iff.mpr hg⟩

theorem BoundedSlope.pull (ha : a.BoundedSlope) (φ : H →G G) :
    (a.pull φ).BoundedSlope := by
  intro R
  obtain ⟨C, h⟩ := ha R
  exact ⟨C, fun g => h (φ g)⟩

theorem opNorm_prodCongr_le {u : E ≃L[ℝ] E} {v : F ≃L[ℝ] F} {C D : ℝ}
    (hu : ‖(u : E →L[ℝ] E)‖ ≤ C) (hv : ‖(v : F →L[ℝ] F)‖ ≤ D) :
    ‖(u.prodCongr v : (E × F) →L[ℝ] E × F)‖ ≤ max C D := by
  have hm := hu.trans (le_max_left C D)
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hm)
  intro x
  rw [Prod.norm_def]
  exact max_le
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ hm (le_max_left ..))
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ (hv.trans (le_max_right ..)) (le_max_right ..))

theorem BoundedSlope.prod (ha : a.BoundedSlope) (hb : b.BoundedSlope) :
    (a.prod b).BoundedSlope := by
  intro R
  obtain ⟨C, h⟩ := ha R
  obtain ⟨D, k⟩ := hb R
  refine ⟨max C D, fun g x hx hy => ?_⟩
  rw [Prod.norm_def, max_le_iff] at hx hy
  exact opNorm_prodCongr_le (h g _ hx.1 hy.1) (k g _ hx.2 hy.2)

variable (G E) in
theorem boundedSlope_triv : (triv G E).BoundedSlope :=
  fun _ => ⟨‖ContinuousLinearMap.id ℝ E‖, fun _ _ _ _ => le_refl _⟩

theorem BoundedSlope.external {c : AffineAction H F} (ha : a.BoundedSlope) (hc : c.BoundedSlope) :
    (a.external c).BoundedSlope := by
  unfold AffineAction.external
  exact (ha.pull _).prod (hc.pull _)

variable [LieGroup G]

theorem Regular.prod_of_slope (ha : a.Regular) (hb : b.toSmoothRepresentation.CompactDerivative)
    (hf : HasBumps F)
    (hs : (a.prod b).BoundedSlope) : (a.prod b).Regular where
  compact_derivative := ha.compact_derivative.prod hb
  proper := SequentiallyProper.prod ha.proper b
  bounded_slope := hs
  has_bumps := ha.has_bumps.prod hf
  split := by
    obtain ⟨B, hB⟩ := ha.split
    refine ⟨B ∘L .fst ℝ E F, ?_⟩
    rw [prod_velocity]
    exact hB

theorem Regular.prod_of_slope' (hb : b.Regular)
    (ha : a.toSmoothRepresentation.CompactDerivative) (he : HasBumps E)
    (hs : (a.prod b).BoundedSlope) : (a.prod b).Regular where
  compact_derivative := ha.prod hb.compact_derivative
  proper := SequentiallyProper.prod' hb.proper a
  bounded_slope := hs
  has_bumps := he.prod hb.has_bumps
  split := by
    obtain ⟨B, hB⟩ := hb.split
    refine ⟨B ∘L .snd ℝ E F, ?_⟩
    rw [prod_velocity]
    exact hB

theorem Regular.prod (ha : a.Regular) (hb : b.Regular) : (a.prod b).Regular :=
  ha.prod_of_slope hb.compact_derivative hb.has_bumps (ha.bounded_slope.prod hb.bounded_slope)

theorem Regular.prod_triv (ha : a.Regular) (hf : HasBumps F) : (a.prod (triv G F)).Regular :=
  ha.prod_of_slope (SmoothRepresentation.compactDerivative_triv G F) hf (ha.bounded_slope.prod (boundedSlope_triv G F))

theorem Regular.triv_prod (hb : b.Regular) (he : HasBumps E) : ((triv G E).prod b).Regular :=
  hb.prod_of_slope' (SmoothRepresentation.compactDerivative_triv G E) he ((boundedSlope_triv G E).prod hb.bounded_slope)

end AffineAction

variable [LieGroup G] [LieGroup H]

@[simp]
theorem AffineAction.pull_velocity (a : AffineAction G E) (φ : H →G G) (x : E) :
    (a.pull φ).velocity x = a.velocity x ∘L φ.dLie := by
  have h : HasFDerivAt _ (a.velocity x) (φ.dLie 0) := map_zero φ.dLie ▸ a.hasFDerivAt_velocity x
  exact ((a.pull φ).hasFDerivAt_velocity x).unique
    ((h.comp 0 φ.dLie.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun ξ => by
      simp only [pull_act, SmoothGroupHom.map_exp, Function.comp_apply]))

namespace SmoothRepresentation

@[simp]
theorem pull_d (x : E) : (ρ.pull φ).d x = ρ.d x ∘L φ.dLie := by
  rw [← toAct_velocity, ← toAct_velocity]
  exact ρ.toAffineAction.pull_velocity φ x

theorem CompactDerivative.pull {ρ : SmoothRepresentation G E} (hr : ρ.CompactDerivative)
    (φ : H →G G) : (ρ.pull φ).CompactDerivative := by
  intro x
  rw [pull_d]
  exact (hr x).comp_clm _

@[simp]
theorem external_d (σ : SmoothRepresentation H F) (x : E × F) :
    (ρ.external σ).d x = (ρ.d x.1).prodMap (σ.d x.2) := by
  change ((ρ.pull (SmoothGroupHom.fst G H)).prod (σ.pull (SmoothGroupHom.snd G H))).d x = _
  rw [prod_d, pull_d, pull_d, SmoothGroupHom.dLie_fst, SmoothGroupHom.dLie_snd]
  rfl

theorem CompactDerivative.external {ρ : SmoothRepresentation G E} {σ : SmoothRepresentation H F}
    (hr : ρ.CompactDerivative) (hs : σ.CompactDerivative) :
    (ρ.external σ).CompactDerivative :=
  (hr.pull (SmoothGroupHom.fst G H)).prod (hs.pull (SmoothGroupHom.snd G H))

end SmoothRepresentation
namespace AffineAction

@[simp]
theorem external_velocity (a : AffineAction G E) (c : AffineAction H F) (x : E × F) :
    (a.external c).velocity x = (a.velocity x.1).prodMap (c.velocity x.2) := by
  change ((a.pull (SmoothGroupHom.fst G H)).prod (c.pull (SmoothGroupHom.snd G H))).velocity x = _
  rw [prod_velocity, pull_velocity, pull_velocity, SmoothGroupHom.dLie_fst, SmoothGroupHom.dLie_snd]
  rfl

theorem Regular.external {c : AffineAction H F} (ha : a.Regular) (hc : c.Regular) :
    (a.external c).Regular where
  compact_derivative := ha.compact_derivative.external hc.compact_derivative
  proper := SequentiallyProper.external ha.proper hc.proper
  bounded_slope := ha.bounded_slope.external hc.bounded_slope
  has_bumps := ha.has_bumps.prod hc.has_bumps
  split := by
    obtain ⟨B, hB⟩ := ha.split
    obtain ⟨D, hD⟩ := hc.split
    refine ⟨B.prodMap D, ?_⟩
    rw [external_velocity]
    exact isCompactOperator_pair
      (hB.comp_clm (.fst ℝ (Lie G) (Lie H)))
      (hD.comp_clm (.snd ℝ (Lie G) (Lie H)))

theorem Regular.pull (ha : a.Regular) (φ : H →G G) (he : IsClosedEmbedding φ)
    (hs : ∃ C : Lie G →L[ℝ] Lie H, C ∘L φ.dLie = .id ℝ _) : (a.pull φ).Regular where
  compact_derivative := ha.compact_derivative.pull φ
  proper := SequentiallyProper.pull ha.proper φ he
  bounded_slope := ha.bounded_slope.pull φ
  has_bumps := ha.has_bumps
  split := by
    obtain ⟨B, hB⟩ := ha.split
    obtain ⟨C, hC⟩ := hs
    refine ⟨C ∘L B, ?_⟩
    rw [pull_velocity, ← hC]
    open ContinuousLinearMap in
      rw [comp_assoc, ← comp_sub]

    exact (hB.comp_clm φ.dLie).clm_comp C

end AffineAction
namespace SmoothRepresentation

theorem compactDerivative_prod_iff :
    (ρ.prod σ).CompactDerivative ↔ ρ.CompactDerivative ∧ σ.CompactDerivative := by
  refine ⟨fun h => ⟨fun x => ?_, fun y => ?_⟩, fun h => h.1.prod h.2⟩
  · have k := h (x, 0)
    rw [prod_d] at k
    exact k.clm_comp (.fst ℝ E F)
  · have k := h (0, y)
    rw [prod_d] at k
    exact k.clm_comp (.snd ℝ E F)

theorem compactDerivative_pull_of_compact (h : IsCompactOperator φ.dLie) :
    (ρ.pull φ).CompactDerivative := by
  intro x
  rw [pull_d]
  exact h.clm_comp _

end SmoothRepresentation

namespace AffineAction

open scoped LieCharts in
theorem regular_of_compact (a : AffineAction G E) [CompactSpace G] [FiniteDimensional ℝ (Lie G)]
    (hb : HasBumps E) : a.Regular where
  compact_derivative := a.toSmoothRepresentation.compactDerivative_of_fin
  proper := by
    intro g _ _ _ _ _
    obtain ⟨h,φ, k⟩ := CompactSpace.tendsto_subseq g
    exact ⟨φ, h, k⟩
  bounded_slope := by
    obtain ⟨C, h⟩ := isCompact_univ.bddAbove_image a.smooth_lin.continuous.norm.continuousOn
    exact fun _ => ⟨C, fun g _ _ _ => h ⟨g, trivial, rfl⟩⟩
  split := ⟨0, isCompactOperator_of_locallyCompactSpace_rng _⟩
  has_bumps := hb

end AffineAction
end Yamabe.Gauge

end

end

end OAI
