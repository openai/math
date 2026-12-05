module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeRegular
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeWave
import OAI.Yamabe.Manifolds.Bundle.TransportVariation
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
# Vanishing components and flatness via transport variation

The connection in temporal gauge has no normal component. If curvature
vanishes, its other components equal their initial values, so (in the
spinor-zero case) agreement with the reference at the seam forces size
zero. Both assertions follow from the variation formula: we gauge the
endpoint connection by inverse transport. Thus in a direction for which
the curvature contribution vanishes, this gauged connection agrees with
the pullback by retraction onto the seam.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

open Bundle

variable {side : Side} {x : Cyl}

private def dLine (side : Side) (x : Cyl) (t : ℝ) :=
  diffWithin (Function.uncurry line) (slab side ×ˢ Icc 0 1) (x,t)

private theorem dLine_towards (hx : x ∈ slab side)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (v : TangentFiber Cyl) (w : ℝ) :
    (dLine side x t (v,w)).2 = v.2 := by
  have ha : (x,t) ∈ slab side ×ˢ Icc (0:ℝ) 1 := ⟨hx,ht⟩
  have hd : UniqueDiffOnLeaves (slab side ×ˢ Icc (0:ℝ) 1) :=
    (ud_slab _).prod (uniqueDiffOnLeaves_of_uniqueDiffOn (uniqueDiffOn_Icc zero_lt_one))
  have h := (diffWithin_snd ha hd smooth_uncurry_line.smoothWithin).symm.trans
    (diffWithin_snd ha hd (h := Prod.fst) smoothWithin_id.fst)
  rw [diffWithin_prod1 ha hd] at h
  exact DFunLike.congr_fun h (v,w)

private theorem alt_normal (α : Alternating (TangentFiber Cyl) GaugeAlgebra 2)
    {a b : TangentFiber Cyl}
    (ha : a.2 = 0) (hb : b.2 = 0) : α ![a,b] = 0 := by
  let v : Fin 2 → TangentFiber Cyl := ![a,b]
  have he : v = fun i => (v i).1 • ((1,0) : TangentFiber Cyl) := by
    funext i
    fin_cases i
    · exact Prod.ext (by simp [v]) (by simp [v,ha])
    · exact Prod.ext (by simp [v]) (by simp [v,hb])
  change α.toAlternatingMap v = _
  have h0 := α.toAlternatingMap.map_eq_zero_of_eq
    (fun _ => ((1,0) : TangentFiber Cyl)) rfl Fin.zero_ne_one
  rw [he, α.toAlternatingMap.map_smul_univ (fun i => (v i).1) (fun _ => (1,0)),
    h0, smul_zero]

private theorem diff_start (hx : x ∈ slab side) (v : TangentFiber Cyl) :
    diffWithin (fun y => line y 0) (slab side) x v = (0,v.2) := by
  simp_rw [line_zero]
  rw [diffWithin_prodMk hx (ud_slab _) smoothWithin_const (g := Prod.snd) smoothWithin_id.snd,
    diffWithin_const, diffWithin_prod2 hx (ud_slab _)]
  rfl

variable {z : Configuration Cyl}

/-- Read the variation formula in a direction `v` in which curvature
does not contribute. -/
private theorem component (hz : P0.SmoothConfigOn 6 z (slab side)) (hx : x ∈ slab side)
    (v : TangentFiber Cyl)
    (hcurv : ∀ t ∈ Icc 0 1, P0.adjointGaugeBundle.curvatureWithin z.A (slab side) (line x t)
      ![dLine side x t (0,1), dLine side x t (v,0)] = 0) :
    (temp side z).A x v = z.A (0,x.2) (0,v.2) := by
  let A₁ := Connection.pullWithin (fun y => line y 1) (slab side) z.A
  let A₀ := Connection.pullWithin (fun y => line y 0) (slab side) z.A
  let k (y : Cyl) := (P0.adjointGaugeBundle.parallelTransport z.A (line y))⁻¹
  have h₁ : A₁ x = z.A x := by
    unfold A₁
    simp_rw [line_one]
    exact Connection.pullWithin_id hx (ud_slab _) _
  have h₀ : A₀ x v = z.A (0,x.2) (0,v.2) := by
    unfold A₀
    rw [Connection.pullWithin_apply, ContinuousLinearMap.comp_apply, diff_start hx, line_zero]
  have he : SpinGaugeGroup.adj ∘ tempGauge z =ᶠ[𝓝[slab side] x] k :=
    eventually_nhdsWithin_of_forall (fun _ hy => adj_tempGauge hz hy)
  change P0.adjointGaugeBundle.gaugeWithin P0.adjointGaugeBundle (SpinGaugeGroup.adj ∘ tempGauge z) z.A (slab side) x v = _
  rw [gaugeWithin_congr hx he h₁.symm, ← h₀]
  change (P0.adjointGaugeBundle.pull (fun y => line y 1)).gaugeWithin (P0.adjointGaugeBundle.pull (fun y => line y 0))
    k A₁ (slab side) x v = A₀ x v
  have h2 := (hz.of_le (by decide : (2 : ℕ∞) ≤ 6)).A
  -- Variation
  exact h2.parallelTransport_variation_zero (ud_slab _) (regularOn_one.push SpinGaugeGroup.adj)
    smooth_uncurry_line.smoothOn (mapsTo_uncurry_line side) (ud_slab _) hx v hcurv

public theorem normal_temp (hz : P0.SmoothConfigOn 6 z (slab side)) (hx : x ∈ slab side) :
    (pack (temp side z x)).normal = 0 := by
  rw [pack_normal]
  change (temp side z).A x (1,0) = 0
  rw [component hz hx]
  · exact map_zero (z.A _)
  · intro t ht
    exact alt_normal _ (dLine_towards hx ht 0 1) (dLine_towards hx ht (1,0) 0)

public theorem size_zero {θ : TorusAngles} (hz : P0.SmoothConfigOn 6 z (slab side))
    (hv : ∀ x ∈ slab side, z.v x = 0)
    (hflat : ∀ x ∈ slab side, P0.adjointGaugeBundle.curvatureWithin z.A (slab side) x = 0)
    (htrace : ∀ y, (pack (z (0,y))).tan = flatReference θ) :
    size side θ z = 0 := by
  rw [size_eq hz]
  refine amplitude_zero (fun x hx => ?_)
  rw [← htrace x.2]
  apply TangentialFiber.ext
  · intro i
    rw [pack_a, pack_a]
    refine component hz hx (0, Hexagonal.e i) ?_
    intro t ht
    rw [hflat _ (mapsTo_line hx ht)]
    rfl
  · rw [pack_v, pack_v]
    change SpinGaugeGroup.pos (tempGauge z x) (z.v x) = z.v (0,x.2)
    rw [hv _ hx, map_zero, hv _ (seam_mem_slab side _)]

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end

end OAI
