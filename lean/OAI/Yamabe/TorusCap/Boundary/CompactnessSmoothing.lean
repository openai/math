module

public import OAI.Yamabe.TorusCap.Boundary.CompactnessSmoothingData
import OAI.Yamabe.TorusCap.Boundary.CompactnessHalf
import OAI.Yamabe.TorusCap.FourierBlock
import OAI.Yamabe.TorusCap.TangentialTrace.BlockProjections
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Boundary condition and completion of smoothing
-/

noncomputable section
namespace Yamabe.TorusCap.Boundary.Compactness.FourierAnalysis

open Manifolds Monopole Collar TemporalGauge Sobolev TangentialTrace
open Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

/-! ## Energy of a trace in a single Hartley pair -/

variable (k : Fin 3 → ℤ) (t : TorusAngles)

/-- Flux on the given frequency block. -/
def energy (u : TangentialTrace) : ℝ := ⟪hessianBlock t k (block k u), block k u⟫

theorem energy_zero : energy k t 0 = 0 := by
  rw [energy, map_zero, inner_zero_right]

theorem energy_smul (h : ℝ) (u : TangentialTrace) :
    energy k t (h • u) = h ^ 2 * energy k t u := by
  rw [energy, energy, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem energy_pos (u : TangentialTrace) : 0 ≤ energy k t (projection t .positive u) := by
  rw [energy, block_projection]
  exact energy_projectionBand_pos_nonneg ..

theorem energy_neg (u : TangentialTrace) : energy k t (projection t .negative u) ≤ 0 := by
  rw [energy, block_projection]
  exact energy_projectionBand_neg_nonpos ..

theorem energy_proj (s : SpectralComponent) (u : TangentialTrace) :
    energy k t (projection t s u) =
      ⟪hessianBlock t k (projectionBand t s k (block k u)), block k u⟫ := by
  rw [energy, block_projection, hessianBlock_projectionBand,
    ← inner_projectionBand _ _ _ _ (block k u), projectionBand_projectionBand, ite_eq_left rfl]

theorem energy_split (u : TangentialTrace) :
    energy k t u = energy k t (projection t .positive u) + energy k t (projection t .negative u) := by
  rw [energy_proj, energy_proj, ← inner_add_left, energy]
  have he := congrArg (hessianBlock t k) (projectionBand_split t k (block k u))
  rw [map_add, hessianBlock_projectionBand_lowMode, add_zero, map_add,
    hessianBlock_projectionBand_longitudinal, add_zero, map_add] at he
  rw [he]

/-! ## Absolute traces

The boundary conditions are stated for deviations from the center,
but the center itself is soft.
-/

theorem proj_reference {s : SpectralComponent} (hs : s ≠ .low) : projection t s
    (referenceTrace t) = 0 := by
  have he := (projection_lowMode_eq_self_iff t (referenceTrace t)).mpr (parallel_referenceTrace _ _)
  rw [← he, projection_projection, ite_eq_right hs]

theorem uncenter {s : SpectralComponent} (hs : s ≠ .low) (u : TangentialTrace) :
    projection t s (u - referenceTrace t) = projection t s u := by
  rw [map_sub, proj_reference t hs, sub_zero]

theorem div_zero (u : TangentialTrace) (h : projection t .longitudinal u = 0) :
    divBlock t k (block k u) = 0 :=
  (projectionBand_longitudinal_zero ..).mp (by rw [← block_projection, h, map_zero])

theorem div_of_l {u : TangentialTrace}
    (h : TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0) :
    divBlock t k (block k u) = 0 := by
  apply div_zero
  rw [← uncenter t (by decide : SpectralComponent.longitudinal ≠ .low), ← ofL_l, h, map_zero]

theorem flux_transmission {u v : TangentialTrace} {h : ℝ}
    (hh : h ∈ Icc 0 1) (bc : Transmission t h u v) :
    Flux k t t (block k u) (block k v) := by
  refine ⟨div_of_l k t bc.l_zero, div_of_l k t bc.cap_l_zero, ?_⟩
  have hp := congrArg (ofP t) bc.p
  have hn := congrArg (ofN t) bc.n
  rw [ofP_p, map_smul, ofP_p] at hp
  rw [ofN_n, map_smul, ofN_n] at hn
  simp only [uncenter t (by decide : SpectralComponent.positive ≠ .low)] at hp
  simp only [uncenter t (by decide : SpectralComponent.negative ≠ .low)] at hn
  change energy k t v ≤ energy k t u
  rw [energy_split k t v, energy_split k t u, hp, hn, energy_smul, energy_smul]
  have h2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.1 hh.2
  apply add_le_add
  · exact mul_le_of_le_one_left (energy_pos ..) h2
  · simpa only [one_mul] using mul_le_mul_of_nonpos_right h2 (energy_neg k t v)

theorem flux_supported {u : TangentialTrace} (bc : Supported t u) (r : TorusAngles) :
    Flux k t r (block k u) (block k (referenceTrace r)) := by
  refine ⟨div_of_l k t bc.l_zero, div_zero k r _ (proj_reference r (by decide)), ?_⟩
  have hn : projection t .negative u = 0 := by
    rw [← uncenter t (by decide : SpectralComponent.negative ≠ .low), ← ofN_n, bc.n_zero, map_zero]
  change energy k r (referenceTrace r) ≤ energy k t u
  rw [energy_split k t u, energy_split k r (referenceTrace r), hn,
    proj_reference r (by decide : SpectralComponent.positive ≠ .low), proj_reference r (by decide : SpectralComponent.negative ≠ .low),
    energy_zero, energy_zero, add_zero, add_zero]
  exact energy_pos ..

theorem seamMode_eq {z : Configuration Cyl} {u : TangentialTrace}
    (hu : ∀ y, u y = (pack (z (0,y))).tan) :
    seamMode z k = block k u := by
  rw [seamMode, ← funext hu]
  exact cfPair_eq_block u k

/-! ## The smoothing theorem -/

variable {C K : ℝ}

theorem temporal_flux {zL zR : Configuration Cyl} (h : TemporalGaugePair C K zL zR) :
    ∃ θ φ : TorusAngles, ‖θ‖ ≤ K ∧ ‖φ‖ ≤ K ∧
      TemporalBounds C .neg θ zL ∧
      TemporalBounds C .pos φ zR ∧
      ∀ k, Flux k θ φ (seamMode zL k) (seamMode zR k) := by
  obtain ⟨θ, φ, hθ, hφ, hL, hR, u, v, hu, hv, tx, a, ha, bc⟩ := h
  refine ⟨θ, φ, hθ, hφ, hL, hR, fun k => ?_⟩
  rw [seamMode_eq k hu, seamMode_eq k hv]
  unfold Yamabe.Localization.Seam.TraceTest at bc
  split at bc
  · obtain ⟨rfl, htx⟩ := bc
    exact flux_transmission k θ ha htx
  · rw [bc.2]
    exact flux_supported k θ bc.1 φ

variable {I : Type*} (l : Ultrafilter I)

theorem smoothing_all {zL zR : I → Configuration Cyl}
    (h : ∀ i, TemporalGaugePair C K (zL i) (zR i)) :
    TemporalGaugeSmooth l .neg zL ∧ TemporalGaugeSmooth l .pos zR := by
  choose θ φ hθ hφ hL hR hf using (fun i => temporal_flux (h i))
  exact smooth_pair l hL hR hθ hφ hf

theorem smooth_congr {side : Side} {z w : I → Configuration Cyl}
    (hz : TemporalGaugeSmooth l side z)
    (he : ∀ᶠ i in (l : Filter I), w i = z i) :
    TemporalGaugeSmooth l side w := by
  obtain ⟨hz, z₀, h₀⟩ := hz
  refine ⟨?_, z₀, fun x hx => ?_⟩
  · filter_upwards [he, hz] with i hi hs
    rwa [hi]
  refine (h₀ x hx).congr_of_eventuallyEq ?_ rfl
  refine mem_nhdsWithin_of_mem_nhds (FilterLimit.eventually_limitPoint_prod.mpr ?_)
  refine ⟨Eventually.of_forall (fun _ => rfl), ?_⟩
  filter_upwards [tendsto_fst.eventually he] with p hp
  exact congrFun hp p.2

public theorem smoothing {zL zR : I → Configuration Cyl}
    (h : ∀ᶠ i in (l : Filter I), TemporalGaugePair C K (zL i) (zR i)) :
    TemporalGaugeSmooth l .neg zL ∧ TemporalGaugeSmooth l .pos zR := by
  classical
  obtain ⟨i₀, h₀⟩ := h.exists
  let f (i : I) := if TemporalGaugePair C K (zL i) (zR i) then i else i₀
  have hf (i : I) : TemporalGaugePair C K (zL (f i)) (zR (f i)) := by
    unfold f
    split
    · assumption
    · exact h₀
  have he : ∀ᶠ i in (l : Filter I), i = f i :=
    h.mono (fun i hi => (ite_eq_left hi).symm)
  obtain ⟨hL, hR⟩ := smoothing_all l hf
  exact ⟨smooth_congr l hL (he.mono fun _ hi => congrArg zL hi),
    smooth_congr l hR (he.mono fun _ hi => congrArg zR hi)⟩

end Yamabe.TorusCap.Boundary.Compactness.FourierAnalysis

end
end OAI

namespace OAI

namespace Yamabe.TorusCap.Boundary.Compactness
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
set_option autoImplicit false

open Yamabe.Monopole Collar Filter

/-- Smoothing compactness in temporal gauge for a pair of collars. -/
public theorem smoothing
    {I : Type*} (l : Ultrafilter I)
    {C K : ℝ} {zL zR : I → Configuration Cyl}
    (h : ∀ᶠ i in (l : Filter I), TemporalGaugePair C K (zL i) (zR i)) :
    TemporalGaugeSmooth l .neg zL ∧ TemporalGaugeSmooth l .pos zR :=
  FourierAnalysis.smoothing l h

end Yamabe.TorusCap.Boundary.Compactness

end OAI
