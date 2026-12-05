module

public import OAI.Yamabe.Monopole.PrescriptionPullbackDef
import OAI.Yamabe.Manifolds.Space.Local
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace OAI

/-!
# Uniform bound for prescriptions

Though a prescription need not be continuous in raw coordinates, it is
bounded over compact sets of fiber values, uniformly near compact sets of
base points. This uses continuity in frames and compactness of the group.
-/

open Filter Set Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Prescription
open Manifolds

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Bounds near compact sets can be proved locally. -/
private theorem bound_near_compact {K : Set X} (hK : IsCompact K)
    (P : ℝ → X → Prop) (hmono : ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ x, P a x → P b x)
    (h : ∀ x ∈ K, ∃ C, ∀ᶠ y in 𝓝 x, P C y) :
    ∃ C, ∀ᶠ y in 𝓝ˢ K, P C y := by
  have ev : ∀ᶠ p : ℝ × X in atTop ×ˢ 𝓝ˢ K, P p.1 p.2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨C, hC⟩ := h x hx
    exact mem_prod_iff.mpr ⟨_, eventually_ge_atTop C, _, hC, fun p hp => hmono hp.1 _ hp.2⟩
  exact ev.curry.exists

/-- A continuous family on a compact fiber has a uniform bound
locally in the parameter. -/
private theorem bound_fiber {K : Set Y} (hK : IsCompact K)
    {x : X} {s : Set X} (hxs : x ∈ s)
    (f : X × Y → ℝ)
    (hf : ∀ y ∈ K, ContinuousWithinAt f (Prod.fst ⁻¹' s) (x, y)) :
    ∃ C, ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, x' ∈ s → f (x', y) ≤ C := by
  have hf' : ContinuousOn (fun y => f (x, y)) K := fun y hy =>
    (hf y hy).comp ((continuousWithinAt_const (b := x)).prodMk continuousWithinAt_id)
      (fun _ _ => hxs)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf'
  refine ⟨C + 1, hK.eventually_forall_of_forall_eventually fun y hy => ?_⟩
  have hi : f (x, y) < C + 1 := lt_of_le_of_lt (hC ⟨y, hy, rfl⟩) (lt_add_one _)
  exact eventually_nhdsWithin_iff.mp ((hf y hy).tendsto.eventually (ge_mem_nhds hi))

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Type*} [TopologicalSpace G] [CompactSpace G]

/-- A family continuous in compact-group frames is bounded over a compact
subset of the source fiber, uniformly near any compact base set. -/
private theorem bound_frames
    (ρ : G → V ≃L[ℝ] V) (σ : G → W ≃L[ℝ] W)
    (hρ : Continuous (fun g => ((ρ g).symm : V →L[ℝ] V)))
    (hσ : Continuous (fun g => (σ g : W →L[ℝ] W)))
    {s K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) {D : Set V} (hD : IsCompact D)
    (fr : X → X → G) (f : X → V → W)
    (hf : ∀ x ∈ K, ∀ v, ContinuousWithinAt
      (fun p : X × V => (σ (fr x p.1)).symm (f p.1 (ρ (fr x p.1) p.2)))
      (Prod.fst ⁻¹' s) (x, v)) :
    ∃ C, ∀ᶠ x in 𝓝ˢ K, x ∈ s → ∀ v ∈ D, ‖f x v‖ ≤ C := by
  refine bound_near_compact hK _ (fun _ _ h _ hx hs v hv => le_trans (hx hs v hv) h) ?_
  intro x hx
  let F (p : X × V) := (σ (fr x p.1)).symm (f p.1 (ρ (fr x p.1) p.2))
  let R (p : X × G × V) := (p.1, (ρ p.2.1).symm p.2.2)
  have hR : Continuous R :=
    continuous_fst.prodMk ((hρ.comp continuous_snd.fst).clm_apply continuous_snd.snd)
  have haux : ∀ y ∈ (Set.univ : Set G) ×ˢ D, ContinuousWithinAt
      (fun p => ‖σ p.2.1 (F (R p))‖) (Prod.fst ⁻¹' s) (x, y) := by
    intro y _
    have hFR : ContinuousWithinAt (F ∘ R) (Prod.fst ⁻¹' s) (x, y) :=
      (hf x hx _).comp (f := R) (x := (x,y)) hR.continuousWithinAt (fun _ h => h)
    exact ((hσ.comp continuous_snd.fst).continuousWithinAt.clm_apply hFR).norm
  obtain ⟨C, hC⟩ := bound_fiber (isCompact_univ.prod hD) (hKs hx) _ haux
  refine ⟨C, hC.mono ?_⟩
  intro z hz hs v hv
  simpa only [R, F, ContinuousLinearEquiv.apply_symm_apply]
    using hz (fr x z, v) ⟨mem_univ _, hv⟩ hs

variable [Space X] {s : Set X} {f : X → V → W}

private theorem bound_NO [FiniteDimensional ℝ V]
    [Group G] [Space G]
    {P : Bundle X G} {ρ : G →G (V ≃L[ℝ] V)} {σ : G →G (W ≃L[ℝ] W)}
    (hf : (P.push ρ).SmoothFiberMapOn (P.push σ) ⊤ f s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) (R : ℝ) :
    ∃ C, ∀ x ∈ K, ∀ᶠ y in 𝓝[s] x, ∀ v, ‖v‖ ≤ R → ‖f y v‖ ≤ C := by
  obtain ⟨C, hC⟩ := bound_frames ρ σ
    (continuous_clePair.snd.comp ρ.smooth.continuous)
    (continuous_clePair.fst.comp σ.smooth.continuous)
    hK hKs (isCompact_closedBall 0 R) P.frame f (by
      intro x hx v
      have hh := hf x (hKs hx)
      rw [Bundle.SmoothFiberMapWithin, insert_eq_of_mem (hKs hx)] at hh
      exact (hh.self_of_nhdsWithin (hKs hx) v).continuousWithinAt)
  refine ⟨C, fun x hx => eventually_nhdsWithin_iff.mpr ?_⟩
  exact (hC.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy hys v hv =>
    hy hys v (mem_closedBall_zero_iff.mpr hv)

/-- A prescription is bounded for bounded fiber inputs, uniformly near any
compact set of base points. -/
public theorem SmoothEquivariantOn.exists_bound [FiniteDimensional ℝ V]
    {P : Bundle X SO4} {ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)} {σ : SpinGaugeGroup →G (W ≃L[ℝ] W)}
    (h : SmoothEquivariantOn P ρ σ f s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) (R : ℝ) :
    ∃ C, ∀ x ∈ K, ∀ᶠ y in 𝓝[s] x, ∀ v, ‖v‖ ≤ R → ‖f y v‖ ≤ C :=
  bound_NO h.smooth hK hKs R

end Yamabe.Monopole.Prescription

end OAI
