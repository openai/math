module
public import OAI.Yamabe.Gauge.ActionDifferential
public import OAI.Analysis.Fredholm.CompactOperators
public import OAI.Yamabe.Manifolds.Lie.Basic
public import OAI.Yamabe.Gauge.DenseImage
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace OAI

/-!
# Orbit regularization

Given a linear gauge-fixing row Fredholm along an orbit and a dense space of
"smooth" values, we can arrange for the row to be smooth. Also in families,
and linearly for kernel smoothness.
-/

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances ContDiff
namespace Yamabe.Gauge.Regularity
open Manifolds Filter Topology

variable {G E F : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (a : AffineAction G E) (S : Submodule ℝ F) (hS : Dense (S : Set F))
include hS

omit [CompleteSpace E] in
/-- Find arbitrarily small gauges rendering a row smooth.
Accepts an optional boundary condition. -/
theorem orbit_hit_with
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (x : E) (R : E →L[ℝ] F) (J : V →L[ℝ] Lie G)
    (hf : ((R ∘L a.velocity x) ∘L J).IsFredholm)
    (P : G → Prop) (hP : ∀ v, P (Lie.exp G (J v))) :
    ∃ᶠ g in 𝓝 1, P g ∧ R (a.act g x) ∈ S := by
  have hd : HasStrictFDerivAt (fun ξ => a.act (Lie.exp G ξ) x) (a.velocity x) 0 :=
    (a.smooth_act.comp ((Lie.smooth_exp G).prodMk smooth_const)).contDiff.contDiffAt.hasStrictFDerivAt'
      (a.hasFDerivAt_velocity x) (by simp)
  have hd' := (R.hasStrictFDerivAt.comp _ hd)
  rw [← map_zero J] at hd'
  let g (v : V) := Lie.exp G (J v)
  have hg : Tendsto g (𝓝 0) (𝓝 1) :=
    (Lie.tendsto_exp G).comp (by simpa using J.continuous.tendsto 0)
  have h : ∃ᶠ v in 𝓝 0, R (a.act (g v) x) ∈ S :=
    hits_smooth S hS (hd'.comp _ J.hasStrictFDerivAt)
      hf.isClosed_range hf.2
  refine Frequently.filter_mono ?_ hg
  exact frequently_map.mpr (h.mono fun v hv => ⟨hP v, hv⟩)

omit [CompleteSpace E] in
theorem orbit_hit
    (x : E) (R : E →L[ℝ] F)
    (hf : (R ∘L a.velocity x).IsFredholm) :
    ∃ᶠ g in 𝓝 1, R (a.act g x) ∈ S :=
  (orbit_hit_with a S hS x R (.id ℝ _) hf (fun _ => True) (fun _ => trivial)).mono
    fun _ h => h.2

omit [CompleteSpace E] in
/-- In the Dirichlet case: bijective after pairing a model vertical derivative
with the trace, actual derivative differs by compact. -/
theorem orbit_hit_dirichlet
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (x : E) (R : E →L[ℝ] F) (model : Lie G →L[ℝ] E)
    (tr : Lie G →L[ℝ] T) (hb : Function.Bijective ((R ∘L model).prod tr))
    (hc : IsCompactOperator ⇑(a.velocity x - model))
    (P : G → Prop) (hP : ∀ ξ, tr ξ = 0 → P (Lie.exp G ξ)) :
    ∃ᶠ g in 𝓝 1, P g ∧ R (a.act g x) ∈ S := by
  let J := tr.ker.subtypeL
  refine orbit_hit_with a S hS x R J ?_ P (fun v => hP _ v.property)
  have hbj : Function.Bijective ((R ∘L model) ∘L J) := by
    constructor
    · intro v w hv
      exact Subtype.ext (hb.1 (Prod.ext hv
        ((show tr v = 0 from v.property).trans (show tr w = 0 from w.property).symm)))
    · intro y
      obtain ⟨ξ, hξ⟩ := hb.2 (y,0)
      exact ⟨⟨ξ, congrArg Prod.snd hξ⟩, congrArg Prod.fst hξ⟩
  refine (ContinuousLinearMap.isFredholm_of_bijective hbj).of_compact_sub ?_
  rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub]
  exact (hc.clm_comp R).comp_clm J

omit [CompleteSpace E] in
/-- Linear variant. To show kernel is pure gauge it suffices to check kernel elements
with smooth row. -/
theorem orbit_exact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : E) (R : E →L[ℝ] F) (q : E → X)
    (hf : (R ∘L a.velocity x).IsFredholm)
    (hd : DifferentiableAt ℝ q x) (hz : ∀ g, q (a.act g x) = 0)
    (he : ∀ y : E, R y ∈ S → fderiv ℝ q x y = 0 → y ∈ (a.velocity x).range) :
    (fderiv ℝ q x).ker ≤ (a.velocity x).range := by
  have hv : fderiv ℝ q x ∘L a.velocity x = 0 := by
    have hq : HasFDerivAt q (fderiv ℝ q x) (a.act (Lie.exp G 0) x) := by
      simpa using hd.hasFDerivAt
    have h := hq.comp (f := fun ξ => a.act (Lie.exp G ξ) x) 0 (a.hasFDerivAt_velocity x)
    simpa [Function.comp_def, hz] using h.fderiv.symm

  intro z hz'
  -- Subtract gauge to make R smooth.
  obtain ⟨K, hK, _, hs⟩ := exists_columns S _ hS hf.isClosed_range hf.2
  obtain ⟨k, ξ, hξ⟩ := hs (R z)
  change R (a.velocity x ξ) = _ at hξ
  have mem : a.velocity x ξ ∈ (a.velocity x).range := ⟨ξ, rfl⟩
  suffices z - a.velocity x ξ ∈ (a.velocity x).range by
    simpa using (a.velocity x).range.add_mem this mem
  refine he _ ?_ ?_
  · rw [map_sub, hξ, sub_sub_cancel]
    exact hK k.property
  change fderiv ℝ q x z = 0 at hz'
  rw [map_sub, hz', ← ContinuousLinearMap.comp_apply, hv, zero_apply, sub_self]

/-- Find converging gauges so that the rows vary in a finite-dimensional smooth
direction. -/
theorem orbit_columns
    {ι : Type*} {l : Filter ι}
    {x : ι → E} {x₀ : E} (hx : Tendsto x l (𝓝 x₀))
    {R : ι → E →L[ℝ] F} {R₀ : E →L[ℝ] F} (hR : Tendsto R l (𝓝 R₀))
    (hf : (R₀ ∘L a.velocity x₀).IsFredholm) :
    ∃ (K : Submodule ℝ F) (g : ι → G), K ≤ S ∧ FiniteDimensional ℝ K ∧
      Tendsto g l (𝓝 1) ∧
      (∀ᶠ i in l, R i (a.act (g i) (x i)) - R₀ x₀ ∈ K) := by
  let p₀ := (R₀, x₀)
  let f (z : ((E →L[ℝ] F) × E) × Lie G) := z.1.1 (a.act (Lie.exp G z.2) z.1.2)
  have hd : ContDiff ℝ ∞ f :=
    contDiff_fst.fst.clm_apply (a.smooth_act.comp
      (((Lie.smooth_exp G).comp smooth_snd).prodMk smooth_fst.snd)).contDiff

  have hd' : HasStrictFDerivAt f (fderiv ℝ f (p₀,0)) (p₀,0) :=
    hd.hasStrictFDerivAt (by simp)
  have hvert : fderiv ℝ f (p₀,0) ∘L .inr ℝ _ _ = R₀ ∘L a.velocity x₀ :=
    (hd'.hasFDerivAt.comp _ ((hasFDerivAt_const p₀ (0 : Lie G)).prodMk (hasFDerivAt_id _))).unique
      (R₀.hasFDerivAt.comp _ (a.hasFDerivAt_velocity x₀))

  obtain ⟨K, v, hK, fd, hv, he⟩ :=
    parametric_columns S hS hd' _ (fun ξ => DFunLike.congr_fun hvert ξ)
      hf.isClosed_range hf.2
  have ht := hR.prodMk_nhds hx
  refine ⟨K, _, hK, fd, (Lie.tendsto_exp G).comp (hv.comp ht), ?_⟩
  rw [← show f (p₀,0) = R₀ x₀ by simp [f, p₀]]
  exact ht.eventually he

end Yamabe.Gauge.Regularity

end

end OAI
