module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Holomorphicity from a holomorphic Gram kernel

For a full-support finite measure and jointly continuous, suitably bounded
`F x z`, holomorphicity of the Gram kernel in its second variable implies
holomorphicity of `F x` for *every* `x` (not just almost surely).

The general lemma: sample functions lie in the compact-open closure of the
span of the kernel sections. On any compact set, a continuous linear
functional annihilating all sections induces a random variable with zero
second moment.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open UpperHalfPlane
open scoped Manifold

namespace Arch

namespace Gram

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

lemma compact_closure [CompactSpace Y] (V : Submodule ℂ C(Y,ℂ)) {F : X → C(Y,ℂ)}
    (cf : Continuous F) {C : ℝ} (bd : ∀ x, ‖F x‖ ≤ C)
    (hg : ∀ y, ∃ g ∈ V, ∀ t, g t = ∫ x, conj (F x y) * F x t ∂μ)
    (x₀ : X) :
    F x₀ ∈ closure (V : Set C(Y,ℂ)) := by
  let W := V.topologicalClosure
  have hW : IsClosed (W : Set C(Y,ℂ)) := V.isClosed_topologicalClosure
  change F x₀ ∈ W
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro L
  let A := L.comp W.mkQL
  change A (F x₀) = 0
  have hc : 0 ≤ C := (norm_nonneg _).trans (bd x₀)
  let B (D : C(Y,ℂ) →L[ℂ] ℂ) x := conj (D (F x)) • F x
  have db (D : C(Y,ℂ) →L[ℂ] ℂ) x : ‖D (F x)‖ ≤ ‖D‖ * C := D.le_opNorm_of_le (bd x)
  have bi (D) : Integrable (B D) μ := by
    refine .of_bound (Continuous.aestronglyMeasurable (by unfold B; fun_prop))
      (‖D‖ * C * C) (.of_forall fun x => ?_)
    unfold B
    rw [norm_smul, RCLike.norm_conj]
    exact mul_le_mul (db D x) (bd x) (norm_nonneg _) (by positivity)

  have van : (∫ x, B A x ∂μ) = 0 := by
    ext y
    obtain ⟨g,hg,e⟩ := hg y
    let D := ContinuousMap.evalCLM ℂ y (M := ℂ)
    have he : g = ∫ x, B D x ∂μ := by
      ext t
      rw [ContinuousMap.integral_apply (bi D), e t]
      rfl
    have za : A g = 0 := by
      have : W.mkQL g = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (subset_closure hg)
      rw [show A g = L (W.mkQL g) by rfl, this, map_zero]
    rw [he, ← A.integral_comp_comm (bi D)] at za
    rw [ContinuousMap.integral_apply (bi A)]
    simpa [B, D, mul_comm, ← integral_conj] using congrArg (conj) za
  have ha := congrArg A van
  rw [← A.integral_comp_comm (bi A), map_zero] at ha
  have idn (x) : A (B A x) = ((‖A (F x)‖^2:ℝ):ℂ) := by
    unfold B
    rw [map_smul, smul_eq_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have i := (A.integrable_comp (bi A)).re
  simp only [idn] at i
  simp only [idn, integral_complex_ofReal, Complex.ofReal_eq_zero] at ha
  by_contra h
  exact (integral_pos_of_integrable_nonneg_nonzero (by fun_prop) i
    (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))).ne' ha

lemma closure (V : Submodule ℂ C(Y,ℂ)) {F : X → C(Y,ℂ)}
    (cf : Continuous F)
    (bd : ∀ s, IsCompact s → ∃ C, ∀ x y, y ∈ s → ‖F x y‖ ≤ C)
    (hg : ∀ y, ∃ g ∈ V, ∀ t, g t = ∫ x, conj (F x y) * F x t ∂μ)
    (x₀ : X) :
    F x₀ ∈ closure (V : Set C(Y,ℂ)) := by
  rw [mem_closure_iff_frequently,
    (nhds_basis_uniformity' Metric.uniformity_basis_dist.compactConvergenceUniformity).frequently_iff]
  rintro ⟨s,ε⟩ ⟨hs,he⟩
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let r := ContinuousMap.compCLM ℂ ℂ (⟨_,continuous_subtype_val⟩ : C(s,Y))
  obtain ⟨C,hC⟩ := bd s hs
  have br (x) : ‖r (F x)‖ ≤ |C| :=
    (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun y => (hC x y y.2).trans (le_abs_self C)
  have cl := compact_closure μ (V.map r.toLinearMap) (r.continuous.comp cf) br (fun y => by
    obtain ⟨g,hg,e⟩ := hg y
    exact ⟨r g,⟨g,hg,rfl⟩,fun t => e t⟩) x₀
  obtain ⟨_,⟨g,hg,rfl⟩,h⟩ := Metric.mem_closure_iff.mp cl ε he
  exact ⟨g,fun y hy => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist ⟨y,hy⟩) h,hg⟩

lemma holo {q : Y → ℍ} {s : ℍ → Y} (cq : Continuous q) (cs : Continuous s)
    (e : ∀ z, q (s z) = z)
    {F : X → Y → ℂ} (cf : Continuous (Function.uncurry F))
    (bd : ∀ k, IsCompact k → ∃ C, ∀ x y, y ∈ k → ‖F x y‖ ≤ C)
    (hg : ∀ y, ∃ g : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      ∀ t, (∫ x, conj (F x y) * F x t ∂μ) = g (q t)) (x : X) :
    ∃ g : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ ∀ y, F x y = g (q y) := by
  let V : Submodule ℂ C(Y,ℂ) :=
    { carrier := {f | DifferentiableOn ℂ ((f ∘ s) ∘ ofComplex) {z | 0 < z.im} ∧
        ∀ y, f y = f (s (q y))}
      add_mem' := fun h k => ⟨h.1.add k.1, fun y => congrArg₂ (· + ·) (h.2 y) (k.2 y)⟩
      zero_mem' := ⟨differentiableOn_const 0,fun _ => rfl⟩
      smul_mem' := fun c _ h => ⟨(differentiableOn_const c).mul h.1,
        fun y => congrArg (c * ·) (h.2 y)⟩ }
  let f := ContinuousMap.curry ⟨_,cf⟩
  let p := 𝓝[(V : Set C(Y,ℂ))] (f x)
  have : p.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (closure μ V f.continuous bd (fun y => by
    obtain ⟨g,h,t⟩ := hg y
    refine ⟨⟨_, h.continuous.comp cq⟩,⟨UpperHalfPlane.mdifferentiable_iff.mp ?_,
      fun u => congrArg g (e (q u)).symm⟩, fun _ => (t _).symm⟩
    change MDifferentiable _ _ (fun z => g (q (s z)))
    simpa only [e]) x)
  have ti : Tendsto id p (𝓝 (f x)) := tendsto_id.mono_left nhdsWithin_le_nhds
  let r := ContinuousMap.compCLM ℂ ℂ (⟨s,cs⟩ : C(ℍ,Y))
  have t := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((r.continuous.tendsto _).comp ti)
  refine ⟨r (f x), UpperHalfPlane.mdifferentiable_iff.mpr ?_, fun y => ?_⟩
  · exact (t.tendstoLocallyUniformlyOn.comp ofComplex (mapsTo_univ _ _) (fun _ h =>
      (mdifferentiableAt_ofComplex h).continuousAt.continuousWithinAt)).differentiableOn
      (eventually_mem_nhdsWithin.mono fun _ hf => hf.1)
      isOpen_upperHalfPlaneSet
  · exact (isClosed_eq (continuous_eval_const y) (continuous_eval_const (s (q y)))).mem_of_tendsto ti
      (eventually_mem_nhdsWithin.mono fun _ hf => hf.2 y)

end Gram
end Arch
end OAI.NumberTheory.RankCircuits.LT
