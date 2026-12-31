module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Slots
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Probe
public import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Mean
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Energy

/-!
# Extracting mode vectors from slot density data

Final analytic step, from post-gauge data. The application will use
densities in an ambient height and the natural isometry into that
space from horizontal height.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open TimeGroup _root_.MeasureTheory Filter Set
open scoped Analysis.Langlands.Frobenius InnerProductSpace Topology

variable {G a d V H : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : HilbRep (TimeGroup G)}

/-- Scaled right action, landing in the ambient space. -/
def scaled (i : D →ₗᵢ[ℝ] H) (z : TimeGroup G) : D →L[ℝ] H :=
  √(scale z) • i.toContinuousLinearMap.comp ((D.ρ z⁻¹).restrictScalars ℝ)

theorem scaled_apply (i : D →ₗᵢ[ℝ] H) (z) (x) :
    scaled i z x = √(scale z) • i (D.ρ z⁻¹ x) := rfl

@[simp] theorem scaled_one (i : D →ₗᵢ[ℝ] H) (x) : scaled i 1 x = i x := by simp [scaled_apply]

variable [Fintype d] {p : TimeMode G} (e : V →ₗᵢ[ℝ] H) (i : D →ₗᵢ[ℝ] H)

theorem attains_of_limit (hD : D.Unitary) (C : Columns p d V)
    (hc : LinearIndependent ℝ fun j => C j 1)
    (hv : ∀ j, ∃ x : D, ∀ z, scaled i z x = e (C j (p.S z))) :
    D.Attains p (Fintype.card d) := by
  choose x hx using hv
  have hx0 j : i (x j) = e (C j 1) := by simpa using hx j 1
  have hxρ j z : i (D.ρ z⁻¹ (x j)) = e (C j (p.ρ z)) := by
    apply smul_right_injective H (Real.sqrt_pos.2 (scale_pos z)).ne'
    simpa [scaled_apply, TimeMode.S_apply] using hx j z
  refine ⟨d, inferInstance, x, le_rfl, ?_, fun j => ?_⟩
  · apply LinearIndependent.of_comp i.toLinearMap
    simpa [Function.comp_def, hx0] using hc.map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
  · refine ⟨((innerSL ℝ) (C j 1)).toLinearMap.comp (C j).toLinearMap, fun z => ?_⟩
    let u : D →ₗᵢ[ℝ] D :=
      ⟨((D.ρ z⁻¹).restrictScalars ℝ).toLinearMap, hD z⁻¹⟩
    let := InnerProductSpace.rclikeToReal ℂ D
    change ⟪x j, D.ρ z (x j)⟫_ℝ = ⟪C j 1, C j (p.ρ z)⟫_ℝ
    rw [← e.inner_map_map, ← hx0, ← hxρ, i.inner_map_map,
      ← real_inner_comm (x j) (D.ρ z⁻¹ (x j)), ← u.inner_map_map]
    have h : u (D.ρ z (x j)) = x j := by
      change ((D.ρ z⁻¹) * D.ρ z) (x j) = _
      simp [← map_mul]
    rw [h]
    rfl

section
omit [Fintype d]

/-- Ungauged columns from a label consisting of raw columns and gauge. -/
def coord (a : Columns p d V × Rotation V) (j : d) : p.Mat →L[ℝ] V :=
  a.2⁻¹.clm.comp (a.1 j)

theorem coord_apply (a : Columns p d V × Rotation V) (j : d) (x) :
    coord a j x = a.2⁻¹ (a.1 j x) := rfl

@[fun_prop] theorem continuous_coord (j : d) :
    Continuous fun a : Columns p d V × Rotation V => coord a j := by
  exact (Rotation.continuous_clm.comp continuous_snd.inv).clm_comp
    ((continuous_apply j).comp continuous_fst)

end

variable [FiniteDimensional ℝ V]

/-- Predictions for the translates of a density. -/
structure Predict (μ : Measure (Columns p d V × Rotation V)) (j : d)
    (mat : TimeGroup G → p.Mat) (moment : TimeGroup G → ℝ)
    (v : Columns p d V × Rotation V → D) : Prop where
  mem : MemLp v 2 μ
  cost z : (∫ a, ‖scaled i z (v a)‖ ^ 2 ∂μ) ≤
    moment z * ∫ a, ‖coord a j 1‖ ^ 2 ∂μ
  corr z : (∫ a, ⟪coord a j (mat z), coord a j (p.S z)⟫_ℝ ∂μ) ≤
    ∫ a, ⟪scaled i z (v a), e (coord a j (p.S z))⟫_ℝ ∂μ


lemma compact_memLp {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [NormedAddCommGroup E] [SecondCountableTopology E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → E} (hf : Continuous f)
    {K : Set Ω} (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) :
    MemLp f 2 μ := by
  obtain ⟨c, hc⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable c (hm.mono hc)

theorem attains_of_predict (hD : D.Unitary)
    {K : Set (Columns p d V)} (hk : GoodColumns K)
    {mat : ℕ → TimeGroup G → p.Mat} {moment : ℕ → TimeGroup G → ℝ}
    (ht : ∀ z, Tendsto (fun n => mat n z) atTop (𝓝 (p.S z)))
    (hm : ∀ z, Tendsto (fun n => moment n z) atTop (𝓝 (scale z)))
    {μ : ℕ → Measure (Columns p d V × Rotation V)} [∀ n, IsProbabilityMeasure (μ n)]
    (hs : ∀ n, ∀ᵐ a ∂μ n, a.1 ∈ K)
    {v : ℕ → d → Columns p d V × Rotation V → D}
    (hv : ∀ n j, Predict e i (μ n) j (mat n) (moment n) (v n j)) :
    D.Attains p (Fintype.card d) := by
  let L := K ×ˢ (univ : Set (Rotation V))
  have hL : IsCompact L := hk.compact.prod isCompact_univ
  have hμ (n) : ∀ᵐ a ∂μ n, a ∈ L := (hs n).mono fun _ h => ⟨h, trivial⟩
  have ic n j z : MemLp (fun a => coord a j z) 2 (μ n) :=
    compact_memLp (by fun_prop) hL (hμ n)
  have iv n z j : MemLp (fun a => scaled i z (v n j a)) 2 (μ n) :=
    (scaled i z).comp_memLp' (hv n j).mem
  have hi : Isometry (scaled i 1) := by
    simpa only [show ⇑(scaled i 1) = i by ext; simp] using i.isometry
  obtain ⟨a, ha, hx⟩ := select (fun a z j => e (coord a j (p.S z))) hL
    (fun z j => Continuous.continuousOn (by fun_prop))
    (fun z => scaled i z) (fun z => (scaled i z).continuous) ⟨1, hi⟩
    (l := atTop) (fun _ a => a) v hμ
    (fun n z j => integrable_sq ((iv n z j).sub
      (e.toContinuousLinearMap.comp_memLp' (ic n j _)))) (by
        intro z j
        refine mse_tendsto (z₁ := 1) e (ht z) (hm z)
          (hL.image (continuous_coord j)) ?_ _ (fun _ a => coord a j)
          (fun n => iv n z j) (fun n => ic n j)
          (fun n => (hμ n).mono fun _ h => mem_image_of_mem _ h)
          (fun n => (hv n j).cost z) (fun n => (hv n j).corr z)
        rintro _ ⟨a, ha, rfl⟩
        simpa [coord_apply] using hk.law a.1 ha.1 j z)
  refine attains_of_limit e i hD _ ?_ hx
  simpa [coord_apply, Function.comp_def] using
    (hk.ind a.1 ha.1).map' a.2⁻¹.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr a.2⁻¹.injective)


variable [MeasurableSpace V] [BorelSpace V] [Fintype a]

theorem corr_of_mixed
    {μ : Measure (Columns p d V × Rotation V)}
    {ν : Measure ((a → V) × Rotation V)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∃ K, IsCompact K ∧ ∀ᵐ y ∂μ, y.1 ∈ K)
    (hν : ∃ K, IsCompact K ∧ ∀ᵐ y ∂ν, y.1 ∈ K)
    (hsp : ∀ᵐ y ∂ν, Submodule.span ℝ (range y.1) = ⊤)
    {v : Columns p d V × Rotation V → H} (iv : MemLp v 2 μ)
    (j : d) (m b : p.Mat)
    (hm : ∀ (x : a → ℤ) s, MeasurableSet s →
      let r := fun k => (x k : ℝ)
      (∫ y in rel ⁻¹' s, ⟪v y.1, e (sample y.2 r)⟫_ℝ ∂(μ.prod ν)) =
        ∫ y in rel ⁻¹' s, ⟪coord y.1 j m, sample y.2 r⟫_ℝ ∂(μ.prod ν)) :
    (∫ y, ⟪coord y j m, coord y j b⟫_ℝ ∂μ) ≤ ∫ y, ⟪v y, e (coord y j b)⟫_ℝ ∂μ := by
  refine corr (B := fun k y => sample y (probe k)) e m b iv ?_ ?_
    (hsp.mono fun _ h => denseRange_sample_probe h) measurable_rel ?_ ?_
  · obtain ⟨_, hk, hy⟩ := hμ
    intro x
    exact compact_memLp (by fun_prop) (hk.prod isCompact_univ) (hy.mono fun _ h => ⟨h, trivial⟩)
  · obtain ⟨_, hk, hy⟩ := hν
    intro k
    exact compact_memLp (by fun_prop) (hk.prod isCompact_univ) (hy.mono fun _ h => ⟨h, trivial⟩)
  · intro k
    refine ⟨fun y => ‖y.1.1 j b + y.2.clm (rowEval y.1.2 (probe k))‖, ?_, ?_⟩
    · apply Continuous.measurable
      refine Continuous.norm (Continuous.add (by fun_prop)
        ((Rotation.continuous_clm.comp continuous_snd).clm_apply (by fun_prop)))
    · exact Eventually.of_forall fun _ => (rel_norm ..).symm
  · intro k s hs
    simp_rw [probe, map_smul, real_inner_smul_right, integral_const_mul]
    rw [hm _ _ hs]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

