module

public import OAI.NumberTheory.Langlands.IndSpec.CompactBanach
import OAI.NumberTheory.Langlands.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Projection in the compact model

Average over H=P∩K. Also recalls the density argument for simple tensors
in continuous functions C(K,V).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

namespace IndSpec.Geometry

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsTopologicalGroup G] [WeaklyLocallyCompactSpace M] [IsTopologicalGroup P]
  {s : IndSpec G P M} (d : s.Geometry)
  (τ : HilbRep M)
  [CompactSpace s.K] [CompactSpace s.H] [MeasurableSpace s.H] [BorelSpace s.H]


lemma integral_cont {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(X, E) => ∫ x, f x ∂μ) := by
  have hi (f : C(X, E)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm_sub, ← integral_sub (hi f) (hi g), dist_eq_norm_sub]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall (f-g).norm_coe_le_norm)

include d

/-- Project onto equivariant sections, by compact averaging. -/
public lemma projection :
    ∃ L : C(s.K, τ) →L[ℂ] s.onK τ,
      Function.Surjective L ∧ ∀ f k,
        (L f).val k =
          ∫ h : s.H, τ.ρ (s.proj h) (f ((s.incl h)⁻¹ * k)) ∂haarProb s.H := by
  let μ := haarProb s.H
  let A : C(C(s.K, τ) × s.K, C(s.H, τ)) :=
    ContinuousMap.curry ⟨fun z => τ.ρ (s.proj z.2) (z.1.1 ((s.incl z.2)⁻¹ * z.1.2)),
      τ.continuous_ρ_apply
        (d.proj.comp (continuous_subtype_val.comp continuous_snd))
        ((continuous_fst.comp continuous_fst).eval
          ((d.continuous_incl.comp continuous_snd).inv.mul
            (continuous_snd.comp continuous_fst)))⟩
  let F (f : C(s.K, τ)) (k : s.K) (h : s.H) := τ.ρ (s.proj h) (f ((s.incl h)⁻¹ * k))
  have hi f k : Integrable (F f k) μ :=
    (A (f,k)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let B : C(C(s.K, τ), C(s.K, τ)) :=
    ContinuousMap.curry ⟨fun z => ∫ h, F z.1 z.2 h ∂μ,
      (integral_cont μ).comp A.continuous⟩
  have e f k : B f k = ∫ h, F f k h ∂μ := rfl
  have hm f : B f ∈ s.onK τ := by
    rw [d.mem_onK]
    intro h k
    rw [e, e, ← integral_mul_left_eq_self _ h, ← (τ.ρ (s.proj h)).integral_comp_comm (hi f k)]
    simp only [F, Subgroup.coe_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rfl
  let L : C(s.K, τ) →L[ℂ] s.onK τ :=
    { toFun f := ⟨B f, hm f⟩
      cont := B.continuous.subtype_mk _
      map_add' f g := Subtype.ext (ContinuousMap.ext fun k => by
        change B (f+g) k = B f k + B g k
        rw [e, e, e, ← integral_add (hi f k) (hi g k)]
        simp only [F, ContinuousMap.add_apply, map_add])
      map_smul' c f := Subtype.ext (ContinuousMap.ext fun k => by
        change B (c • f) k = c • B f k
        rw [e, e, ← integral_smul]
        simp only [F, ContinuousMap.smul_apply, map_smul]) }
  refine ⟨L, fun f => ⟨f.val, Subtype.ext (ContinuousMap.ext fun k => ?_)⟩, e⟩
  change B f.val k = _
  have ec h : F f.val k h = f.val k := by
    dsimp only [F]; rw [← (d.mem_onK _).mp f.property h, mul_inv_cancel_left]
  rw [e]; simp [ec]

end IndSpec.Geometry

namespace IndSpec

open Finset

variable {X E ι : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Continuous functions on a compact space are approximable by sums of
φ(x) • v with v from an arbitrary dense set. -/
public lemma simple_induction (P : C(X, E) → Prop)
    (hclosed : IsClosed {f | P f}) (hz : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    {v : ι → E} (hd : DenseRange v)
    (hp : ∀ φ : C(X, ℂ), ∀ i, P ⟨fun x => φ x • v i, φ.continuous.smul continuous_const⟩)
    (f : C(X, E)) : P f := by
  classical
  apply hclosed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let U i := {x | dist (f x) (v i) < ε}
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_lt (f.continuous.dist continuous_const) continuous_const)
    (fun x _ => Set.mem_iUnion.mpr (hd.exists_dist_lt (f x) hε))
  let w i x := max 0 (ε - dist (f x) (v i))
  have cw i : Continuous (w i) :=
    continuous_const.max (continuous_const.sub (f.continuous.dist continuous_const))
  have hsum x : 0 < ∑ i ∈ t, w i x := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact sum_pos' (fun _ _ => le_max_left ..)
      ⟨i, hi, lt_of_lt_of_le (sub_pos.mpr hx) (le_max_right ..)⟩
  let a i x := w i x / (∑ j ∈ t, w j x)
  have ca i : Continuous (a i) :=
    (cw i).div (continuous_finsetSum _ fun _ _ => cw _) (fun x => (hsum x).ne')
  let φ i : C(X, ℂ) := ⟨fun x => a i x, Complex.continuous_ofReal.comp (ca i)⟩
  let g i : C(X, E) := ⟨fun x => φ i x • v i, (φ i).continuous.smul continuous_const⟩
  refine ⟨∑ i ∈ t, g i, sum_induction g P ha hz (fun i _ => hp (φ i) i),
    (ContinuousMap.dist_lt_iff hε).mpr (fun x => ?_)⟩
  rw [ContinuousMap.sum_apply, dist_comm]
  have hall : (∑ i ∈ t, a i x • if x ∈ U i then v i else f x) ∈ Metric.ball (f x) ε := by
    apply (convex_ball ..).sum_mem
    · intro i _; exact div_nonneg (le_max_left ..) (hsum x).le
    · unfold a; rw [← sum_div, div_self (hsum x).ne']
    · intro i _; rw [Metric.mem_ball, dist_comm]
      split
      · assumption
      · simpa using hε
  have he i : g i x = a i x • if x ∈ U i then v i else f x := by
    change (a i x : ℂ) • v i = _
    rw [Complex.coe_smul]
    split
    · rfl
    · rename_i hx
      have hw : w i x = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hx))
      simp [a, hw]
  simp_rw [he]
  exact hall

end IndSpec
end OAI.NumberTheory.Langlands
