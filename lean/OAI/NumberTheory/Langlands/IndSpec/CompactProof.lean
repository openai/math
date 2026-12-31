module

public import OAI.NumberTheory.Langlands.IndSpec.CompactBanach
public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI

import OAI.NumberTheory.Langlands.IndSpec.CompactIso
import OAI.NumberTheory.Langlands.IndSpec.SectionInner
import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.HilbRep.Completion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Compact-model induction: proof
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

/-! Norm majorization by automorphic half densities -/

namespace OAI.NumberTheory.Langlands.IndSpec.Geometry

open scoped Pointwise

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsTopologicalGroup G]
  {s : IndSpec G P M} (d : s.Geometry) (τ : HilbRep M)

include d

lemma weight {A : Set G} (hA : IsCompact A) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : s.sections τ, ∃ w : G → ℝ,
      Continuous w ∧
      (∀ p x, w (s.emb p * x) = s.half p * w x) ∧
      (∀ k : s.K, 0 ≤ w k ∧ w k ≤ C * ‖f.val k‖) ∧
      ∀ x ∈ A, ‖f.val x‖ ≤ C * w x := by
  let B : Set G := (s.K : Set G) ∪
    ((fun z : G × G => z.1 / z.2) '' (A ×ˢ (s.K : Set G)))
  have hB : IsCompact B :=
    d.isCompact.union ((hA.prod d.isCompact).image (continuous_fst.div' continuous_snd))
  obtain ⟨C', h⟩ := τ.bound_of_isCompact ((d.emb.isCompact_preimage hB).image d.proj)
  let C := max 1 C'
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨C, hC, fun f => ?_⟩
  have bound p x (hp : s.emb p ∈ B) :
      ‖f.val (s.emb p * x)‖ ≤ s.half p * (C * ‖f.val x‖) := by
    rw [f.property.2, norm_smul, Complex.norm_of_nonneg (d.half_pos p).le]
    apply mul_le_mul_of_nonneg_left _ (d.half_pos p).le
    exact (τ.ρ (s.proj p)).le_of_opNorm_le ((h _ ⟨p, hp, rfl⟩).trans (le_max_right ..)) _
  let := d.compact_H
  let F : C(s.K, C(s.H, τ)) := ContinuousMap.curry
    ⟨fun z => f.val (s.emb z.2 * z.1), f.property.1.comp
      ((d.emb.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst))⟩
  have inv (h : s.H) (k : s.K) : ‖F (s.incl h * k)‖ = ‖F k‖ := by
    have e (x : s.H) : F (s.incl h * k) x = F k (x * h) := by
      change f.val (s.emb x * (s.emb h * k)) = f.val (s.emb (x * h : P) * k)
      rw [map_mul, mul_assoc]
    apply le_antisymm <;> apply ContinuousMap.norm_le_of_nonempty _ |>.mpr <;> intro x
    · rw [e]
      exact ContinuousMap.norm_coe_le_norm ..
    · rw [← div_mul_cancel x h, ← e]
      exact ContinuousMap.norm_coe_le_norm ..
  obtain ⟨w, cw, ew⟩ := d.glue (fun p k => s.half p * ‖F k‖)
    ((d.half.comp continuous_fst).mul (F.continuous.comp continuous_snd).norm)
    (fun p h k => by rw [map_mul, d.half_H, mul_one, inv])
  refine ⟨w, cw, fun p x => ?_, fun k => ?_, fun x hx => ?_⟩
  · obtain ⟨q, k, rfl⟩ := d.factorization x
    rw [← mul_assoc, ← map_mul, ew, map_mul, ew, mul_assoc]
  · rw [show w k = ‖F k‖ by simpa using ew 1 k]
    refine ⟨norm_nonneg _, (ContinuousMap.norm_le_of_nonempty _).mpr fun h => ?_⟩
    simpa only [d.half_H, one_mul] using! bound h k (Or.inl h.property)
  · obtain ⟨p, k, rfl⟩ := d.factorization x
    refine (bound p k (Or.inr ⟨(_,k), ⟨hx, k.property⟩, mul_div_cancel_right ..⟩)).trans ?_
    rw [ew, mul_left_comm]
    have : ‖f.val k‖ ≤ ‖F k‖ := by
      simpa [show F k 1 = f.val (s.emb 1 * k) by rfl] using (F k).norm_coe_le_norm 1
    gcongr
    exact (d.half_pos p).le

end OAI.NumberTheory.Langlands.IndSpec.Geometry

/-! Construction -/

namespace OAI.NumberTheory.Langlands.IndSpec

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  (s : IndSpec G P M) (τ : HilbRep M)

section Integral

variable [CompactSpace s.K] [MeasurableSpace s.K] [BorelSpace s.K]

private abbrev core : PreInnerProductSpace.Core ℂ (s.sections τ) where
  inner f g := ∫ k : s.K, ⟪f.val k, g.val k⟫_ℂ ∂haarProb s.K
  conj_inner_symm := by
    intro f g
    rw [← integral_conj]
    simp_rw [inner_conj_symm]
  re_inner_nonneg := by
    intro f
    rw [re_inner_integral]
    exact integral_nonneg fun _ => sq_nonneg _
  add_left := by
    intro f g h
    simp only [Submodule.coe_add, Pi.add_apply, inner_add_left]
    exact integral_add (integrable_inner _ _) (integrable_inner _ _)
  smul_left := by
    intro f g r
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, inner_smul_left]
    exact integral_const_mul ..

omit [TopologicalSpace M] in
private lemma weight_integral (hs : s.HasShift) {w : G → ℝ} (hc : Continuous w)
    (hw : ∀ p x, w (s.emb p * x) = s.half p * w x) (g : G) :
    (∫ k : s.K, w (k * g) ^ 2 ∂haarProb s.K) = ∫ k : s.K, w k ^ 2 ∂haarProb s.K := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  let F (x : G) := ((w x ^ 2 : ℝ) : ℂ)
  rw [← kMean_eq s (fun x => F (x * g)), ← kMean_eq s F]
  have cF : Continuous F := Complex.continuous_ofReal.comp (hc.pow 2)
  exact hs cF (fun p x => by simp [F, hw, mul_pow]) g

private lemma hb [TopologicalSpace P] [LocallyCompactSpace G]
    (d : s.Geometry) (hs : s.HasShift) (g : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 g, ∀ f : s.sections τ,
      (∫ k : s.K, ‖f.val (k * x)‖ ^ 2 ∂haarProb s.K) ≤
      C * ∫ k : s.K, ‖f.val k‖ ^ 2 ∂haarProb s.K := by
  obtain ⟨A, hA, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨C, hC, h⟩ := d.weight τ
    ((d.isCompact.prod hA).image (continuous_fst.mul continuous_snd))
  refine ⟨C ^ 2 * C ^ 2, by positivity, ?_⟩
  filter_upwards [hg] with x hx f
  obtain ⟨w, cw, hw, wk, wx⟩ := h f
  have cx : Continuous (fun k : s.K => k * x) := continuous_subtype_val.mul continuous_const
  calc
    _ ≤ C ^ 2 * ∫ k : s.K, w (k * x) ^ 2 ∂haarProb s.K := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact integrable_k ((f.property.1.comp cx).norm.pow 2)
      · exact integrable_k (continuous_const.mul ((cw.comp cx).pow 2))
      · intro k
        dsimp only
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (wx _ ⟨(k,x), ⟨k.property, hx⟩, rfl⟩) _
    _ ≤ _ := by
      rw [s.weight_integral hs cw hw, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← integral_const_mul]
      apply integral_mono
      · exact integrable_k ((cw.comp continuous_subtype_val).pow 2)
      · exact integrable_k
          (continuous_const.mul ((f.property.1.comp continuous_subtype_val).norm.pow 2))
      · intro k
        dsimp only
        rw [← mul_pow]
        exact pow_le_pow_left₀ (wk k).1 (wk k).2 _

private lemma re_core (f : s.sections τ) :
    ((s.core τ).inner f f).re = ∫ k : s.K, ‖f.val k‖ ^ 2 ∂haarProb s.K :=
  re_inner_integral f

end Integral

section Model

variable [TopologicalSpace P] [LocallyCompactSpace G] [FirstCountableTopology G]

private lemma model (d : s.Geometry) (hs : s.HasShift) :
    s.CompactModel τ (s.ind τ) (s.encode τ) := by
  let := d.compact
  let := borel s.K
  let : BorelSpace s.K := ⟨rfl⟩
  obtain ⟨π, j, hd, ha, hi⟩ := HilbRep.exists_completion (s.shift τ) (s.core τ) (by
    intro f g
    simp_rw [re_core]
    have c : Continuous (Function.uncurry
        (fun x (k : s.K) => ‖(s.shift τ x f - g).val k‖ ^ 2)) :=
      ((f.property.1.comp ((continuous_subtype_val.comp continuous_snd).mul
        continuous_fst)).sub (g.property.1.comp
          (continuous_subtype_val.comp continuous_snd))).norm.pow 2
    simpa using continuous_parametric_integral_of_continuous (μ := haarProb s.K)
      c isCompact_univ) (by
    simp_rw [re_core, shift_apply]
    exact s.hb τ d hs)
  have e : ∃ π, ∃ j, s.CompactModel τ π j := by
    refine ⟨π, j, hd, fun f g => ?_, fun x f g h => ?_⟩
    · rw [kMean_eq]; exact hi f g
    · rw [ha, show g = s.shift τ x f from Subtype.ext (funext h)]
  have e' : ∃ j, s.CompactModel τ (s.ind τ) j := by
    rw [ind, dite_eq_left e]
    exact e.choose_spec
  rw [encode, dite_eq_left e']
  exact e'.choose_spec

/-- Existence and properties of compact-model induction. -/
public theorem Geometry.compactSound {s : IndSpec G P M} (d : s.Geometry)
    (hs : s.HasShift) : s.CompactSound := by
  let := d.compact
  refine {
    compact := d.compact
    factorization := d.factorization
    half_pos := d.half_pos
    kMean_shift := fun h => hs h
    compactModel := fun τ => s.model τ d hs
    encode_injective := fun τ => (s.model τ d hs).injective d.factorization
    ind_isIso := fun h => (s.model _ d hs).isIso (s.model _ d hs) h
    ind_unitary := ?_
  }
  intro τ hπ g v
  have h := s.model τ d hs
  refine h.dense.induction_on v (isClosed_eq (((s.ind τ).ρ g).continuous.norm)
    continuous_norm) fun f => ?_
  rw [← h.shift, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    h.inner_eq, h.inner_eq]
  simp only [shift_apply]
  rw [hs (f.property.1.inner f.property.1) (sections_inner_transforms hπ f f)]

end Model
end OAI.NumberTheory.Langlands.IndSpec
