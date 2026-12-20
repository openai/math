module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

/-
The extension from one variable in this file adapts Mathlib proofs,
modified here (notably for nonarchimedean fields).
Credits (LICENSE refers to the Mathlib LICENSE; Apache license text
also at repository root):

Mathlib.MeasureTheory.Measure.Lebesgue.Basic:
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Sébastien Gouëzel, Yury Kudryashov

Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar:
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Sébastien Gouëzel
 -/

open MeasureTheory MeasureTheory.Measure Metric Filter Set Module
open scoped Pointwise ENNReal NNReal

/-- Haar normalization condition on ground-field norm (for ℝ and ℚ_p). -/
class JacGround (𝕜 : Type) [NontriviallyNormedField 𝕜] : Prop where
  map_det {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E →ₗ[𝕜] E} (hf : LinearMap.det f ≠ 0) :
    Measure.map f μ = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • μ

instance : JacGround ℝ := ⟨by intros; apply map_linearMap_addHaar_eq_smul_addHaar; assumption⟩

section padic

variable {p : ℕ} [Fact p.Prime]

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

private theorem ball_count :
    μ (closedBall 0 1) = p * μ (closedBall 0 (p : ℝ)⁻¹) := by
  have hh (x : ℚ_[p]) : ‖x‖ < 1 ↔ x ∈ closedBall 0 (p : ℝ)⁻¹ := by
    simpa using Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0
  let S (i : ℕ) := (fun x : ℚ_[p] => x - i) ⁻¹' closedBall 0 (p : ℝ)⁻¹
  have hex (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ∃! i, i < p ∧ x ∈ S i := by
    simpa only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hh, S, mem_preimage,
      PadicInt.coe_sub, PadicInt.coe_natCast] using!
      PadicInt.existsUnique_mem_range ⟨x, h⟩
  have sub {x} {i} (h : x ∈ S i) : ‖x‖ ≤ 1 := by
    nth_rw 1 [← sub_add_cancel x i]
    refine (Padic.nonarchimedean ..).trans (max_le ((hh _).mpr h).le ?_)
    simpa using (show ‖(((i : ℤ_[p]) : ℚ_[p]))‖ ≤ 1 from (i : ℤ_[p]).2)
  have dj : Pairwise (Function.onFun Disjoint (fun i : Fin p => S i)) := by
    intro i j h
    exact disjoint_left.mpr fun {x} hi hj =>
      h (Fin.ext ((hex x (sub hi)).unique ⟨i.2, hi⟩ ⟨j.2, hj⟩))
  have union : closedBall 0 1 = ⋃ i : Fin p, S i := by
    ext x
    rw [mem_closedBall_zero_iff, mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨_,h⟩ => sub h⟩
    obtain ⟨i, hi, hs⟩ := (hex x h).exists
    exact ⟨⟨i, hi⟩, hs⟩
  rw [union, measure_iUnion dj (fun i =>
    measurableSet_closedBall.preimage (by fun_prop)), tsum_fintype]
  simp only [S, sub_eq_add_neg, measure_preimage_add_right]
  simp

include μ in
private theorem dist_char (x : ℚ_[p]ˣ) :
    distribHaarChar ℚ_[p] x = ‖(x : ℚ_[p])‖₊ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let P : ℚ_[p]ˣ := Units.mk0 p (Nat.cast_ne_zero.mpr hp.ne')
  let n := Padic.valuation (x : ℚ_[p])
  have un (a b : ℚ_[p]ˣ) (h : ‖(a : ℚ_[p])‖ = ‖(b : ℚ_[p])‖) :
      distribHaarChar ℚ_[p] a = distribHaarChar ℚ_[p] b := by
    apply distribHaarChar_eq_of_measure_smul_eq_mul
      (measure_closedBall_pos μ 0 zero_lt_one).ne'
      (isCompact_closedBall ..).measure_lt_top.ne
    rw [distribHaarChar_mul]
    change μ ((a : ℚ_[p]) • _) = μ ((b : ℚ_[p]) • _)
    rw [smul_closedBall' a.ne_zero, smul_closedBall' b.ne_zero, h, smul_zero, smul_zero]
  have N : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹ ^ n := by
    rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, zpow_neg, inv_zpow]
  have hP : distribHaarChar ℚ_[p] P = (p : ℝ≥0)⁻¹ := by
    apply distribHaarChar_eq_of_measure_smul_eq_mul
      (measure_closedBall_pos μ 0 zero_lt_one).ne'
      (isCompact_closedBall ..).measure_lt_top.ne
    change μ ((p : ℚ_[p]) • _) = _
    rw [smul_closedBall' (Nat.cast_ne_zero.mpr hp.ne'), smul_zero, Padic.norm_p, mul_one, ball_count]
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_natCast,
      ENNReal.inv_mul_cancel_left (by positivity) (by simp)]
  rw [un x (P ^ n) (by rw [N, Units.val_zpow_eq_zpow_val, norm_zpow]; simp [P, Padic.norm_p]),
    map_zpow, hP]
  apply NNReal.eq; simpa using N.symm

private theorem scale_base (a : ℚ_[p]) (ha : a ≠ 0) (s : Set ℚ_[p]) :
    ENNReal.ofReal ‖a‖ * μ ((a * ·) ⁻¹' s) = μ s := by
  let u := Units.mk0 a ha
  rw [show ENNReal.ofReal ‖a‖ = distribHaarChar ℚ_[p] u by rw [dist_char μ]; simp [u]; rfl,
    distribHaarChar_mul]
  rw [show u • ((a * ·) ⁻¹' s) = s from image_preimage_eq _ (by
    intro y; exact ⟨a⁻¹ * y, mul_inv_cancel_left₀ ha _⟩)]

end padic

section port

open Matrix

variable {p : ℕ} [Fact p.Prime]
  [MeasureSpace ℚ_[p]] [BorelSpace ℚ_[p]] [IsAddHaarMeasure (volume : Measure ℚ_[p])]
  {ι : Type} [Fintype ι]

private theorem smul_map_diagonal_volume_pi [DecidableEq ι] {D : ι → ℚ_[p]} (h : det (diagonal D) ≠ 0) :
    ENNReal.ofReal (norm (det (diagonal D))) • Measure.map (toLin' (diagonal D)) volume =
      volume := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  simp only [det_diagonal, Measure.coe_smul, smul_eq_mul, Pi.smul_apply]
  rw [Measure.map_apply _ (MeasurableSet.univ_pi hs)]
  swap; · exact Continuous.measurable (LinearMap.continuous_on_pi _)
  have :
    (Matrix.toLin' (diagonal D) ⁻¹' Set.pi Set.univ fun i : ι => s i) =
      Set.pi Set.univ fun i : ι => (D i * ·) ⁻¹' s i := by
    ext f
    simp only [LinearMap.coe_proj, smul_eq_mul, LinearMap.smul_apply, mem_univ_pi,
      mem_preimage, LinearMap.pi_apply, diagonal_toLin']
  have B : ∀ i, ENNReal.ofReal (norm (D i)) * volume ((D i * ·) ⁻¹' s i) = volume (s i) := by
    intro i
    have A : D i ≠ 0 := by
      simp only [det_diagonal, Ne] at h
      exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
    exact scale_base _ _ A _
  rw [this, volume_pi_pi, norm_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg (D i), ← Finset.prod_mul_distrib]
  simp only [B]

private theorem volume_preserving_transvectionStruct [DecidableEq ι] (t : TransvectionStruct ι ℚ_[p]) :
    MeasurePreserving (toLin' t.toMatrix) := by
  /- We use `lmarginal` to conveniently use Fubini's theorem.
    Along the coordinate where there is a shearing, it acts like a
    translation, and therefore preserves additive Haar. -/
  have ht : Measurable (toLin' t.toMatrix) :=
    (toLin' t.toMatrix).continuous_of_finiteDimensional.measurable
  refine ⟨ht, ?_⟩
  refine (pi_eq fun s hs ↦ ?_).symm
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ ↦ hs i
  simp_rw [← pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht, volume_pi]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with | mk t_i t_j t_hij t_c =>
  simp [transvection, single_mulVec, t_hij.symm, ← Function.update_add,
    lintegral_add_right_eq_self fun xᵢ ↦ indicator (univ.pi s) 1 (Function.update x t_i xᵢ)]

private theorem map_matrix_volume_pi_eq_smul_volume_pi [DecidableEq ι] {M : Matrix ι ι ℚ_[p]} (hM : det M ≠ 0) :
    Measure.map (toLin' M) volume = ENNReal.ofReal (norm (det M)⁻¹) • volume := by
  -- This follows from the cases we have already proved, of diagonal matrices and transvections,
  -- as these matrices generate all invertible matrices.
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    conv_rhs => rw [← smul_map_diagonal_volume_pi hD]
    rw [smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, inv_mul_cancel₀ hD, norm_one,
      ENNReal.ofReal_one, one_smul]
  · intro t
    simp_rw [Matrix.TransvectionStruct.det, _root_.inv_one, norm_one, ENNReal.ofReal_one, one_smul,
      (volume_preserving_transvectionStruct _).map_eq]
  · intro A B _ _ IHA IHB
    rw [toLin'_mul, det_mul, LinearMap.coe_comp, ← Measure.map_map, IHB, Measure.map_smul, IHA,
      smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_comm, mul_inv]
    all_goals
      first
      | exact (LinearMap.continuous_on_pi _).measurable
      | exact (LinearMap.continuous_on_pi _).measurable.aemeasurable

private theorem map_linearMap_volume_pi_eq_smul_volume_pi {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ι → ℚ_[p]}
    (hf : LinearMap.det f ≠ 0) : Measure.map f volume =
      ENNReal.ofReal (norm (LinearMap.det f)⁻¹) • volume := by
  classical
    -- this is deduced from the matrix case
    let M := LinearMap.toMatrix' f
    have A : LinearMap.det f = det M := by simp only [M, LinearMap.det_toMatrix']
    have B : f = toLin' M := by simp only [M, toLin'_toMatrix']
    rw [A, B]
    apply map_matrix_volume_pi_eq_smul_volume_pi
    rwa [A] at hf

private theorem map_linearMap_addHaar_pi_eq_smul_addHaar {ι : Type} [Finite ι] {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ι → ℚ_[p]}
    (hf : LinearMap.det f ≠ 0) (μ : Measure (ι → ℚ_[p])) [IsAddHaarMeasure μ] :
    Measure.map f μ = ENNReal.ofReal (norm (LinearMap.det f)⁻¹) • μ := by
  cases nonempty_fintype ι
  rw [isAddLeftInvariant_eq_smul μ volume, Measure.map_smul,
    map_linearMap_volume_pi_eq_smul_volume_pi hf, smul_comm]
  exact f.continuous_on_pi.measurable.aemeasurable

end port

instance (p : ℕ) [Fact p.Prime] : JacGround ℚ_[p] where
 map_det {E} _ _ _ _ _ μ _ {f} hf := by
  borelize ℚ_[p]
  let ν : Measure ℚ_[p] := addHaar
  let : MeasureSpace ℚ_[p] := ⟨ν⟩
  have : IsAddHaarMeasure (volume : Measure ℚ_[p]) := inferInstanceAs (IsAddHaarMeasure ν)
  let ι := Fin (finrank ℚ_[p] E)
  have : FiniteDimensional ℚ_[p] (ι → ℚ_[p]) := by infer_instance
  have : finrank ℚ_[p] E = finrank ℚ_[p] (ι → ℚ_[p]) := by simp [ι]
  have e : E ≃ₗ[ℚ_[p]] ι → ℚ_[p] := LinearEquiv.ofFinrankEq E (ι → ℚ_[p]) this
  obtain ⟨g, hg⟩ : ∃ g, g = (e : E →ₗ[ℚ_[p]] ι → ℚ_[p]).comp (f.comp (e.symm : (ι → ℚ_[p]) →ₗ[ℚ_[p]] E)) := ⟨_, rfl⟩
  have gdet : LinearMap.det g = LinearMap.det f := by rw [hg]; exact LinearMap.det_conj f e
  rw [← gdet] at hf ⊢
  have fg : f = (e.symm : (ι → ℚ_[p]) →ₗ[ℚ_[p]] E).comp (g.comp (e : E →ₗ[ℚ_[p]] ι → ℚ_[p])) := by
    ext x
    simp only [LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coe_comp,
      LinearEquiv.symm_apply_apply, hg]
  simp only [fg, LinearEquiv.coe_coe, LinearMap.coe_comp]
  have Ce : Continuous e := (e : E →ₗ[ℚ_[p]] ι → ℚ_[p]).continuous_of_finiteDimensional
  have Cg : Continuous g := LinearMap.continuous_of_finiteDimensional g
  have Cesymm : Continuous e.symm := (e.symm : (ι → ℚ_[p]) →ₗ[ℚ_[p]] E).continuous_of_finiteDimensional
  rw [← map_map Cesymm.measurable (Cg.comp Ce).measurable, ← map_map Cg.measurable Ce.measurable]
  have : IsAddHaarMeasure (map e μ) := (e : E ≃+ (ι → ℚ_[p])).isAddHaarMeasure_map μ Ce Cesymm
  have ecomp : e.symm ∘ e = id := by
    ext x; simp only [id, Function.comp_apply, LinearEquiv.symm_apply_apply]
  rw [map_linearMap_addHaar_pi_eq_smul_addHaar hf (map e μ), Measure.map_smul,
    map_map Cesymm.measurable Ce.measurable, ecomp, Measure.map_id]
  exact Cesymm.measurable.aemeasurable

theorem JacGround.image_det {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [JacGround 𝕜]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E →ₗ[𝕜] E} (hf : LinearMap.det f ≠ 0) (s : Set E) :
    μ (f '' s) = ENNReal.ofReal ‖LinearMap.det f‖ * μ s := by
  have h : MeasurableEmbedding f := (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  conv_rhs =>
    rhs
    rw [← preimage_image_eq s h.injective, ← h.map_apply, JacGround.map_det μ hf,
      Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_inv_cancel₀ hf,
    norm_one, ENNReal.ofReal_one, one_mul]

end OAI.NumberTheory.RankCircuits.LT.Geo
