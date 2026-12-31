module

public import Mathlib.MeasureTheory.Group.Integral
public import OAI.NumberTheory.Langlands.Iw2.Operators

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A corridor in GL₂

We take a test on GL₂ supported on a finite set of Iwahori cosets along the
monomial normalizer, with alternating signs. This gives an approximate
eigenvector with eigenvalue −1 for `t`, having no spherical component.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Iw2

open MGL Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "G" => MGL 2 K
local notation "L" => maxK 2 K
local notation "ϖ" => uniformizer K
local notation "q" => resCard K

private def spike (g : G) : G → ℂ :=
  {x | g⁻¹ * x ∈ I K}.indicator (fun _ => 1)

private lemma spike_apply (g x : G) :
    spike g x = if g⁻¹ * x ∈ I K then 1 else 0 := by
  simp [spike, Set.indicator_apply]

private lemma spike_right (g x : G) {h : G} (hh : h ∈ I K) :
    spike g (x * h) = spike g x := by
  rw [spike_apply, spike_apply]
  apply if_congr _ rfl rfl
  rw [← mul_assoc, Subgroup.mul_mem_cancel_right _ hh]

private lemma spike_support (g : G) :
    Continuous (spike g) ∧ HasCompactSupport (spike g) := by
  let s := {x | g⁻¹ * x ∈ I K}
  have hs : IsCompact s :=
    (Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr (compact_I K)
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_), HasCompactSupport.intro hs ?_⟩
  · refine continuousAt_const (y := spike g x) |>.congr ?_
    filter_upwards [((open_I K).preimage (Homeomorph.mulLeft x⁻¹).continuous).mem_nhds
      (show x⁻¹ * x ∈ I K by simp)] with y hy
    simpa using (spike_right g x (show x⁻¹ * y ∈ I K from hy)).symm
  · intro x hx
    exact Set.indicator_of_notMem hx _

variable (K)

private def walk (i j : ℕ) : Bool → G
  | false => diag2 (ϖ ^ i) (ϖ ^ j)
  | true => diag2 (ϖ ^ i) (ϖ ^ j) * w K

private def stripTest (N : ℕ) : G → ℂ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    (spike (walk K i j false) - spike (walk K i j true))

private lemma strip_support (N : ℕ) :
    Continuous (stripTest K N) ∧ HasCompactSupport (stripTest K N) := by
  unfold stripTest
  let p := fun f : G → ℂ => Continuous f ∧ HasCompactSupport f
  have hp : ∀ f g, p f → p g → p (f + g) :=
    fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩
  have hz : p 0 := ⟨continuous_const, .zero⟩
  exact Finset.sum_induction _ p hp hz fun i _ =>
    Finset.sum_induction _ p hp hz fun j _ =>
      ⟨(spike_support _).1.sub (spike_support _).1,
       (spike_support _).2.sub (spike_support _).2⟩

variable {K}

private lemma strip_right (N : ℕ) (x : G) {h : G} (hh : h ∈ I K) :
    stripTest K N (x * h) = stripTest K N x := by
  simp [stripTest, spike_right _ _ hh]

private lemma walk_size (i j : ℕ) (b : Bool) (l : Fin 2) :
    rowSize ((walk K i j b).val l) =
      ‖(ϖ : K)‖ ^ (if l = 0 then i else j) := by
  have h : rowSize ((diag2 (ϖ ^ i) (ϖ ^ j)).val l) =
      ‖(ϖ : K)‖ ^ (if l = 0 then i else j) := by
    have he : (diag2 (ϖ ^ i) (ϖ ^ j)).val l =
        Pi.single l ((ϖ : K) ^ (if l = 0 then i else j)) := by
      ext k
      fin_cases l <;> fin_cases k <;> simp [diag2_val]
    rw [he, rowSize_single, norm_pow]
  cases b
  · exact h
  · exact (mem_maxK.mp (show w K ∈ L from long_mem_maxK) _).trans h

private lemma walk_eq {i j i' j' : ℕ} {b b' : Bool} :
    (walk K i j b)⁻¹ * walk K i' j' b' ∈ I K ↔ i = i' ∧ j = j' ∧ b = b' := by
  constructor
  · intro h
    have hl (l : Fin 2) :
        rowSize ((walk K i' j' b').val l) = rowSize ((walk K i j b).val l) := by
      simpa only [mul_inv_cancel_left] using
        (show rowSize ((walk K i j b * ((walk K i j b)⁻¹ * walk K i' j' b')).val l) = _
          from mem_maxK.mp (I_le K h) _)
    simp only [walk_size] at hl
    have hm :=
      (pow_right_strictAnti₀ (norm_pos_iff.mpr (ϖ).ne_zero) (norm_uniformizer_lt_one K)).injective
    obtain rfl : i = i' := hm (hl 0).symm
    obtain rfl : j = j' := hm (hl 1).symm
    have hw : w K ∉ I K := by simp [mem_I, w_val]
    cases b <;> cases b' <;> try exact ⟨rfl, rfl, rfl⟩
    · rw [walk, walk, inv_mul_cancel_left] at h; contradiction
    · rw [walk, walk, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, w_inv] at h; contradiction
  · rintro ⟨rfl, rfl, rfl⟩; simp

private lemma strip_walk (N i j : ℕ) (b : Bool) :
    stripTest K N (walk K i j b) =
      if i < N then (if j < N then (if b then -1 else 1) else 0) else 0 := by
  simp only [stripTest, Finset.sum_apply, Pi.sub_apply, spike_apply, walk_eq]
  cases b <;> simp [ite_and, Finset.sum_ite_irrel]
  split_ifs <;> simp

private lemma strip_zero [Fintype (resField K)] (N : ℕ) (x : G) :
    ∑ z, stripTest K N (x * coset z) = 0 := by
  have s (g : G) :
      ∑ z, spike g (x * coset z) = if x⁻¹ * g ∈ L then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨z, hz⟩ := exists_coset h
      rw [Fintype.sum_eq_single z]
      · rw [spike_apply, ite_eq_left]
        simpa [mul_assoc] using (I K).inv_mem hz
      · intro y hy
        rw [spike_apply, ite_eq_right]
        intro hc
        apply hy
        exact (coset_inj (by simpa [mul_assoc] using (I K).mul_mem hz hc)).symm
    · rename_i h
      apply Finset.sum_eq_zero
      intro z _
      rw [spike_apply, ite_eq_right]
      intro hc
      apply h
      simpa [mul_assoc] using (L).mul_mem (coset_mem z) ((L).inv_mem (I_le K hc))
  simp only [stripTest, Finset.sum_apply, Pi.sub_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_sub_distrib, s, s, sub_eq_zero, walk, walk, ← mul_assoc]
  simp only [Subgroup.mul_mem_cancel_right _ (show w K ∈ L from long_mem_maxK)]

open _root_.MeasureTheory
open scoped ComplexConjugate

variable [MeasurableSpace K] [BorelSpace K]
  (μ : Measure (MGL 2 K)) [Measure.IsHaarMeasure μ]

private lemma integral_spike (g : G) (f : G → ℂ)
    (hf : ∀ x y, y ∈ I K → f (x * y) = f x) :
    ∫ x, conj (spike g x) * f x ∂μ = μ.real (I K) • f g := by
  rw [← integral_mul_left_eq_self _ g]
  have he : (fun x => conj (spike g (g * x)) * f (g * x)) =
      (I K : Set G).indicator (fun _ => f g) := by
    funext x
    by_cases hx : x ∈ I K
    · simp [spike_apply, hx, hf _ _ hx]
    · simp [spike_apply, hx]
  rw [he, integral_indicator (compact_I K).measurableSet, setIntegral_const]

private lemma strip_integral (N : ℕ) (f : G → ℂ) (hc : Continuous f)
    (hf : ∀ x y, y ∈ I K → f (x * y) = f x) :
    ∫ x, conj (stripTest K N x) * f x ∂μ =
      (μ.real (I K) : ℂ) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (f (walk K i j false) - f (walk K i j true)) := by
  have hi (g : G) : Integrable (fun x => conj (spike g x) * f x) μ :=
    ((spike_support g).1.star.mul hc).integrable_of_hasCompactSupport
      (((spike_support g).2.comp_left (map_zero (starRingEnd ℂ))).mul_right)
  simp only [stripTest, Finset.sum_apply, Pi.sub_apply, map_sum, map_sub, Finset.sum_mul, sub_mul]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_sub (hi _) (hi _), integral_spike μ _ f hf, integral_spike μ _ f hf,
        mul_sub, Complex.real_smul, Complex.real_smul]
    · exact fun _ _ => (hi _).sub (hi _)
  · exact fun _ _ => integrable_finsetSum _ fun _ _ => (hi _).sub (hi _)

private lemma strip_mass (N : ℕ) :
    ∫ x, conj (stripTest K N x) * stripTest K N x ∂μ =
      2 * μ.real (I K) * N ^ 2 := by
  rw [strip_integral μ N _ (strip_support K N).1 (fun x y => strip_right N x)]
  rw [Finset.sum_congr (g := fun _ => (N : ℂ) * 2) rfl]
  swap
  · intro i hi
    rw [Finset.sum_congr (g := fun _ => (2 : ℂ)) rfl]
    · simp
    · intro j hj
      norm_num [strip_walk, Finset.mem_range.mp hi, Finset.mem_range.mp hj]
  simp
  ring

private lemma strip_corr (N : ℕ) :
    ∫ x, conj (stripTest K (N + 1) x) * stripTest K (N + 1) (x * t K) ∂μ =
      -(2 * μ.real (I K) * N * (N + 1)) := by
  rw [strip_integral]
  · have hF (i j : ℕ) : walk K i j false * t K = walk K i (j + 1) true := by
      rw [walk, t, a, w_diag2, ← mul_assoc, diag2_mul, mul_one, walk, pow_succ]
    have hT (i j : ℕ) : walk K i j true * t K = walk K (i + 1) j false := by
      rw [walk, walk, t, mul_assoc, ← mul_assoc (w K), w_mul, one_mul, a, diag2_mul, mul_one,
        pow_succ]
    have hi (f : ℕ → ℂ) (c : ℂ) (h : ∀ i < N, f i = c) :
        ∑ i ∈ Finset.range (N + 1), f i = N * c + f N := by
      rw [Finset.sum_range_succ,
        Finset.sum_congr (g := fun _ => c) rfl (fun i hi => h i (Finset.mem_range.mp hi))]
      simp
    simp only [hF, hT, strip_walk]
    rw [hi _ ((N : ℂ) * (-2) + (-1)), hi _ (-1)]
    · norm_num
      ring
    · intro j hj
      simp [hj]
    · intro i hi'
      rw [hi _ (-2)]
      · congr 1
        simp [hi', hi'.le]
      · intro j hj
        norm_num [hi', hi'.le, hj, hj.le]
  · exact (strip_support K (N + 1)).1.comp (continuous_id.mul continuous_const)
  · intro x y hy
    convert strip_right (N + 1) (x * t K) (t_normal hy) using 2
    rw [mul_assoc, mul_assoc]
    congr 1
    apply mul_right_cancel (b := (t K)⁻¹)
    rw [conj_conj_t, mul_inv_cancel_right]

/-- Compactly supported test functions whose correlations mimic an isolated
piece of Steinberg type. -/
theorem corridor [Fintype (resField K)] (N : ℕ) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (∀ g ∈ I K, ∫ x, conj (f x) * f (x * g) ∂μ = 1) ∧
      (∑ z, ∫ x, conj (f x) * f (x * coset z) ∂μ) = 0 ∧
      ∫ x, conj (f x) * f (x * t K) ∂μ = -(N : ℂ) / (N + 1) := by
  let φ := stripTest K (N + 1)
  let r := 2 * μ.real (I K) * ((N : ℝ) + 1) ^ 2
  let f := fun x => ((Real.sqrt r : ℂ)⁻¹) * φ x
  have hp : 0 < μ.real (I K) :=
    ENNReal.toReal_pos
      ((open_I K).measure_pos μ ⟨1, (I K).one_mem⟩).ne'
      (compact_I K).measure_lt_top.ne
  have hr : 0 < r := by dsimp [r]; positivity
  have hcorr (g) : (∫ x, conj (f x) * f (x * g) ∂μ) =
      (r : ℂ)⁻¹ * ∫ x, conj (φ x) * φ (x * g) ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [f, map_mul, map_inv₀, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  have hc : Continuous φ := (strip_support K _).1
  have hs : HasCompactSupport φ := (strip_support K _).2
  refine ⟨f, continuous_const.mul hc, hs.mul_left, ?_, ?_, ?_⟩
  · intro g hg
    rw [hcorr]
    simp only [φ, strip_right _ _ hg, strip_mass]
    rw [show 2 * (μ.real (I K) : ℂ) * (↑(N + 1) : ℂ) ^ 2 = (r : ℂ) by simp [r],
      inv_mul_cancel₀ (by exact_mod_cast hr.ne')]
  · simp only [hcorr]
    rw [← Finset.mul_sum, ← integral_finsetSum]
    · simp only [φ, ← Finset.mul_sum, strip_zero, mul_zero, integral_zero]
    · intro z _
      have hc' := hc.comp (continuous_id.mul (continuous_const (y := coset z)))
      exact (hc.star.mul hc').integrable_of_hasCompactSupport
        ((hs.comp_left (map_zero (starRingEnd ℂ))).mul_right)
  · rw [hcorr, strip_corr]
    rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast hr.ne')]
    dsimp [r]
    push_cast
    field_simp

end OAI.NumberTheory.Langlands.Iw2
