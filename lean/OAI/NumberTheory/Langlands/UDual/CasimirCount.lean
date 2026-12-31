module

public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
import OAI.NumberTheory.Langlands.UDual.CasimirBasic
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.LieAlg.LieHaar
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Counting Casimir eigenvalues (P2 fc:flow:count)

Like manuscript, using orthogonality and smooth estimates at scale `1/A`.
Simplification: estimate kernel sum directly near one, rather than covering and Poincaré.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.UDual

open MeasureTheory.Langlands

open LieAlg _root_.MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

variable (s : Finset (UDual G))

private def kernel (g : G) : ℂ := ∑ ρ ∈ s, (ρ.dim : ℂ) * ρ.char g
private def count : ℝ := ∑ ρ ∈ s, (ρ.dim : ℝ)^2

private lemma kernel_lower {A : ℝ} (hA : 0 < A) (hs : ∀ ρ ∈ s, ρ.casimir ≤ A^2)
    (X : LieAlg G) (hX : ‖X‖ ≤ 1 / A) :
    count s / 2 ≤ ‖kernel s (exp X)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [count, Finset.sum_div, kernel, Complex.re_sum]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, sq,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : ρ.casimir * ‖X‖^2 ≤ 1 := calc
    _ ≤ A^2 * ‖X‖^2 := mul_le_mul_of_nonneg_right (hs ρ hρ) (sq_nonneg _)
    _ = (‖X‖ * A)^2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) ((le_div_iff₀ hA).mp hX)
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) ρ.dim)
  linarith only [hh, ρ.sub_re_char_exp_le X]

section
variable [MeasurableSpace G] [BorelSpace G]

private lemma kernel_integral :
    ∫ g, ‖kernel s g‖^2 ∂haarProb G = count s := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he g : (↑(‖kernel s g‖^2) : ℂ) =
      ∑ ρ ∈ s, ∑ σ ∈ s, (ρ.dim * (σ.dim : ℂ)) * (ρ.char g * conj (σ.char g)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [kernel, map_sum, map_mul, map_natCast, Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hi (ρ σ : UDual G) : Integrable
      (fun g ↦ (ρ.dim * (σ.dim : ℂ)) * (ρ.char g * conj (σ.char g))) (haarProb G) :=
    (continuous_const.mul
      (ρ.urep.continuous_char.mul σ.urep.continuous_char.star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun ρ _ ↦ integrable_finsetSum _ (fun σ _ ↦ hi ρ σ)),
    count, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  rw [integral_finsetSum _ (fun σ _ ↦ hi ρ σ)]
  simp_rw [integral_const_mul, char_orthonormal]
  simp [hρ, sq]

private lemma kernel_count {A : ℝ} (hA : 0 < A) (hs : ∀ ρ ∈ s, ρ.casimir ≤ A^2) :
    count s * (haarProb G).real (exp '' Metric.ball 0 (1 / A)) ≤ 4 := by
  have mc : Continuous (kernel s) :=
    continuous_finsetSum _ fun ρ _ ↦ continuous_const.mul ρ.urep.continuous_char
  have hi : Integrable (fun g ↦ ‖kernel s g‖^2) (haarProb G) :=
    (mc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : 0 ≤ count s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : (count s / 2)^2 * (haarProb G).real (exp '' Metric.ball 0 (1 / A)) ≤ count s := by
    refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hi ((count s / 2)^2)).trans_eq
        (kernel_integral s))
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
    rintro _ ⟨X, hX, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hX
    exact pow_le_pow_left₀ (by positivity) (kernel_lower s hA hs _ hX.le) 2
  rcases hp.eq_or_lt with h|h
  · rw [← h, zero_mul]; norm_num
  refine le_of_mul_le_mul_left ?_ h
  linarith only [hle]

end

variable (G)

public theorem casimir_count : ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A →
    ∀ s : Finset (UDual G), (∀ ρ ∈ s, ρ.casimir ≤ A^2) →
      (∑ ρ ∈ s, (ρ.dim : ℝ)^2) ≤ C * A ^ Module.finrank ℝ (LieAlg G) := by
  borelize G
  let d := Module.finrank ℝ (LieAlg G)
  let m (r : ℝ) := (haarProb G).real (exp '' Metric.ball 0 r)
  obtain ⟨c, hc, ht⟩ := haar_exp_ball_asymptotic (haarProb G)
  obtain ⟨δ, hδ, hv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.eventually (le_mem_nhds (half_lt_self hc)))
  let b := min δ 1
  have hb : 0 < b := lt_min hδ zero_lt_one
  let k := c / 2 * b^d
  have hk : 0 < k := by unfold k; positivity
  refine ⟨4 / k, by positivity, fun A hA s hs ↦ ?_⟩
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hl : k / A^d ≤ m (1 / A) := calc
    _ = c / 2 * (b / A)^d := by rw [div_pow, ← mul_div_assoc]
    _ ≤ m (b / A) := (le_div_iff₀ (by positivity)).mp
      (hv (show b / A ∈ Set.Ioc 0 δ from ⟨by positivity,
        (div_le_self hb.le hA).trans (min_le_left _ _)⟩))
    _ ≤ _ := measureReal_mono (Set.image_mono (Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (min_le_right _ _) ha.le)))
  have hu : count s * (k / A^d) ≤ 4 := (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ count s from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (kernel_count s ha hs)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  exact hu

public theorem finite_casimir_le (B : ℝ) :
    {ρ : UDual G | ρ.casimir ≤ B}.Finite := by
  obtain ⟨C, -, h⟩ := casimir_count G
  let A := max 1 B
  have ha : 1 ≤ A := le_max_left _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (C * A ^ Module.finrank ℝ (LieAlg G))
  by_contra hi
  obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hi n
  have hb : B ≤ A^2 := (le_max_right _ _).trans (by nlinarith)
  apply hn.not_ge
  refine le_trans ?_ (h A ha s fun ρ hρ ↦ le_trans (hs hρ) hb)
  rw [show (n : ℝ) = ∑ _ρ ∈ s, (1 : ℝ) by simp [he]]
  exact Finset.sum_le_sum fun ρ _ ↦ one_le_pow₀ (by exact_mod_cast ρ.dim_pos)

end OAI.NumberTheory.Langlands.UDual
