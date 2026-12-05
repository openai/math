module

public import OAI.Yamabe.Sobolev.Product
public import OAI.Yamabe.Sobolev.CoefficientPair
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace OAI

/-!
# Weighted-coefficient estimate for quadratic forcing

 The exponent 4 is the order in
the base decay on the three-torus. Any order > 3 would do.
-/

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Compactness

variable {Γ E : Type*} [NormedAddCommGroup Γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Truncated polynomial weight. -/
@[expose] def truncW (N s : ℝ) (k : Γ) := min N ((1 + ‖k‖) ^ s)

theorem truncW_nonneg {N s : ℝ} (h : 0 ≤ N) (k : Γ) : 0 ≤ truncW N s k :=
  le_min h (by positivity)

theorem truncW_neg (N s : ℝ) (k : Γ) : truncW N s (-k) = truncW N s k := by
  rw [truncW, truncW, norm_neg]

private theorem truncW_double {N s : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    {k i : Γ} (h : ‖k‖ ≤ 2 * ‖i‖) :
    truncW N s k ≤ (2 : ℝ) ^ s * truncW N s i := by
  unfold truncW
  rcases le_total N ((1 + ‖i‖) ^ s) with hi|hi
  · rw [min_eq_left hi]
    exact (min_le_left _ _).trans
      (le_mul_of_one_le_left hN (Real.one_le_rpow (by norm_num) hs))
  · rw [min_eq_right hi, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity) (by linarith) hs)

private theorem truncW_add {N s : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    {k i j : Γ} (h : ‖k‖ ≤ ‖i‖ + ‖j‖) :
    truncW N s k ≤ (2 : ℝ) ^ s * (truncW N s i + truncW N s j) := by
  rcases le_total ‖i‖ ‖j‖ with hi|hi
  · exact (truncW_double hN hs (show ‖k‖ ≤ 2 * ‖j‖ by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (truncW_nonneg hN _)) (by positivity))
  · exact (truncW_double hN hs (show ‖k‖ ≤ 2 * ‖i‖ by linarith)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (truncW_nonneg hN _)) (by positivity))

private theorem add_norm_bound {V : Type*} [NormedAddCommGroup V]
    {x y : V} {w a b : ℝ} (hw : 0 ≤ w)
    (hx : w * ‖x‖ ≤ a) (hy : w * ‖y‖ ≤ b) :
    w * ‖x + y‖ ≤ a + b :=
  (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans
    (by rw [mul_add]; exact add_le_add hx hy)

private theorem sub_norm_bound {V : Type*} [NormedAddCommGroup V]
    {x y : V} {w a b : ℝ} (hw : 0 ≤ w)
    (hx : w * ‖x‖ ≤ a) (hy : w * ‖y‖ ≤ b) :
    w * ‖x - y‖ ≤ a + b :=
  (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans
    (by rw [mul_add]; exact add_le_add hx hy)

omit [NormedAddCommGroup Γ] in
private theorem sum_norm_bound {x : E} {v : Γ → E} {b : Γ → ℝ} {w C : ℝ}
    (hw : 0 ≤ w) (hv : HasSum v x) (hb : HasSum b C)
    (h : ∀ i, w * ‖v i‖ ≤ b i) :
    w * ‖x‖ ≤ C := by
  have he : HasSum (fun i => w • v i) (w • x) := hv.const_smul w
  rw [← Real.norm_of_nonneg hw, ← norm_smul, ← he.tsum_eq]
  refine tsum_of_norm_bounded hb ?_
  intro i
  rw [norm_smul, Real.norm_of_nonneg hw]
  exact h i

private theorem term_bound {u : Γ → E}
    (Q : E →L[ℝ] E →L[ℝ] E)
    {N s M : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    (hu : ∀ i, truncW N s i * ‖u i‖ ≤ M)
    {k i j : Γ} (h : ‖k‖ ≤ ‖i‖ + ‖j‖) :
    truncW N s k * ‖Q (u i) (u j)‖ ≤
      (‖Q‖ * (2 : ℝ) ^ s * M) * (‖u i‖ + ‖u j‖) := by
  calc
    _ ≤ truncW N s k * (‖Q‖ * ‖u i‖ * ‖u j‖) :=
      mul_le_mul_of_nonneg_left (Q.le_opNorm₂ _ _) (truncW_nonneg hN _)
    _ ≤ ((2 : ℝ) ^ s * (truncW N s i + truncW N s j)) * (‖Q‖ * ‖u i‖ * ‖u j‖) :=
      mul_le_mul_of_nonneg_right (truncW_add hN hs h) (by positivity)
    _ = ‖Q‖ * (2 : ℝ) ^ s *
        ((truncW N s j * ‖u j‖) * ‖u i‖ + (truncW N s i * ‖u i‖) * ‖u j‖) := by ring
    _ ≤ ‖Q‖ * (2 : ℝ) ^ s * (M * ‖u i‖ + M * ‖u j‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))) (by positivity)
    _ = _ := by ring

private theorem convolution_bound {u : Γ → E} {C : ℝ}
    (Q : E →L[ℝ] E →L[ℝ] E)
    (hc : HasSum (fun i => ‖u i‖) C)
    {N s M : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    (hu : ∀ i, truncW N s i * ‖u i‖ ≤ M)
    {k : Γ} {z : E}
    (hz : HasSum (fun i =>
      Q (u i) ((2⁻¹ : ℝ) • (u (k - i) + u (i - k) + u (k + i) - u (-(k + i))))) z) :
    truncW N s k * ‖z‖ ≤ (4 * ‖Q‖ * (2 : ℝ) ^ s * C) * M := by
  let b (i j : Γ) := (‖Q‖ * (2 : ℝ) ^ s * M) * (‖u i‖ + ‖u j‖)
  have hb (e : Γ ≃ Γ) : HasSum (fun i => b i (e i))
      ((‖Q‖ * (2 : ℝ) ^ s * M) * (C + C)) :=
    (hc.add (e.hasSum_iff.mpr hc)).mul_left _
  have hall : HasSum (fun i =>
      (2⁻¹ : ℝ) * (b i (k - i) + b i (i - k) + b i (k + i) + b i (-(k + i))))
      ((4 * ‖Q‖ * (2 : ℝ) ^ s * C) * M) := by
    have hh := ((((hb (Equiv.subLeft k)).add (hb (Equiv.subRight k))).add
      (hb (Equiv.addLeft k))).add
      (hb ((Equiv.addLeft k).trans (Equiv.neg Γ)))).mul_left (2⁻¹ : ℝ)
    convert! hh using 1
    ring
  have hw : 0 ≤ truncW N s k := truncW_nonneg hN _
  refine sum_norm_bound hw hz hall ?_
  intro i
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    mul_left_comm, map_sub, map_add, map_add]
  have h1 : ‖k‖ ≤ ‖i‖ + ‖k - i‖ := by simpa using norm_add_le i (k - i)
  have h2 : ‖k‖ ≤ ‖i‖ + ‖k + i‖ := by simpa using norm_add_le (-i) (k + i)
  refine mul_le_mul_of_nonneg_left (sub_norm_bound hw
    (add_norm_bound hw (add_norm_bound hw
      (term_bound Q hN hs hu h1)
      (term_bound Q hN hs hu ?_))
      (term_bound Q hN hs hu h2))
    (term_bound Q hN hs hu ?_)) (by norm_num)
  · simpa [norm_sub_rev] using h1
  · rwa [norm_neg]

open Sobolev

/-- Hartley coefficient pairs on the 3-torus. -/
abbrev pair3 (u : UnitAddTorus (Fin 3) → E) (k : Fin 3 → ℤ) : CoefficientPair E :=
  CoefficientPair.mk (hartleyCoefficient u k) (hartleyCoefficient u (-k))

theorem norm_cf_le_pair (u : UnitAddTorus (Fin 3) → E) (k : Fin 3 → ℤ) :
    ‖hartleyCoefficient u k‖ ≤ ‖pair3 u k‖ :=
  WithLp.norm_fst_le E (pair3 u k)

theorem norm_pair_le (u : UnitAddTorus (Fin 3) → E) (k : Fin 3 → ℤ) :
    ‖pair3 u k‖ ≤ ‖hartleyCoefficient u k‖ + ‖hartleyCoefficient u (-k)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

private theorem hasSum_decay {u : UnitAddTorus (Fin 3) → E} {C : ℝ}
    (h : ∀ k, frequencyWeight 4 k * ‖pair3 u k‖ ≤ C) :
    ∃ D ≤ (∑' k : Fin 3 → ℤ, frequencyWeight (-4) k) * C, HasSum (fun k => ‖hartleyCoefficient u k‖) D := by
  have h' k : ‖hartleyCoefficient u k‖ ≤ frequencyWeight (-4) k * C := by
    refine (norm_cf_le_pair u k).trans ?_
    rw [frequencyWeight_neg, le_inv_mul_iff₀ (frequencyWeight_pos 4 k)]
    exact h k
  have hs : Summable (fun k : Fin 3 → ℤ => frequencyWeight (-4) k) :=
    summable_frequencyWeight (by norm_num)
  obtain ⟨D, hD⟩ := Summable.of_nonneg_of_le (fun k => norm_nonneg _) h' (hs.mul_right C)
  exact ⟨D, hasSum_le h' hD (hs.hasSum.mul_right C), hD⟩

/-- Uniform tame bound for the forcing in the tangential mode equation.
CoefficientPair inputs all have a uniform decay bound of order 4; constant output
at each exponent not required to be effective. -/
theorem tame_forcing [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] E) (C K : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ T : ℝ, 0 < T ∧ ∀ (u : UnitAddTorus (Fin 3) → E), Continuous u →
      (∀ k, frequencyWeight 4 k * ‖pair3 u k‖ ≤ C) →
      ∀ (L : CoefficientPair E →L[ℝ] CoefficientPair E), ‖L‖ ≤ K → ∀ (σ : ℝ), ‖σ‖ = 1 →
      ∀ {N M : ℝ}, 0 ≤ N → 0 ≤ M →
      (∀ k, truncW N s k * ‖pair3 u k‖ ≤ M) →
      ∀ k, truncW N s k *
        ‖σ • (L (pair3 u k) - pair3 (fun x => Q (u x) (u x)) k)‖ ≤ T * M := by
  let maxDepth := (∑' k : Fin 3 → ℤ, frequencyWeight (-4) k) * C
  let b := 4 * ‖Q‖ * (2 : ℝ) ^ s * maxDepth
  obtain ⟨T, ht⟩ := exists_gt (max 0 (K + (b + b)))
  obtain ⟨hT, hTb⟩ := max_lt_iff.mp ht
  refine ⟨T, hT, ?_⟩
  intro u hu hdec L hL σ hσ N M hN hM h k
  obtain ⟨D, hD, hc⟩ := hasSum_decay hdec
  let q := fun x => Q (u x) (u x)
  have hq j : truncW N s j * ‖hartleyCoefficient q j‖ ≤ b * M := by
    refine (convolution_bound Q hc hN hs (M := M) ?_ (hasSum_hartleyCoefficient_bilin Q hu hu j)).trans ?_
    · exact fun i => (mul_le_mul_of_nonneg_left (norm_cf_le_pair u i)
        (truncW_nonneg hN _)).trans (h i)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) hM
  rw [norm_smul, hσ, one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hTb.le hM)
  rw [add_mul]
  have hw := truncW_nonneg (s := s) hN k
  refine sub_norm_bound hw ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (L.le_opNorm _) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul hL (h k) (mul_nonneg hw (norm_nonneg _)) ((norm_nonneg _).trans hL)
  · refine (mul_le_mul_of_nonneg_left (norm_pair_le q k) hw).trans ?_
    rw [mul_add, add_mul]
    exact add_le_add (hq k) (by simpa only [truncW_neg] using hq (-k))

end Yamabe.TorusCap.Boundary.Compactness

end

end

end OAI
