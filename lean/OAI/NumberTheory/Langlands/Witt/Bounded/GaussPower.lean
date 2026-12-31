module

public import OAI.NumberTheory.Langlands.Witt.Bounded.GaussBasic

import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Multiplicativity of Gauss norms

At all but countably many radii a nonzero vector has a unique dominant
digit. In this case, when taking its product with another vector, the
smaller terms don't affect the Gauss norm provided the product of
the dominant digit with a dominant digit of the other factor has full
norm. We extend equalities to all radii by continuity.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Bounded
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]
variable {s : ℝ} (hs : 0 < s)

variable {x y : Bounded p R} {i : ℤ}

/-- The i-th term of the Teichmüller expansion. -/
@[expose] public def digitTerm (x : Bounded p R) (i : ℤ) : Bounded p R :=
  (p : ℚ_[p])^i • teich p (x.digit i)

private lemma toLaurent_term (x : Bounded p R) (i : ℤ) :
    (digitTerm x i).toLaurent = x.toLaurent.digitTerm i := by
  rw [digitTerm, toLaurent_smul, toLaurent_teich, Algebra.smul_def, Laurent.algebraMap_p_zpow]
  rfl

public lemma digit_sub_term (x : Bounded p R) (i j : ℤ) :
    (x - digitTerm x i).digit j = if j = i then 0 else x.digit j := by
  rw [digit, map_sub, toLaurent_term]
  exact Laurent.digit_sub_digitTerm _ _ _

public lemma digit_term_mul (x y : Bounded p R) (i j : ℤ) :
    (digitTerm x i * y).digit j = x.digit i * y.digit (j-i) := by
  rw [digit, map_mul, toLaurent_term]
  exact Laurent.digit_digitTerm_mul _ _ _ _

public lemma digit_sub_sum_term (x : Bounded p R) (I : Finset ℤ) (j : ℤ) :
    (x - ∑ i ∈ I, digitTerm x i).digit j = if j ∈ I then 0 else x.digit j := by
  simp only [digit, map_sub, map_sum, toLaurent_term]
  exact Laurent.digit_sub_sum_digitTerm _ _ _

include hs

public lemma tendsto_sum_digit (x : Bounded p R) :
    Tendsto (fun I : Finset ℤ => gauss s
      (x - ∑ i ∈ I, (p : ℚ_[p])^i • teich p (x.digit i))) atTop (𝓝 0) := by
  change Tendsto (fun I : Finset ℤ => gauss s (x - ∑ i ∈ I, digitTerm x i)) _ _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : Set.Finite {i | ¬ weight s x i < ε} :=
    (tendsto_weight hs x).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop h.toFinset] with I hI
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gauss_nonneg hs _)]
  obtain ⟨j,hj⟩ := exists_weight_eq_gauss hs (x - ∑ i ∈ I, digitTerm x i)
  rw [← hj, weight, digit_sub_sum_term]
  split
  · simpa [hs.ne']
  · rename_i hji
    exact not_not.mp fun hw => hji (hI (h.mem_toFinset.mpr hw))

public lemma gauss_mul_of_dominant
    {x y : Bounded p R} {i j : ℤ}
    (hx : weight s x i = gauss s x)
    (hx' : ∀ k ≠ i, weight s x k < gauss s x)
    (hy : weight s y j = gauss s y)
    (h : ‖x.digit i * y.digit j‖ = ‖x.digit i‖ * ‖y.digit j‖) :
    gauss s (x*y) = gauss s x * gauss s y := by
  by_cases hx0 : x = 0
  · simp [hx0, gauss_zero hs]
  by_cases hy0 : y = 0
  · simp [hy0, gauss_zero hs]
  have hdom : gauss s x * gauss s y ≤ gauss s (digitTerm x i * y) := by
    have hle := weight_le_gauss hs (digitTerm x i * y) (i+j)
    rw [weight, digit_term_mul, add_sub_cancel_left, h,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), neg_add,
      zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), mul_mul_mul_comm] at hle
    rwa [← hx, ← hy]
  have hrem : gauss s ((x - digitTerm x i) * y) < gauss s x * gauss s y := by
    refine (gauss_mul_le hs _ _).trans_lt
      (mul_lt_mul_of_pos_right ?_ (gauss_pos hs y hy0))
    obtain ⟨k,hk⟩ := exists_weight_eq_gauss hs (x - digitTerm x i)
    rw [← hk, weight, digit_sub_term]
    split
    · simpa [hs.ne'] using gauss_pos hs x hx0
    · exact hx' k ‹_›
  apply (gauss_mul_le hs x y).antisymm
  rw [show digitTerm x i * y = x*y + -((x-digitTerm x i)*y) by ring] at hdom
  have ht := hdom.trans (gauss_add hs _ _)
  rw [gauss_neg hs] at ht
  exact (le_max_iff.mp ht).resolve_right hrem.not_ge

omit hs

private def ties (x : Bounded p R) (i j : ℤ) : Set ℝ :=
  {t | i ≠ j ∧ 0 < t ∧ 0 < weight t x i ∧ weight t x i = weight t x j}

private lemma ties_subsingleton (x : Bounded p R) (i j : ℤ) :
    (ties x i j).Subsingleton := by
  rintro s ⟨hne, hs, hpos, he⟩ t ⟨_, _, _, he'⟩
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos (k : ℤ) (hk : 0 < weight s x k) : 0 < ‖x.digit k‖ := by
    refine (norm_nonneg _).lt_of_ne ?_
    intro h
    simp [weight, h.symm, hs.ne'] at hk
  have hi := pos i hpos
  have hj := pos j (he ▸ hpos)
  have hne' : ‖x.digit i‖ / ‖x.digit j‖ ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hj.ne']
    intro h
    rw [weight, weight, h] at he
    have e := mul_right_cancel₀ (Real.rpow_pos_of_pos hj s).ne' he
    exact hne (neg_injective ((zpow_right_strictMono₀ hp).injective e))
  have hratio (u : ℝ) (hu : weight u x i = weight u x j) :
      (‖x.digit i‖ / ‖x.digit j‖) ^ u = (p : ℝ)^(-j) / (p : ℝ)^(-i) := by
    rw [Real.div_rpow hi.le hj.le,
      div_eq_div_iff (Real.rpow_pos_of_pos hj u).ne'
        (zpow_pos (zero_lt_one.trans hp) (-i)).ne', mul_comm]
    exact hu
  exact (Real.rpow_right_inj (div_pos hi hj) hne').mp ((hratio s he).trans (hratio t he').symm)

/-- Away from a countable set of radii, a nonzero vector has a unique dominant digit. -/
public lemma exists_countable_exceptional (x : Bounded p R) (hx : x ≠ 0) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ s > 0, s ∉ E →
      ∃ i, weight s x i = gauss s x ∧ ∀ k ≠ i, weight s x k < gauss s x := by
  refine ⟨⋃ i, ⋃ j, ties x i j,
    Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
      (ties_subsingleton x i j).countable, fun s hs hE => ?_⟩
  obtain ⟨i, hi⟩ := exists_weight_eq_gauss hs x
  refine ⟨i, hi, fun k hk => (weight_le_gauss hs x k).lt_of_ne fun he => hE ?_⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, hk.symm, hs,
    hi.symm ▸ gauss_pos hs x hx, hi.trans he.symm⟩⟩

include hs

private lemma eq_by_dominant (x y : Bounded p R)
    (h : ∀ t > 0, ∀ i, weight t x i = gauss t x →
      (∀ k ≠ i, weight t x k < gauss t x) →
      gauss t (x*y) = gauss t x * gauss t y) :
    gauss s (x*y) = gauss s x * gauss s y := by
  by_cases hx : x = 0
  · simp [hx, gauss_zero hs]
  obtain ⟨E, hE, hdom⟩ := exists_countable_exceptional x hx
  have he : Set.EqOn (fun t => gauss t (x*y)) (fun t => gauss t x * gauss t y)
      (Set.Ioi 0 ∩ Eᶜ) := by
    rintro t ⟨ht,htE⟩
    obtain ⟨i,hi,hi'⟩ := hdom t ht htE
    exact h t ht i hi hi'
  exact he.of_subset_closure (continuousOn_gauss _)
    ((continuousOn_gauss _).mul (continuousOn_gauss _)) Set.inter_subset_left
    (fun t ht => isOpen_Ioi.inter_closure ⟨ht, hE.dense_compl ℝ t⟩) hs

public lemma gauss_mul_of_digit_mul (x y : Bounded p R)
    (h : ∀ i j, ‖x.digit i * y.digit j‖ = ‖x.digit i‖ * ‖y.digit j‖) :
    gauss s (x * y) = gauss s x * gauss s y := by
  refine eq_by_dominant hs x y fun t ht i hi hi' => ?_
  obtain ⟨j,hj⟩ := exists_weight_eq_gauss ht y
  exact gauss_mul_of_dominant ht hi hi' hj (h i j)

public lemma gauss_mul [NormMulClass R] (x y : Bounded p R) :
    gauss s (x * y) = gauss s x * gauss s y :=
  gauss_mul_of_digit_mul hs x y (fun _ _ => norm_mul _ _)

private lemma gauss_sq (x : Bounded p R) :
    gauss s (x^2) = gauss s x ^ 2 := by
  rw [sq, sq]
  refine eq_by_dominant hs x x fun t ht i hi hi' =>
    gauss_mul_of_dominant ht hi hi' hi ?_
  simpa only [sq] using norm_pow_eq (x.digit i) 2

public lemma gauss_pow (x : Bounded p R) (n : ℕ) :
    gauss s (x ^ n) = gauss s x ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [gauss_one hs]
    | 1 => simp
    | m+2 =>
      by_cases hx : x = 0
      · simp [hx, gauss_zero hs]
      apply le_antisymm
      · rw [pow_succ, pow_succ _ (m+1), ← ih (m+1) (by omega)]
        exact gauss_mul_le hs _ _
      · apply le_of_mul_le_mul_right _ (pow_pos (gauss_pos hs x hx) m)
        calc
          _ = gauss s x ^ ((m+1)*2) := by rw [← pow_add]; congr 1; omega
          _ = gauss s ((x^(m+1))^2) := by rw [gauss_sq hs, ih (m+1) (by omega), pow_mul]
          _ = gauss s (x^(m+2)*x^m) := by
            rw [← pow_mul, ← pow_add, show (m+1)*2 = m+2+m by omega]
          _ ≤ _ := by rw [← ih m (by omega)]; exact gauss_mul_le hs _ _

end OAI.NumberTheory.Langlands.Witt.Bounded
