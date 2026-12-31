module

public import OAI.NumberTheory.Langlands.Witt.Bounded

import OAI.NumberTheory.Langlands.Witt.Laurent.Carry
import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities

/-!
# Gauss norms of bounded rational Witt vectors

-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Bounded
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]
private lemma p_one (p : ℕ) [Fact p.Prime] : 1 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma p_pos (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ) :=
  zero_lt_one.trans (p_one p)

variable {s : ℝ} (hs : 0 < s)

@[expose] public section

/-- Digit size at radius s. -/
def weight (s : ℝ) (x : Bounded p R) (i : ℤ) : ℝ :=
  (p : ℝ)^(-i) * ‖x.digit i‖ ^ s

lemma weight_nonneg (s : ℝ) (x : Bounded p R) (i : ℤ) : 0 ≤ weight s x i := by
  unfold weight
  positivity

lemma gauss_le {x : Bounded p R} {c : ℝ} (h : ∀ i, weight s x i ≤ c) :
    gauss s x ≤ c := ciSup_le h

include hs

omit hs in
lemma tendsto_gauss_factor (p : ℕ) [Fact p.Prime] :
    Tendsto (fun i : ℤ => (p : ℝ)^(-i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℤ => (p : ℝ)^i) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (p_one p)
    filter_upwards [eventually_ge_atTop (n : ℤ)] with i hi
    rw [← zpow_natCast] at hn
    exact hn.le.trans ((zpow_right_strictMono₀ (p_one p)).monotone hi)
  simpa only [zpow_neg] using! h.inv_tendsto_atTop

lemma tendsto_weight (x : Bounded p R) :
    Tendsto (weight s x) cofinite (𝓝 0) := by
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · obtain ⟨b, hb⟩ := x.eventually_digit_zero
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot b] with i hi
    simp [weight, hb i hi, hs.ne']
  · obtain ⟨C,hC⟩ := x.digit_bounded
    have ht : Tendsto (fun i : ℤ => (p : ℝ)^(-i) * C^s) atTop (𝓝 0) := by
      simpa using (tendsto_gauss_factor p).mul_const (C^s)
    refine squeeze_zero (weight_nonneg s x) (fun i => ?_) ht
    unfold weight
    gcongr
    exact hC _

lemma weight_le_gauss (x : Bounded p R) (i : ℤ) :
    weight s x i ≤ gauss s x := by
  exact le_ciSup (tendsto_weight hs x).bddAbove_range_of_cofinite i

lemma gauss_nonneg (x : Bounded p R) : 0 ≤ gauss s x :=
  (weight_nonneg _ _ _).trans (weight_le_gauss hs x 0)

omit hs in
private lemma exists_weight_pos (s : ℝ) (x : Bounded p R) (hx : x ≠ 0) :
    ∃ i, 0 < weight s x i := by
  have h : ∃ i, x.digit i ≠ 0 := by
    by_contra! h
    exact hx (ext_digit fun i => by simp [h])
  obtain ⟨i,hi⟩ := h
  exact ⟨i, mul_pos (zpow_pos (p_pos p) _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _)⟩

lemma gauss_pos (x : Bounded p R) (hx : x ≠ 0) : 0 < gauss s x := by
  obtain ⟨i,hi⟩ := exists_weight_pos s x hx
  exact hi.trans_le (weight_le_gauss hs x i)

lemma gauss_teich (x : R) : gauss s (teich p x) = ‖x‖ ^ s := by
  apply le_antisymm
  · refine gauss_le fun i => ?_
    by_cases hi : i=0
    · subst i; simp [weight]
    · simpa [weight, hi, hs.ne'] using Real.rpow_nonneg (norm_nonneg x) s
  · simpa [weight] using weight_le_gauss hs (teich p x) 0

lemma gauss_zero : gauss s (0 : Bounded p R) = 0 := by
  simpa [hs.ne'] using gauss_teich (p := p) hs (0 : R)

lemma gauss_one : gauss s (1 : Bounded p R) = 1 := by
  simpa using gauss_teich (p := p) hs (1 : R)

lemma exists_weight_eq_gauss (x : Bounded p R) : ∃ i, weight s x i = gauss s x := by
  by_cases hx : x = 0
  · subst x; exact ⟨0, by simp [weight, gauss_zero hs, hs.ne']⟩
  obtain ⟨i,hi⟩ := exists_weight_pos s x hx
  have fin : Set.Finite {j | ¬ weight s x j < weight s x i} :=
    (tendsto_weight hs x).eventually (gt_mem_nhds hi)
  obtain ⟨j, hj, h⟩ := Set.exists_max_image _ (weight s x) fin ⟨i, lt_irrefl _⟩
  refine ⟨j, (weight_le_gauss hs x j).antisymm (gauss_le fun k => ?_)⟩
  by_cases hk : weight s x k < weight s x i
  · exact hk.le.trans (le_of_not_gt hj)
  · exact h k hk

lemma gauss_add (x y : Bounded p R) :
    gauss s (x + y) ≤ max (gauss s x) (gauss s y) := by
  refine gauss_le fun k => ?_
  have h := Laurent.exists_digit_add_le x.toLaurent y.toLaurent k
  rw [← map_add] at h
  simp only [digit_toLaurent] at h
  obtain ⟨i, hi, h⟩ := h
  have hp := (zpow_right_strictMono₀ (p_one p)).monotone (neg_le_neg hi)
  rcases le_max_iff.mp h with h | h
  · refine le_max_of_le_left (le_trans ?_ (weight_le_gauss hs x i))
    unfold weight
    gcongr
  · refine le_max_of_le_right (le_trans ?_ (weight_le_gauss hs y i))
    unfold weight
    gcongr

lemma gauss_mul_le (x y : Bounded p R) :
    gauss s (x * y) ≤ gauss s x * gauss s y := by
  refine gauss_le fun k => ?_
  have h := Laurent.exists_digit_mul_le x.toLaurent y.toLaurent k
  rw [← map_mul] at h
  simp only [digit_toLaurent] at h
  obtain ⟨i,j,hk,h⟩ := h
  refine le_trans ?_ (mul_le_mul (weight_le_gauss hs x i) (weight_le_gauss hs y j)
    (weight_nonneg _ _ _) (gauss_nonneg hs x))
  unfold weight
  rw [mul_mul_mul_comm, ← zpow_add₀ (p_pos p).ne', ← neg_add,
    ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hp := (zpow_right_strictMono₀ (p_one p)).monotone (neg_le_neg hk)
  gcongr
  exact h.trans (norm_mul_le _ _)

open scoped Laurent.PAdic in
private lemma gauss_of_le (x : Laurent p (unitBall R)) :
    gauss s (of x) ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, gauss_zero hs]
  obtain ⟨a,ha⟩ := Laurent.exists_ord_eq hx
  refine gauss_le fun i => ?_
  rw [weight, digit_of]
  by_cases hi : i < a
  · have hf := Laurent.le_ord_iff.mp ha.ge
    simp [hf i hi, hs.ne']
  · rw [Laurent.norm_eq_zpow ha]
    exact (mul_le_of_le_one_right (zpow_pos (p_pos p) _).le
      (Real.rpow_le_one (norm_nonneg _) (x.digit i).2 hs.le)).trans
      ((zpow_right_strictMono₀ (p_one p)).monotone (neg_le_neg (not_lt.mp hi)))

lemma gauss_smul_le (q : ℚ_[p]) (x : Bounded p R) :
    gauss s (q • x) ≤ ‖q‖ * gauss s x := by
  rw [Algebra.smul_def]
  refine (gauss_mul_le hs _ _).trans (mul_le_mul_of_nonneg_right ?_ (gauss_nonneg hs x))
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Laurent p (unitBall R))]
  exact (gauss_of_le hs _).trans (Laurent.norm_algebraMap_le _)

lemma gauss_smul (q : ℚ_[p]) (x : Bounded p R) :
    gauss s (q • x) = ‖q‖ * gauss s x := by
  by_cases h : q = 0
  · simp [h, gauss_zero hs]
  apply (gauss_smul_le hs q x).antisymm
  have h' := gauss_smul_le hs q⁻¹ (q • x)
  rwa [inv_smul_smul₀ h, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr h)] at h'

lemma gauss_neg (x : Bounded p R) : gauss s (-x) = gauss s x := by
  simpa using gauss_smul hs (-1) x

lemma gauss_logConvex {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x : Bounded p R) :
    gauss (a * s + b * t) x ≤ (gauss s x) ^ a * (gauss t x) ^ b := by
  refine gauss_le fun i => ?_
  have hweight : weight (a*s+b*t) x i =
      (weight s x i)^a * (weight t x i)^b := by
    have hp := zpow_pos (p_pos p) (-i)
    unfold weight
    rw [Real.mul_rpow hp.le (by positivity), Real.mul_rpow hp.le (by positivity),
      mul_mul_mul_comm, ← Real.rpow_add hp, hab, Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm a s, mul_comm b t, Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity)
        (by positivity)]
  rw [hweight]
  exact mul_le_mul (Real.rpow_le_rpow (weight_nonneg _ _ _) (weight_le_gauss hs x i) ha)
    (Real.rpow_le_rpow (weight_nonneg _ _ _) (weight_le_gauss ht x i) hb)
    (Real.rpow_nonneg (weight_nonneg _ _ _) _) (Real.rpow_nonneg (gauss_nonneg hs x) _)

lemma gauss_antitone {t : ℝ} (hst : s ≤ t) (x : Bounded p R) (hx : ∀ i, ‖x.digit i‖ ≤ 1) :
    gauss t x ≤ gauss s x := by
  refine gauss_le fun i => le_trans ?_ (weight_le_gauss hs x i)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hx i) hs.le hst) (by positivity)

omit hs in
lemma continuousOn_gauss (x : Bounded p R) :
    ContinuousOn (fun t => gauss t x) (Set.Ioi 0) := by
  refine ConvexOn.continuousOn isOpen_Ioi
    ⟨convex_Ioi 0, fun s hs' t ht a b ha hb hab => ?_⟩
  exact (gauss_logConvex hs' ht ha hb hab x).trans
    (Real.geom_mean_le_arith_mean2_weighted ha hb (gauss_nonneg hs' x) (gauss_nonneg ht x) hab)

variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [NormPowClass S] [CharP S p] [PerfectRing S p]
variable {c : ℝ} (hc : 0 < c) (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c)

lemma gauss_transport_le (x : Bounded p R) :
    gauss s (transport p hc f hf x) ≤ gauss (s*c) x := by
  refine gauss_le fun i => le_trans ?_ (weight_le_gauss (mul_pos hs hc) x i)
  unfold weight
  rw [digit_transport, mul_comm s c, Real.rpow_mul (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hf _) hs.le)
    (by positivity)

lemma gauss_transport_eq (he : ∀ x, ‖f x‖ = ‖x‖ ^ c) (x : Bounded p R) :
    gauss s (transport p hc f hf x) = gauss (s*c) x := by
  apply (gauss_transport_le hs hc f hf x).antisymm
  refine gauss_le fun i => le_trans ?_ (weight_le_gauss hs (transport p hc f hf x) i)
  unfold weight
  rw [digit_transport, he, mul_comm s c, Real.rpow_mul (norm_nonneg _)]

end
end OAI.NumberTheory.Langlands.Witt.Bounded
