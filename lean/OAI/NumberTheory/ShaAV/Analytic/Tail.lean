module
public import OAI.NumberTheory.ShaAV.Analytic.Convergence
public import OAI.NumberTheory.ShaAV.Metric.Sup

/-! ## Nonarchimedean estimates from convergent expansions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries

variable {w : World} [Mist.Ultra w.v]

lemma HasSum.ultra_tail {α : Type*} {f : α → ℂ} {y : ℂ} (h : w.HasSum f y)
    {t : Finset α} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∉ t, w.v (f i) ≤ B) :
    w.v (y - ∑ i ∈ t, f i) ≤ B := by
  classical
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨s,hs⟩ := h ε (hB.trans_lt hε)
  specialize hs ((s \ t) ∪ t) (by intro i hi; simp [hi])
  rw [Finset.sum_union Finset.sdiff_disjoint, add_sub_assoc] at hs
  have : w.v (∑ i ∈ s \ t, f i) ≤ B := by
    simpa only [w.loss_ultra, one_mul] using
      w.v_sum (s \ t) f hB fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).2
  rw [w.v.map_sub]
  mist

variable {ι : Type*} {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {y : ℂ}

/-- Discarding terms of degree at least n. -/
lemma Sums.ultra_tail (h : w.Sums F x y) {r : ι → ℝ} {B : ℝ} (hF : w.CoeffBound r F B)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x ∈ w.cdisc (fun i => a * r i))
    {n : ℕ} {t : Finset (ι →₀ ℕ)} (ht : ∀ d : ι →₀ ℕ, d.degree < n → d ∈ t) :
    w.v (y - ∑ d ∈ t, coeff d F * monomialValue d x) ≤ B * a ^ n := by
  apply HasSum.ultra_tail (sums_iff.mp h) (mul_nonneg hF.nonneg (pow_nonneg ha _))
  intro d hd
  exact (hF.term_le_mul ha hx d).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ha ha' (not_lt.mp fun h ↦ hd (ht d h))) hF.nonneg

/-- Testing low-degree coefficients for smallness suffices. -/
lemma Sums.ultra_small (h : w.Sums F x y) (hF : ∀ d, w.v (coeff d F) ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : ∀ i, w.v (x i) ≤ r)
    {n : ℕ} (hsmall : ∀ d : ι →₀ ℕ, d.degree < n → w.v (coeff d F) ≤ r ^ n) :
    w.v y ≤ r ^ n := by
  suffices w.v (y - ∑ d ∈ ∅, coeff d F * monomialValue d x) ≤ r ^ n by simpa
  apply HasSum.ultra_tail (sums_iff.mp h) (pow_nonneg hr _)
  intro d _
  rw [map_mul]
  have hb : w.v (monomialValue d x) ≤ r ^ d.degree := by
    rw [← monomialValue_const]
    exact v_monomialValue_le d hx
  rcases lt_or_ge d.degree n with hd|hd
  · exact (mul_le_of_le_one_right (w.v.nonneg _) <|
      hb.trans (pow_le_one₀ hr hr')).trans (hsmall _ hd)
  · apply (mul_le_of_le_one_left (w.v.nonneg _) (hF d)).trans
    exact hb.trans (pow_le_pow_of_le_one hr hr' hd)

/-- Linearization with quadratic error. -/
lemma Sums.ultra_linear_aux [Fintype ι] (h : w.Sums F x y)
    {r : ι → ℝ} {B : ℝ} (hF : w.CoeffBound r F B)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : x ∈ w.cdisc (fun i => a * r i)) :
    w.v (y - (constantCoeff F + ∑ i, coeff (Finsupp.single i 1) F * x i))
      ≤ B * a ^ 2 := by
  classical
  let t := Finset.univ.image (fun i : ι => Finsupp.single i (1 : ℕ))
  have ht : ∀ d : ι →₀ ℕ, d.degree < 2 → d ∈ insert 0 t := by
    intro d hd
    rw [Finset.mem_insert]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with e|e
    · exact .inl ((Finsupp.degree_eq_zero_iff d).mp e)
    · right
      have : d ∈ Set.range (fun i => Finsupp.single i 1) := by
        rw [Finsupp.range_single_one]; exact e
      simpa [t, Set.mem_range] using this
  have hh := h.ultra_tail hF ha ha' hx ht
  rw [Finset.sum_insert (by simp [t]), Finset.sum_image
    (Finsupp.single_left_injective one_ne_zero).injOn] at hh
  simpa [monomialValue] using hh

lemma Sums.ultra_linear [Fintype ι] (h : w.Sums F x y)
    (hF : ∀ d, w.v (coeff d F) ≤ 1) (hx : w.sup x ≤ 1) :
    w.v (y - (constantCoeff F + ∑ i, coeff (Finsupp.single i 1) F * x i))
      ≤ w.sup x ^ 2 := by
  have hbound : w.CoeffBound (fun _ => 1) F 1 := by
    intro d
    simpa [monomialValue_const] using hF d
  simpa using h.ultra_linear_aux hbound (w.sup_nonneg _) hx (fun i => by simpa using w.le_sup x i)

end OAI.NumberTheory.RankCircuits.EC.World
