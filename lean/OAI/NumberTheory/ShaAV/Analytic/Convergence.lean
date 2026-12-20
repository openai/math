module

public import OAI.NumberTheory.ShaAV.Analytic.Limit
import OAI.NumberTheory.RankCircuits.EC.DiskMax

/-!
# Convergence from coefficient bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} (w : World) {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}

open Filter Topology

lemma dense_values {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c, hc, hcb⟩ := _root_.exists_between hab
  obtain ⟨z, h, h'⟩ := w.exists_between (ha.trans_lt hc) hcb
  exact ⟨z, hc.trans h, h'⟩

/-! ### Truncations -/

/-- Finite set truncation of a power series. -/
def truncPoly (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ t, MvPolynomial.monomial d (coeff d F)

lemma coeff_truncPoly [DecidableEq ι] (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ)
    (d : ι →₀ ℕ) : (truncPoly t F).coeff d = if d ∈ t then coeff d F else 0 := by
  simp [truncPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

lemma coeff_truncPoly_of_mem {t : Finset (ι →₀ ℕ)} (F : MvPowerSeries ι ℂ)
    {d : ι →₀ ℕ} (hd : d ∈ t) : (truncPoly t F).coeff d = coeff d F := by
  classical
  simp [coeff_truncPoly, hd]

lemma eval_truncPoly (t : Finset (ι →₀ ℕ)) (F : MvPowerSeries ι ℂ) (x : ι → ℂ) :
    (truncPoly t F).eval x = ∑ d ∈ t, coeff d F * monomialValue d x := by
  simp only [truncPoly, map_sum, MvPolynomial.eval_monomial, monomialValue]

/-- Coefficient bound at the given radii. -/
def CoeffBound (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ) : Prop :=
  ∀ d, w.v (coeff d F) * monomialValue d r ≤ B

variable {w}

lemma Sums.limit {a : ℂ} (ha : w.Sums F x a) :
    w.Limit atTop (fun t => (truncPoly t F).eval x) a := by
  simpa only [eval_truncPoly] using (sums_iff.mp ha).limit

lemma CoeffBound.mono (h : w.CoeffBound r F B) {B' : ℝ} (h' : B ≤ B') :
    w.CoeffBound r F B' := fun d => (h d).trans h'

lemma CoeffBound.restrict (h : w.CoeffBound r F B) (hs : ∀ i, 0 ≤ s i) (hsr : s ≤ r) :
    w.CoeffBound s F B :=
  fun d => (mul_le_mul_of_nonneg_left (monomialValue_mono d hs hsr) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.nonneg (h : w.CoeffBound r F B) : 0 ≤ B := by
  exact (w.v.nonneg (constantCoeff F)).trans (by simpa [monomialValue] using h 0)

lemma Sums.coeffBound {a : ℂ} (ha : w.Sums F x a) :
    ∃ B, w.CoeffBound (fun i => w.v (x i)) F B := by
  simpa only [CoeffBound, map_mul, v_monomialValue] using (sums_iff.mp ha).term_bound

lemma Converges.coeffBound (h : w.Converges r F) (hs : ∀ i, 0 ≤ s i)
    (hsr : ∀ i, s i < r i) : ∃ B, w.CoeffBound s F B := by
  choose x hx hx' using fun i => w.dense_values (hs i) (hsr i)
  obtain ⟨B, hB⟩ := (h.hasSeries x hx').coeffBound
  exact ⟨B, hB.restrict hs fun i => (hx i).le⟩

/-! ### Geometric decay -/

lemma CoeffBound.term_le (h : w.CoeffBound r F B) (hx : x ∈ w.cdisc r) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (v_monomialValue_le d hx) (w.v.nonneg _)).trans (h d)

lemma CoeffBound.term_le_mul (h : w.CoeffBound r F B)
    {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ w.cdisc (fun i => a * r i)) (d : ι →₀ ℕ) :
    w.v (coeff d F * monomialValue d x) ≤ B * a ^ d.degree := by
  rw [map_mul]
  apply (mul_le_mul_of_nonneg_left (v_monomialValue_le d hx) (w.v.nonneg _)).trans
  rw [monomialValue_mul, monomialValue_const, mul_comm (a ^ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h d) (pow_nonneg ha _)

variable [Finite ι]

lemma sum_pow_degree_le {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (s : Finset (ι →₀ ℕ)) :
    ∑ d ∈ s, a ^ d.degree ≤ (1 - a)⁻¹ ^ Nat.card ι := by
  classical
  letI := Fintype.ofFinite ι
  let t (i : ι) := s.image (fun d => d i)
  let u := s.image (fun d : ι →₀ ℕ => ⇑d)
  have hsub : u ⊆ Fintype.piFinset t := by
    intro f hf
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hd
  calc
    _ = ∑ f ∈ u, ∏ i, a ^ f i := by
      rw [Finset.sum_image DFunLike.coe_injective.injOn]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← monomialValue_const, monomialValue, Finsupp.prod_pow]
    _ ≤ ∑ f ∈ Fintype.piFinset t, ∏ i, a ^ f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ i, ∑ n ∈ t i, a ^ n := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : ι, (1 - a)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      have hs := hasSum_geometric_of_lt_one ha ha'
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg ha _)
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma summable_pow_degree {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Summable (fun d : ι →₀ ℕ => a ^ d.degree) :=
  summable_of_sum_le (fun _ => pow_nonneg ha _) (sum_pow_degree_le ha ha')

lemma CoeffBound.converges (h : w.CoeffBound r F B) : w.Converges r F := by
  intro x hx
  obtain ⟨a, ha, ha', hx⟩ := w.exists_disc_mul hx
  exact exists_hasSum ((summable_pow_degree ha.le ha').mul_left B)
    (h.term_le_mul ha.le (w.disc_subset_cdisc hx))

lemma converges_iff_coeffBound :
    w.Converges r F ↔
      ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i < r i) → ∃ B, w.CoeffBound s F B := by
  constructor
  · exact fun h _ hs => h.coeffBound fun i => (hs i).le
  · intro h x hx
    obtain ⟨s, hs, hx'⟩ := w.exists_disc hx
    obtain ⟨_, hB⟩ := h s (w.disc_pos hx') hs
    exact hB.converges x hx'

/-- Uniform approximation by partial sums, uniformly in the series
subject only to a coefficient bound on a larger disc. -/
lemma eventually_trunc (w : World) (hsr : ∀ i, s i < r i) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ F : MvPowerSeries ι ℂ, w.CoeffBound r F B →
      ∀ x ∈ w.cdisc s, w.v ((truncPoly t F).eval x - w.sum F x) ≤ ε := by
  classical
  obtain ⟨a, ha, ha', has⟩ := exists_mul hsr
  obtain ⟨t₀, ht₀⟩ := summable_iff_vanishing.mp
    ((summable_pow_degree (ι := ι) ha.le ha').mul_left B) _ (gt_mem_nhds he)
  filter_upwards [eventually_ge_atTop t₀] with t ht F hF x hx
  have hl := (hF.converges.hasSeries x (w.cdisc_subset_disc hsr hx)).limit
  rw [w.v.map_sub]
  apply le_of_tendsto (hl.sub (limit_const (a := (truncPoly t F).eval x))).norm
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [eval_truncPoly, eval_truncPoly, ← Finset.sum_sdiff_eq_sub hu]
  apply (w.triangle_sum _ _).trans
  have hx' := w.disc_subset_cdisc (w.cdisc_subset_disc has hx)
  apply (Finset.sum_le_sum (fun d _ => hF.term_le_mul ha.le hx' d)).trans
  exact le_of_lt (ht₀ _ (Finset.disjoint_left.mpr fun _ hd hd' =>
    (Finset.mem_sdiff.mp hd).2 (ht hd')))

lemma HasSeries.eventually_trunc (hf : w.HasSeries r f F) (hs : ∀ i, s i < r i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x ∈ w.cdisc s, w.v ((truncPoly t F).eval x - f x) ≤ ε := by
  by_cases h : ∀ i, 0 ≤ s i
  · choose r' h₁ h₂ using fun i => _root_.exists_between (hs i)
    obtain ⟨B, hB⟩ := hf.converges.coeffBound (fun i => (h i).trans (h₁ i).le) h₂
    filter_upwards [w.eventually_trunc h₁ B he] with t ht x hx
    rw [← hf.sum_eq (w.cdisc_subset_disc hs hx)]
    exact ht F hB x hx
  · exact Eventually.of_forall fun _ _ hx => (h (w.cdisc_nonneg hx)).elim

lemma HasSeries.analytic (hf : w.HasSeries r f F) : w.Analytic r f := by
  intro s hs ε he
  obtain ⟨_, ht⟩ := (hf.eventually_trunc hs he).exists
  exact ⟨_, ht⟩

lemma Converges.analytic (h : w.Converges r F) : w.Analytic r (w.sum F) :=
  h.hasSeries.analytic

/-! ### Coefficientwise limits -/

variable {α : Type*} {l : Filter α} [l.NeBot] {P : α → MvPowerSeries ι ℂ}

omit [Finite ι] in
lemma coeffBound_of_limit (h : ∀ᶠ a in l, w.CoeffBound r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) : w.CoeffBound r F B := by
  intro d
  exact le_of_tendsto ((hc d).norm.mul_const _) (h.mono fun _ ha => ha d)

lemma limit_sum_of_coeffBound (h : ∀ᶠ a in l, w.CoeffBound r (P a) B)
    (hc : ∀ d, w.Limit l (fun a => coeff d (P a)) (coeff d F)) (hx : x ∈ w.disc r) :
    w.Limit l (fun a => w.sum (P a) x) (w.sum F x) := by
  have hF := coeffBound_of_limit h hc
  refine limit_iff.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨t, ht⟩ := (w.eventually_trunc hx B he').exists
  let y (A : MvPowerSeries ι ℂ) := (truncPoly t A).eval x
  have hl : w.Limit l (fun a => y (P a)) (y F) := by
    simp only [y, eval_truncPoly]
    exact limit_sum t fun d _ => (hc d).mul limit_const
  filter_upwards [h, limit_iff.mp hl _ he'] with a ha hy
  apply (w.v.sub_le _ (y (P a)) _).trans
  rw [w.v.map_sub]
  have hx' : x ∈ w.cdisc (fun i => w.v (x i)) := fun _ => le_rfl
  calc
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add (ht _ ha _ hx')
      ((w.v.sub_le _ (y F) _).trans (add_le_add hy (ht _ hF _ hx')))
    _ = ε := by ring

end OAI.NumberTheory.RankCircuits.EC.World
