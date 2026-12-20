module

public import OAI.NumberTheory.ShaAV.Analytic.Algebra

/-!
# Schwarz bounds on polydiscs

We obtain sharp estimates by bounding coefficients of all powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

variable [Finite ι]

lemma CoeffBound.gauss [Mist.Ultra w.v] (h : w.CoeffBound r F B) :
    w.Gauss r F B := by
  refine ⟨h.converges, fun x hx => ?_⟩
  have hl := (h.converges.hasSeries x hx).limit
  apply le_of_tendsto hl.norm
  refine Eventually.of_forall fun t => ?_
  rw [eval_truncPoly]
  simpa [w.loss_ultra] using w.v_sum t _ h.nonneg
    (fun d _ => h.term_le (w.disc_subset_cdisc hx) d)

lemma gauss_iff_coeffBound [Mist.Ultra w.v] (hr : ∀ i, 0 < r i) :
    w.Gauss r F B ↔ w.CoeffBound r F B :=
  ⟨fun h => h.coeffBound hr, CoeffBound.gauss⟩

lemma gauss_one_iff [Mist.Ultra w.v] :
    w.Gauss (fun _ => 1) F B ↔ ∀ d, w.v (coeff d F) ≤ B := by
  rw [gauss_iff_coeffBound (fun _ => zero_lt_one)]
  simp [CoeffBound, monomialValue_const]

lemma CoeffBound.gauss_shrink (h : w.CoeffBound r F B) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) :
    w.Gauss (fun i => a * r i) F (B * w.loss ((1 - a)⁻¹ ^ Nat.card ι)) := by
  refine Gauss.of_pos fun hpos => ?_
  have hle (i) : a * r i ≤ r i :=
    mul_le_of_le_one_left (pos_of_mul_pos_right (hpos i) ha.le).le ha'.le
  rcases w.loss_cases ((1 - a)⁻¹ ^ Nat.card ι) with ⟨hloss, _⟩|⟨hloss, hu⟩
  · rw [hloss]
    have hc := h.converges.restrict hle
    refine ⟨hc, fun x hx => ?_⟩
    apply le_of_tendsto (hc.hasSeries x hx).limit.norm
    refine Eventually.of_forall fun t => ?_
    rw [eval_truncPoly]
    apply (w.triangle_sum t _).trans
    apply (Finset.sum_le_sum (fun d _ =>
      h.term_le_mul ha.le (w.disc_subset_cdisc hx) d)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pow_degree_le ha.le ha' t) h.nonneg
  · rw [hloss, mul_one]
    exact h.gauss.restrict hle

private lemma pow_trick {x y c : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * c) : x ≤ y := by
  rcases hy.eq_or_lt with rfl|hy
  · simpa using h 1
  by_contra! hxy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div hy).mpr hxy)
  rw [div_pow, lt_div_iff₀ (pow_pos hy _), mul_comm] at hn
  exact hn.not_ge (h n)

/-- A sufficient (and for positive radii necessary) condition for a
supremum bound, in terms of all powers. -/
lemma gauss_of_coeffBound_pow
    (h : ∀ n : ℕ, w.CoeffBound r (F ^ n) (B ^ n)) : w.Gauss r F B := by
  have h₁ : w.CoeffBound r F B := by simpa using h 1
  refine ⟨h₁.converges, fun x hx => ?_⟩
  obtain ⟨a, ha, ha', hx'⟩ := w.exists_disc_mul hx
  refine pow_trick (c := w.loss ((1 - a)⁻¹ ^ Nat.card ι)) h₁.nonneg fun n => ?_
  rw [← map_pow, ← h₁.converges.sum_pow n hx]
  exact ((h n).gauss_shrink ha ha').bound x hx'

omit [Finite ι] in
lemma monomialValue_add {R : Type*} [CommMonoid R] (d e : ι →₀ ℕ) (x : ι → R) :
    monomialValue (d + e) x = monomialValue d x * monomialValue e x :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Sharp transfer of a sup norm bound through an arbitrary change
of radii, assuming bounds on the ratio of monomial weights on the
support. -/
lemma Gauss.transfer (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d, MvPowerSeries.coeff d F ≠ 0 →
      monomialValue d s ≤ c * monomialValue d r) :
    w.Gauss s F (c * B) := by
  classical
  refine Gauss.of_pos fun hs => ?_
  have hp (n : ℕ) (d : ι →₀ ℕ) (hd : MvPowerSeries.coeff d (F ^ n) ≠ 0) :
      monomialValue d s ≤ c ^ n * monomialValue d r := by
    induction n generalizing d with
    | zero =>
      have : d = 0 := by simpa [coeff_one] using hd
      simp [this, monomialValue]
    | succ n ih =>
      rw [pow_succ, coeff_mul] at hd
      obtain ⟨⟨a, b⟩, hab, hab'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have ha : MvPowerSeries.coeff a (F ^ n) ≠ 0 := left_ne_zero_of_mul hab'
      have hb : MvPowerSeries.coeff b F ≠ 0 := right_ne_zero_of_mul hab'
      have hab : a + b = d := Finset.mem_antidiagonal.mp hab
      rw [← hab, monomialValue_add, monomialValue_add, pow_succ, mul_mul_mul_comm]
      exact mul_le_mul (ih a ha) (h b hb) (monomialValue_pos b hs).le
        (mul_nonneg (pow_nonneg hc _) (monomialValue_pos a hr).le)
  refine gauss_of_coeffBound_pow fun n d => ?_
  by_cases hd : MvPowerSeries.coeff d (F ^ n) = 0
  · rw [hd, map_zero, zero_mul]
    exact pow_nonneg (mul_nonneg hc (hF.nonneg hr)) _
  apply (mul_le_mul_of_nonneg_left (hp n d hd) (w.v.nonneg _)).trans
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hF.pow n).coeffBound hr d) (pow_nonneg hc _)

variable {a : ℝ}

/-- Schwarz bound with vanishing of low-degree coefficients. -/
lemma Gauss.shrink_pow (hF : w.Gauss r F B) (n : ℕ)
    (h₀ : ∀ d : ι →₀ ℕ, d.degree < n → MvPowerSeries.coeff d F = 0)
    (ha : 0 < a) (ha' : a ≤ 1) :
    w.Gauss (fun i => a * r i) F (a ^ n * B) := by
  refine Gauss.of_pos fun hpos => ?_
  have hr i := pos_of_mul_pos_right (hpos i) ha.le
  refine hF.transfer hr (pow_nonneg ha.le _) fun d hd => ?_
  rw [monomialValue_mul, monomialValue_const]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ha.le ha' (le_of_not_gt fun lt => hd (h₀ d lt)))
    (monomialValue_pos d hr).le

omit [Finite ι] in
private lemma coeff_low_one (h₀ : constantCoeff F = 0)
    (d : ι →₀ ℕ) (hd : d.degree < 1) : coeff d F = 0 := by
  have : d = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
  simpa [this]

lemma Gauss.shrink (hF : w.Gauss r F B) (h₀ : constantCoeff F = 0)
    (ha : 0 < a) (ha' : a ≤ 1) :
    w.Gauss (fun i => a * r i) F (a * B) := by
  simpa using hF.shrink_pow 1 (coeff_low_one h₀) ha ha'

lemma Gauss.lt (hF : w.Gauss r F B) (h₀ : constantCoeff F = 0)
    (hB : 0 < B) (hx : x ∈ w.disc r) :
    w.v (w.sum F x) < B := by
  obtain ⟨a, ha, ha', hx'⟩ := w.exists_disc_mul hx
  exact ((hF.shrink h₀ ha ha'.le).bound x hx').trans_lt
    (mul_lt_of_lt_one_left hB ha')

lemma Gauss.schwarz_pow (hF : w.Gauss r F B) (n : ℕ)
    (h₀ : ∀ d : ι →₀ ℕ, d.degree < n → MvPowerSeries.coeff d F = 0)
    (hx : x ∈ w.disc r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (w.sum F x) ≤ a ^ n * B := by
  have hr := w.disc_pos hx
  rcases lt_or_ge a 1 with ha'|ha'
  · apply ge_of_tendsto (((continuous_id'.pow n).mul continuous_const).continuousWithinAt
      (s := Set.Ioi a))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha')] with b hb hb'
    exact (hF.shrink_pow n h₀ (ha.trans_lt hb) (le_of_lt hb')).bound x
      (fun i => (hxa i).trans_lt (mul_lt_mul_of_pos_right hb (hr i)))
  · exact (hF.bound x hx).trans (le_mul_of_one_le_left (hF.nonneg hr) (one_le_pow₀ ha'))

lemma Gauss.schwarz (hF : w.Gauss r F B) (h₀ : constantCoeff F = 0)
    (hx : x ∈ w.disc r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (w.sum F x) ≤ a * B := by
  simpa using hF.schwarz_pow 1 (coeff_low_one h₀) hx ha hxa

lemma Analytic.schwarz (hf : w.Analytic r f) (h₀ : f 0 = 0)
    (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B)
    (hx : x ∈ w.disc r) (ha : 0 ≤ a) (hxa : ∀ i, w.v (x i) ≤ a * r i) :
    w.v (f x) ≤ a * B := by
  rw [← hf.sum_series hx]
  exact (hf.gauss hb).schwarz ((hf.constantCoeff_series (w.disc_pos hx)).trans h₀) hx ha hxa

end OAI.NumberTheory.RankCircuits.EC.World
