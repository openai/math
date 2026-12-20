module
public import OAI.NumberTheory.ShaAV.MX.RI.Alphabet

/-!
# Coefficientwise corrections with degree-dependent cost

Unweighted triangle inequalities applied at every step of a
recursive lift could cause superlinear cost when there are many
correction terms. We charge each term according to the degree of
its displacement and use summability over the positive cone.
-/

namespace SAV.MX.RI.Alphabet

open MvPowerSeries

variable {σ : Type} [Fintype σ] {w : σ → ℕ} [hw : Fact (∀ i, 0 < w i)] {m : ℕ}

private lemma geom (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.exp (-(i+1 : ℝ)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← mul_le_mul_iff_left₀ (Real.exp_pos 1), Finset.sum_range_succ', add_mul,
      Finset.sum_mul]
    have aux (a : ℝ) : -(a+1)+1 = -a := by ring
    simp only [← Real.exp_add, Nat.cast_add, Nat.cast_one, Nat.cast_zero, aux, neg_zero,
      Real.exp_zero, one_mul]
    exact le_trans (add_le_add_left ih _) (Real.add_one_le_exp 1)

private lemma kraft (c : ℝ) :
    ∑ d : Taylor.idx w m, Real.exp (c - (d.val.degree + Fintype.card σ : ℝ)) ≤ Real.exp c := by
  classical
  simp only [sub_eq_add_neg, Real.exp_add, ← Finset.mul_sum]
  apply mul_le_of_le_one_right (Real.exp_nonneg _)
  let e : Taylor.idx w m ↪ (σ → ℕ) := ⟨fun d ↦ d.val,
    fun _ _ h ↦ Taylor.idx.val_injective (DFunLike.coe_injective h)⟩
  let F (_ : σ) (n : ℕ) := Real.exp (-(n+1 : ℝ))
  let s (_ : σ) := Finset.range (m+1)
  have he : Finset.univ.map e ⊆ Fintype.piFinset s := by
    intro _ hx
    obtain ⟨d,_,rfl⟩ := Finset.mem_map.mp hx
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (d.val.le_degree i).trans ((Taylor.degree_le_weight hw.out d.val).trans d.property)
  calc
    _ = ∑ x ∈ Finset.univ.map e, ∏ i, F i (x i) := by
      simp [Finset.sum_map, F, ← Real.exp_sum, e, Finsupp.degree_eq_sum, Finset.sum_add_distrib]
      rfl
    _ ≤ ∏ i, ∑ n ∈ s i, F i n := by
      rw [Finset.prod_univ_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg he (by unfold F; intros; positivity)
    _ ≤ 1 := Finset.prod_le_one₀ (by unfold F; intros; positivity) (fun _ _ ↦ geom _)

private lemma expansion (μ : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    Taylor.cut w m (∑ d : Taylor.idx w m, (coeff d.val f) • monomial (μ+d.val) 1) =
      Taylor.cut w m (monomial μ 1 * f) := by
  classical
  have h : Taylor.cut w m f =
      Taylor.cut w m (∑ d : Taylor.idx w m, (coeff d.val f) • monomial d.val 1) := by
    rw [Taylor.cut_eq_cut_iff]
    intro d hd
    let j : Taylor.idx w m := ⟨d,hd⟩
    change coeff j.val f = coeff j.val _
    simp [map_sum, coeff_monomial]
  rw [map_mul, h, ← map_mul, Finset.mul_sum]
  simp only [mul_smul_comm, monomial_mul_monomial, one_mul]

variable {ι : Type} [Fintype ι] {A : Alphabet ι σ}
  {C c a : ℝ} {n r : ℕ} {f : MvPowerSeries σ ℂ}

/-- Cost to charge a correction term. The final 1 allows one subtraction. -/
@[expose] public noncomputable def charge (σ : Type) [Fintype σ]
    (C r a t : ℝ) : ℝ := a + C * (r + t) + t + Fintype.card σ + 1

private lemma lift_shift (μ : σ →₀ ℕ)
    (h : ∀ d : σ →₀ ℕ, (μ+d).weight w ≤ m → coeff d f ≠ 0 →
      Short A.K A.S (a + C * (r + d.degree)) (coeff d f) ∧
        A.Jet n (c - charge σ C r a d.degree) w m (monomial (μ+d) 1)) :
    A.Jet n (c-1) w m (monomial μ 1 * f) := by
  classical
  refine Jet.congr (Jet.sum _ (kraft (c-1)) ?_) (expansion μ f)
  intro d
  by_cases hd : (μ+d.val).weight w ≤ m
  · by_cases hz : coeff d.val f = 0
    · rw [hz, zero_smul]
      exact Jet.zero
    · obtain ⟨hs,hj⟩ := h d.val hd hz
      exact (hj.smul hs).mono (by unfold charge; linarith)
  · apply Jet.congr Jet.zero
    rw [Taylor.cut_eq_cut_iff]
    intro e he
    have hne : μ + d.val ≠ e := by rintro rfl; exact hd he
    simp [coeff_monomial, Ne.symm hne]

/-- Lift a shifted represented series by lifting all relevant monomials. -/
public lemma Growth.lift (h : A.Growth C) (hf : A.Spells r a f) (μ : σ →₀ ℕ)
    (hl : ∀ d : σ →₀ ℕ, (μ+d).weight w ≤ m →
      A.Jet n (c - charge σ C r a d.degree) w m (monomial (μ+d) 1)) :
    A.Jet n c w m (monomial μ 1 * f) :=
  (lift_shift μ (fun d hd _ ↦ ⟨h.coeff hf d, hl d hd⟩)).mono (by linarith)

/-- Lift `x^(μ+j)` by lifting `x^μ*f` and correcting its other terms. -/
public lemma Growth.repair (h : A.Growth C) (hf : A.Spells r a f) (μ j : σ →₀ ℕ)
    (hj : MvPowerSeries.coeff j f = 1)
    (h0 : A.Jet n (c-1) w m (monomial μ 1 * f))
    (hl : ∀ d : σ →₀ ℕ, (μ+d).weight w ≤ m → d ≠ j → MvPowerSeries.coeff d f ≠ 0 →
      A.Jet n (c - charge σ C r a d.degree) w m (monomial (μ+d) 1)) :
    A.Jet n c w m (monomial (μ+j) 1) := by
  classical
  have he : A.Jet n (c-1) w m (monomial μ 1 * (f - monomial j 1)) := by
    apply lift_shift (C := C) (r := r) (a := a)
    intro d hd
    by_cases hne : d = j
    · simp [hne, hj]
    · rw [map_sub, coeff_monomial]
      simp only [hne, if_false, sub_zero]
      exact fun hz ↦ ⟨h.coeff hf d, hl d hd hne hz⟩
  simpa [mul_sub, monomial_mul_monomial] using h0.sub he

variable {t t' x x' a' : ℝ}

public lemma charge_le (hC : 0 ≤ C) (hx : x ≤ x') (ha : a ≤ a') (ht : t ≤ t') :
    charge σ C x a t ≤ charge σ C x' a' t' := by
  unfold charge
  gcongr

public lemma charge_lower (hC : 0 ≤ C) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    a ≤ charge σ C x a t - 1 := by
  unfold charge
  linarith [mul_nonneg hC (add_nonneg hx ht), Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]

public lemma charge_nonneg (hC : 0 ≤ C) (hx : 0 ≤ x) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ charge σ C x a t := by
  unfold charge
  positivity

public lemma charge_scale {k : ℝ} (hk : 1 ≤ k) (hC : 0 ≤ C)
    (hx : x ≤ x' * k) (ha : a ≤ a' * k) (ht : t ≤ t' * k) :
    charge σ C x a t ≤ charge σ C x' a' t' * k := by
  refine (charge_le hC hx ha ht).trans ?_
  unfold charge
  linarith only [hk, mul_le_mul_of_nonneg_left hk
    (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))]

end SAV.MX.RI.Alphabet
