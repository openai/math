module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Paired
public import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly
import OAI.NumberTheory.Transcendence.Exponential.Transport.PadicRound
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-! # Approximating overconvergent functions

We track a positive decay rate a for coefficients. After scaling, all
approximations and polynomial compositions (with integral coefficients)
have coefficient bound exp(-a * degree). Thus final truncation to linear
degree suffices at exponential precision, regardless of the degree of the
polynomial on the left. Rounding also achieves the small height requirement.
-/

public section

open Filter MvPolynomial Real IsUltrametricDist

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Dagger

open Transport

variable {p : ℕ} [Fact p.Prime]
variable {ι κ : Type}

private lemma bounded_induction {M : MvPolynomial ι ℂ_[p] → Prop} (B : ℝ) (hB : 0 ≤ B)
    (const : ∀ c, ‖c‖ ≤ B → M (C c))
    (add : ∀ f g, M f → M g → M (f + g))
    (mul_X : ∀ f i, M f → M (f * X i))
    {f} (hf : ∀ d, ‖coeff d f‖ ≤ B) : M f := by
  have mono (c) (hc : ‖c‖ ≤ B) (d : ι →₀ ℕ) : M (monomial d c) := by
    induction d using Finsupp.induction_single_one with
    | zero => exact const c hc
    | step d i ih => simpa [X, monomial_mul_monomial] using mul_X _ i ih
  rw [f.as_sum]
  exact Finset.sum_induction _ M add (by simpa using const 0 (by simpa)) fun d _ => mono _ (hf d) d

variable {A : Type} [NormedCommRing A] [NormOneClass A] [NormedAlgebra ℂ_[p] A]
  [IsUltrametricDist A]

lemma aeval_le (f : MvPolynomial ι ℂ_[p]) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ d, ‖coeff d f‖ ≤ B) (x : ι → A) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖aeval x f‖ ≤ B := by
  refine bounded_induction (M := fun g => ‖aeval x g‖ ≤ B) B hB ?_ ?_ ?_ hf
  · intro c hc
    simpa using hc
  · intro f g h1 h2
    rw [map_add]
    exact (norm_add_le_max ..).trans (max_le h1 h2)
  · intro f i h
    rw [map_mul, aeval_X]
    exact (norm_mul_le ..).trans ((mul_le_mul h (hx i) (norm_nonneg _) hB).trans (mul_one _).le)

lemma close_trans {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {δ : ℝ} {x y z : E} (hxy : ‖x - y‖ ≤ δ) (hyz : ‖y - z‖ ≤ δ) :
    ‖x - z‖ ≤ δ := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max ..).trans (max_le hxy hyz)

lemma aeval_close (f : MvPolynomial ι ℂ_[p]) (hf : ∀ d, ‖coeff d f‖ ≤ 1)
    (x y : ι → A) (hy : ∀ i, ‖y i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖aeval x f - aeval y f‖ ≤ δ := by
  have hx (i) : ‖x i‖ ≤ 1 := by
    rw [← sub_add_cancel (x i) (y i)]
    exact (norm_add_le_max ..).trans (max_le ((hxy i).trans hδ') (hy i))
  refine (bounded_induction
    (M := fun g => ‖aeval y g‖ ≤ 1 ∧ ‖aeval x g - aeval y g‖ ≤ δ)
    1 zero_le_one ?_ ?_ ?_ hf).2
  · intro c hc
    simp [hc, hδ]
  · rintro a b ⟨ha, sa⟩ ⟨hb, sb⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact ⟨(norm_add_le_max ..).trans (max_le ha hb), (norm_add_le_max ..).trans (max_le sa sb)⟩
  · rintro a i ⟨ha, sa⟩
    rw [map_mul, map_mul, aeval_X, aeval_X]
    refine ⟨(norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (hy i)), ?_⟩
    apply close_trans (y := aeval y a * x i)
    · rw [← sub_mul]
      exact (norm_mul_le ..).trans ((mul_le_mul sa (hx i) (norm_nonneg _) hδ).trans (mul_one _).le)
    · rw [← mul_sub]
      exact (norm_mul_le ..).trans ((mul_le_mul ha (hxy i) (norm_nonneg _) zero_le_one).trans
        (one_mul _).le)

/-- Coefficient decay estimate at rate a. -/
@[expose] def Decay (a : ℝ) (g : MvPolynomial ι ℂ_[p]) : Prop :=
  ∀ d, ‖coeff d g‖ ≤ exp (-(a * d.degree))

variable {a : ℝ} {f g : MvPolynomial ι ℂ_[p]}

lemma Decay.const {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) :
    Decay a (C c : MvPolynomial ι ℂ_[p]) := by
  classical
  intro d
  rw [coeff_C_apply]
  split
  · subst d; simpa using hc
  · simp [exp_nonneg]

lemma Decay.add (hf : Decay a f) (hg : Decay a g) : Decay a (f + g) := by
  intro d
  rw [coeff_add_apply]
  exact (norm_add_le_max ..).trans (max_le (hf d) (hg d))

lemma Decay.mul (hf : Decay a f) (hg : Decay a g) : Decay a (f * g) := by
  classical
  intro d
  rw [coeff_mul_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (exp_nonneg _)
  intro i hi
  rw [norm_mul, ← Finset.mem_antidiagonal.mp hi, map_add, Nat.cast_add, mul_add,
    neg_add, exp_add]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (exp_nonneg _)

lemma Decay.le_one (ha : 0 ≤ a) (hf : Decay a f) (d) : ‖coeff d f‖ ≤ 1 :=
  (hf d).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma Decay.compose (hf : ∀ d, ‖coeff d f‖ ≤ 1)
    (x : ι → MvPolynomial κ ℂ_[p]) (hx : ∀ i, Decay a (x i)) :
    Decay a (aeval x f) := by
  refine bounded_induction (M := fun g => Decay a (aeval x g)) 1 zero_le_one ?_ ?_ ?_ hf
  · intro c hc
    rw [aeval_C]
    exact Decay.const hc
  · intro f g h k
    rw [map_add]
    exact h.add k
  · intro f i h
    rw [map_mul, aeval_X]
    exact h.mul (hx i)

/-! ## Truncation and rounding -/

private lemma exists_coeff {R : Type} [CommRing R] (c : (ι →₀ ℕ) → R) (s : Finset (ι →₀ ℕ))
    (h : ∀ d, d ∉ s → c d = 0) :
    ∃ g : MvPolynomial ι R, ∀ d, coeff d g = c d := by
  classical
  refine ⟨∑ d ∈ s, monomial d (c d), fun d => ?_⟩
  simp [coeff_sum_apply]
  exact fun hd => (h d hd).symm

variable (ρ : qbar →+* ℂ_[p])

lemma Decay.round (hf : Decay a f) (ha : 0 ≤ a) (B : ℝ) (hB : 2 ≤ B) :
    ∃ g : MvPolynomial ι qbar, SmallPoly B g ∧
      ∀ d, ‖coeff d (f - g.map ρ)‖ ≤ exp (-(a * B)) := by
  let δ := exp (-(a * B))
  have per (d) : ∃ z, (‖coeff d f‖ ≤ δ → z = 0) ∧
      ‖ρ z - coeff d f‖ ≤ δ ∧ IsIntegral ℤ z ∧ ∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ 3 := by
    by_cases h : ‖coeff d f‖ ≤ δ
    · exact ⟨0, fun _ => rfl, by simpa, isIntegral_zero, by simp⟩
    obtain ⟨z, hz⟩ := SmallPoly.round_padic ρ _ (hf.le_one ha d) δ (exp_pos _)
    exact ⟨z, fun k => (h k).elim, hz⟩
  choose c cut approx integ small using per
  obtain ⟨g, hg⟩ := exists_coeff c f.support fun d hd => cut d (by
    have hzero : coeff d f = 0 := notMem_support_iff.mp hd
    rw [hzero, norm_zero]
    exact exp_nonneg _)
  refine ⟨g, ⟨?_, fun d => hg d ▸ integ d, ?_⟩, ?_⟩
  · apply le_trans (b := (⌊B⌋₊ : ℝ)) _ (Nat.floor_le (by linarith))
    rw [Nat.cast_le, totalDegree_le_iff]
    intro d hd
    apply Nat.le_floor
    by_contra! h
    apply mem_support_iff.mp hd
    change coeff d g = 0
    rw [hg]
    exact cut d ((hf d).trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h.le ha))))
  · intro σ d
    rw [hg]
    exact (small d σ).trans (by linarith [add_one_le_exp B])
  · intro d
    rw [coeff_sub_apply, coeff_map_apply, hg, norm_sub_rev]
    exact approx d

/-! ## Washnitzer series -/

namespace Series

variable (s : Series p κ)

/-- Rate statement after scaling the function by c. -/
@[expose] def Rate (c : ℂ_[p]) (a : ℝ) : Prop :=
  ∀ n d, ‖coeff d (C c * s.term n)‖ ≤ exp (-(a * n))

lemma exists_rate : ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ a ≤ a₀, ∀ c, ‖c‖ ≤ δ → s.Rate c a := by
  obtain ⟨a₀, ha, b, h⟩ := s.decay
  refine ⟨a₀, ha, exp (-b), exp_pos _, fun a ha' c hc n d => ?_⟩
  rw [coeff_C_mul_apply, norm_mul]
  apply (mul_le_mul hc (h n d) (norm_nonneg _) (exp_nonneg _)).trans
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) n)]

theorem exists_uniform_rate [Finite ι] (z : ι → Series p κ) :
    ∃ (t : qbar), IsUnit t ∧ ∃ a : ℝ, 0 < a ∧ ∀ i, (z i).Rate (ρ t) a := by
  let t (n : ℕ) : qbar := p ^ n
  have lt : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    rw [norm_algebraMap']
    exact Padic.norm_p_lt_one
  have lim : Tendsto (fun n => ‖ρ (t n)‖) atTop (nhds 0) := by
    simpa [t] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt
  have ev : ∀ᶠ n in atTop, ∀ i, (z i).Rate (ρ (t n)) ‖ρ (t n)‖ := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a, ha, δ, hδ, h⟩ := (z i).exists_rate
    filter_upwards [lim.eventually (ge_mem_nhds ha), lim.eventually (ge_mem_nhds hδ)]
      with n hn hn'
    exact h _ hn _ hn'
  obtain ⟨n, hn⟩ := ev.exists
  have t₀ : IsUnit (t n) := Ne.isUnit (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  exact ⟨_, t₀, _, norm_pos_iff.mpr (t₀.map ρ).ne_zero, hn⟩

noncomputable def trunc (c : ℂ_[p]) (B : ℝ) :=
  ∑ n ∈ Finset.range ⌈B⌉₊, C c * s.term n

variable {s} {c : ℂ_[p]}
lemma Rate.decay (h : s.Rate c a) (ha : 0 ≤ a) (B : ℝ) :
    Decay a (s.trunc c B) := by
  intro d
  rw [trunc, coeff_sum_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (exp_nonneg _)
  intro n _
  by_cases hd : d ∈ (s.term n).support
  · have le : d.degree ≤ n := totalDegree_le_iff.mp (s.degree n) d hd
    exact (h n d).trans (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) ha)))
  · have hzero : coeff d (s.term n) = 0 := notMem_support_iff.mp hd
    rw [coeff_C_mul_apply, hzero, mul_zero, norm_zero]
    exact exp_nonneg _

/-- Representation after scaling. -/
@[expose] def Represents (s : Series p κ) (c : ℂ_[p]) (x : κ → A) (y : A) : Prop :=
  HasSum (fun n => aeval x (C c * s.term n)) y

omit [NormOneClass A] [IsUltrametricDist A] in
lemma represents_of_hasSum (x : κ → A) (y : A)
    (h : HasSum (fun n => aeval x (s.term n)) y) (c : ℂ_[p]) :
    s.Represents c x (algebraMap ℂ_[p] A c * y) := by
  simp only [Represents, map_mul, aeval_C]
  exact h.mul_left _

lemma Rate.trunc_close (h : s.Rate c a) (ha : 0 ≤ a) (B : ℝ)
    (x : κ → A) (hx : ∀ j, ‖x j‖ ≤ 1) (y : A) (hy : s.Represents c x y) :
    ‖y - aeval x (s.trunc c B)‖ ≤ exp (-(a * B)) := by
  rw [trunc, map_sum]
  unfold Represents HasSum at hy
  apply le_of_tendsto ((hy.sub_const _).norm)
  filter_upwards [eventually_ge_atTop (Finset.range ⌈B⌉₊)] with t ht
  rw [← Finset.sum_sdiff_eq_sub ht]
  apply norm_sum_le_of_forall_le_of_nonneg (exp_nonneg _)
  intro n hn
  have le : B ≤ n := Nat.ceil_le.mp
    (le_of_not_gt (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hn).2))
  exact (aeval_le _ (exp_nonneg _) (h n) x hx).trans
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left le ha)))

theorem approximate (z : ι → Series p κ) (hz : ∀ i, (z i).Rate c a)
    (ha : 0 ≤ a) (B : ℝ) (hB : 2 ≤ B)
    (hf : ∀ d, ‖coeff d f‖ ≤ 1) :
    ∃ g : MvPolynomial κ qbar, SmallPoly B g ∧
      ∀ {A' : Type} [NormedCommRing A'] [NormOneClass A'] [NormedAlgebra ℂ_[p] A']
        [IsUltrametricDist A']
        (x : κ → A'), (∀ j, ‖x j‖ ≤ 1) →
        ∀ y : ι → A', (∀ i, (z i).Represents c x (y i)) →
          ‖aeval y f - aeval x (g.map ρ)‖ ≤ exp (-(a * B)) := by
  let q i := (z i).trunc c B
  have hq (i) : Decay a (q i) := (hz i).decay ha B
  obtain ⟨g, small, hg⟩ := (Decay.compose hf q hq).round ρ ha B hB
  refine ⟨g, small, ?_⟩
  intro A' _ _ _ _ x hx y hy
  apply close_trans (y := aeval x (aeval q f))
  · rw [← AlgHom.comp_apply, aeval_unique ((aeval x).comp (aeval q))]
    simp only [Function.comp_def, AlgHom.comp_apply, aeval_X]
    apply aeval_close _ hf
    · exact fun i => aeval_le _ zero_le_one ((hq i).le_one ha) x hx
    · exact exp_nonneg _
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (by linarith)))
    · exact fun i => (hz i).trunc_close ha B x hx _ (hy i)
  · rw [← map_sub]
    exact aeval_le _ (exp_nonneg _) hg x hx

/-! ## Polynomial approximation for rational domains -/

variable (s)

lemma hasSum_value (x : κ → ℂ_[p]) (hx : ∀ i, ‖x i‖ ≤ 1) :
    HasSum (fun n => aeval x (s.term n)) (s.value x) := by
  simp only [value, ← aeval_eq_eval]
  apply Summable.hasSum
  obtain ⟨a, ha, b, h⟩ := s.decay
  apply ((summable_geometric_of_lt_one (exp_nonneg (-a)) (exp_lt_one_iff.mpr (by linarith)))
    |>.mul_left (exp b)).of_norm_bounded
  intro n
  rw [← exp_nat_mul, ← exp_add, mul_neg, ← sub_eq_add_neg, mul_comm (n : ℝ)]
  exact aeval_le _ (exp_nonneg _) (h n) x hx

theorem poly_approx (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : MvPolynomial κ qbar, ∀ x : κ → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) →
      ‖s.value x - eval₂ ρ x g‖ < δ := by
  obtain ⟨t, ht, a, ha, h⟩ := exists_uniform_rate ρ (fun _ : Unit => s)
  have pos : 0 < ‖ρ t‖ := norm_pos_iff.mpr (ht.map ρ).ne_zero
  have lim : Tendsto (fun B : ℝ => exp (-(a * B))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
  obtain ⟨B, hB, err⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (lim.eventually (gt_mem_nhds (mul_pos pos hδ)))).exists
  obtain ⟨g, -, hg⟩ := approximate ρ (fun _ => s) h ha.le B hB
    (f := X ()) (fun d => by rw [coeff_X_apply]; split <;> simp)
  refine ⟨C (t⁻¹) * g, fun x hx => ?_⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [← norm_mul, mul_sub, eval₂_mul, eval₂_C, map_inv₀, mul_inv_cancel_left₀ (ht.map ρ).ne_zero]
  apply lt_of_le_of_lt _ err
  have v := hg x hx (fun _ => ρ t * s.value x)
    (fun _ => represents_of_hasSum _ _ (s.hasSum_value x hx) (ρ t))
  rwa [aeval_X, aeval_eq_eval, eval_map] at v

end Series
end OAI.NumberTheory.Transcendence.Exponential.Peak.Dagger
