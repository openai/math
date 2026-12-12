module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Exponential growth and polynomial coefficient bounds

We bound the norm of a sequence by exponentials in powers of the underlying
scale. For multivariate polynomial sequences the norm, degree and coefficient
bounds give simultaneous control on their evaluations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
open Filter

variable {I : Type} (c : GrowthScale I)
variable {A B σ : Type*} {d e : ℝ}

def ExpRate [Norm A] (x : I → A) (d : ℝ) : Prop :=
  c.Rate (fun i => Real.log (1 + ‖x i‖)) d

open MvPolynomial
open scoped MvPolynomialNorm

structure PolynomialBounds [SeminormedCommRing A] (P : I → MvPolynomial σ A) (d : ℝ) : Prop where
  degree : c.Rate (fun i => ((P i).totalDegree : ℝ)) d
  size : c.ExpRate P d

/-! ## Exponential bounds -/

section

variable [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] {x y : I → A} {t : I → B}

variable {c}

lemma ExpRate.size (h : c.ExpRate x d) :
    c.Rate (fun i => Real.log (1 + ‖x i‖)) d := h

lemma ExpRate.mono (h : c.ExpRate x d) (hde : d ≤ e) : c.ExpRate x e :=
  h.size.mono hde

private lemma size_nonneg (z : A) : 0 ≤ Real.log (1 + ‖z‖) :=
  Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))

private lemma norm_le_exp_size (z : A) : ‖z‖ ≤ Real.exp (Real.log (1 + ‖z‖)) := by
  rw [Real.exp_log (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

lemma ExpRate.of_norm_le (h : c.ExpRate x d) (ht : ∀ᶠ i in c.U, ‖t i‖ ≤ ‖x i‖) :
    c.ExpRate t d :=
  h.size.of_le (ht.mono fun _ hi =>
    ⟨size_nonneg _, Real.log_le_log (by positivity) (by gcongr)⟩)

lemma ExpRate.of_bound {f : I → ℝ} (h : c.ExpRate f d) (ht : ∀ᶠ i in c.U, ‖t i‖ ≤ f i) :
    c.ExpRate t d :=
  h.of_norm_le (ht.mono fun _ hi => hi.trans (le_abs_self _))

lemma ExpRate.congr (h : c.ExpRate x d) (e : x =ᶠ[c.U] y) : c.ExpRate y d :=
  h.of_norm_le (e.mono fun _ hi => by rw [hi])

lemma ExpRate.norm_le (h : c.ExpRate x d) (hde : d < e) :
    ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (c.k i ^ e) :=
  (h.size.le hde).mono fun _ hi => (norm_le_exp_size _).trans (Real.exp_le_exp.mpr hi)

lemma ExpRate.neg (h : c.ExpRate x d) : c.ExpRate (fun i => -x i) d :=
  h.of_norm_le (.of_forall fun _ => (norm_neg _).le)

lemma ExpRate.norm (h : c.ExpRate x d) : c.ExpRate (fun i => ‖x i‖) d :=
  h.of_norm_le (.of_forall fun _ => (norm_norm _).le)

private lemma log_bound {a : A} {u : ℝ} (hu : 0 ≤ u) (ha : ‖a‖ ≤ Real.exp u) :
    Real.log (1 + ‖a‖) ≤ Real.log 2 + u := by
  have hu' : 1 ≤ Real.exp u := Real.one_le_exp hu
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log zero_lt_two, two_mul]
  exact add_le_add hu' ha

lemma expRate_of_exp {f : I → ℝ} (hd : 0 ≤ d) (hf : c.Rate f d)
    (hx : ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (f i)) : c.ExpRate x d :=
  ((c.rate_const (Real.log 2) hd).add hf.abs).of_le (hx.mono fun _ hi =>
    ⟨size_nonneg _, log_bound (abs_nonneg _) (hi.trans (Real.exp_le_exp.mpr (le_abs_self _)))⟩)

lemma Rate.expRate_exp {f : I → ℝ} (hf : c.Rate f d) (hd : 0 ≤ d) :
    c.ExpRate (fun i => Real.exp (f i)) d :=
  expRate_of_exp hd hf (.of_forall fun _ => (Real.norm_of_nonneg (Real.exp_pos _).le).le)

lemma Poly.expRate (h : c.Poly x) : c.ExpRate x 0 :=
  ((c.poly_const 1).add h.norm).log (.of_forall fun _ => le_add_of_nonneg_right (norm_nonneg _))

private lemma expRate_of_ring {z : I → A} (hx : c.ExpRate x d) (hy : c.ExpRate y d)
    (h : ∀ i, 1 + ‖z i‖ ≤ (1 + ‖x i‖) * (1 + ‖y i‖)) : c.ExpRate z d :=
  (hx.size.add hy.size).of_le (.of_forall fun i => ⟨size_nonneg _, by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (h i)⟩)

lemma ExpRate.add (hx : c.ExpRate x d) (hy : c.ExpRate y d) :
    c.ExpRate (fun i => x i + y i) d := by
  refine expRate_of_ring hx hy fun i => ?_
  linarith only [norm_add_le (x i) (y i), mul_nonneg (norm_nonneg (x i)) (norm_nonneg (y i))]

lemma ExpRate.sub (hx : c.ExpRate x d) (hy : c.ExpRate y d) :
    c.ExpRate (fun i => x i - y i) d := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

lemma ExpRate.along (h : c.ExpRate x d) {J : Type} {V : Ultrafilter J} {u : J → I}
    (hu : Tendsto u V c.U) :
    (c.along u hu).ExpRate (fun j => x (u j)) d :=
  h.size.along hu

variable (c)

lemma expRate_const (a : A) (hd : 0 ≤ d) : c.ExpRate (fun _ => a) d :=
  c.rate_const _ hd

lemma expRate_zero (d : ℝ) : c.ExpRate (fun _ => (0 : A)) d := by
  simp [ExpRate, rate_zero]

end

variable {c}

section

variable [SeminormedRing A] {x y : I → A}

lemma ExpRate.mul (hx : c.ExpRate x d) (hy : c.ExpRate y d) :
    c.ExpRate (fun i => x i * y i) d := by
  refine expRate_of_ring hx hy fun i => ?_
  linarith only [norm_mul_le (x i) (y i), norm_nonneg (x i), norm_nonneg (y i)]

lemma ExpRate.pow (hx : c.ExpRate x d) (hd : 0 ≤ d) (n : ℕ) :
    c.ExpRate (fun i => x i ^ n) d := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact c.expRate_const _ hd
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hx

lemma ExpRate.pow_rate [NormOneClass A] (hx : c.ExpRate x d) {n : I → ℕ}
    (hn : c.Rate (fun i => (n i : ℝ)) e) (h : 0 ≤ d + e) :
    c.ExpRate (fun i => x i ^ n i) (d + e) := by
  refine expRate_of_exp h (hx.size.mul hn) (.of_forall fun i => ?_)
  rw [mul_comm, Real.exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_exp_size _) _)

end

lemma expRate_pi [SeminormedAddCommGroup A] [Fintype σ] {x : I → σ → A}
    (h : ∀ j, c.ExpRate (fun i => x i j) d) :
    c.ExpRate x d := by
  apply (rate_pi fun j => (h j).size).norm.of_le
  refine .of_forall fun i => ⟨size_nonneg _, ?_⟩
  let u (j : σ) := Real.log (1 + ‖x i j‖)
  change Real.log _ ≤ ‖u‖
  rw [Real.log_le_iff_le_exp (by positivity), ← le_sub_iff_add_le',
    pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (norm_nonneg _)))]
  intro j
  rw [le_sub_iff_add_le', ← Real.log_le_iff_le_exp (by positivity)]
  exact (le_abs_self (u j)).trans (norm_le_pi_norm u j)

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-- Transfer when heat grows faster. -/
lemma ExpRate.toSub [SeminormedAddCommGroup A] {x : I → A} (hx : c.ExpRate x d)
    {r : LogScale c.U} (hr : c.PowerLowerBound r.height e) (h : d < e) :
    r.Sub (seqGerm c.U x) := by
  rw [r.sub_seqGerm]
  intro b hb
  filter_upwards [(hx.size.div_const b).vs hr h] with i hi
  rw [div_lt_iff₀' hb] at hi
  exact (norm_le_exp_size _).trans (Real.exp_le_exp.mpr hi.le)

/-! ## Polynomial costs -/

variable [SeminormedCommRing A] [SeminormedCommRing B]
variable {P Q : I → MvPolynomial σ A}

lemma PolynomialBounds.mono (h : c.PolynomialBounds P d) (hde : d ≤ e) : c.PolynomialBounds P e :=
  ⟨h.degree.mono hde, h.size.mono hde⟩

lemma PolynomialBounds.congr (h : c.PolynomialBounds P d) (e : P =ᶠ[c.U] Q) : c.PolynomialBounds Q d :=
  ⟨h.degree.congr (e.mono fun _ hi => by simp only [hi]), h.size.congr e⟩

lemma PolynomialBounds.along (h : c.PolynomialBounds P d) {J : Type} {V : Ultrafilter J} {u : J → I}
    (hu : Tendsto u V c.U) : (c.along u hu).PolynomialBounds (fun j => P (u j)) d :=
  ⟨h.degree.along hu, h.size.along hu⟩

lemma polynomialBounds_const (c : GrowthScale I) (p : MvPolynomial σ A) (hd : 0 ≤ d) :
    c.PolynomialBounds (fun _ => p) d :=
  ⟨c.rate_const _ hd, c.expRate_const p hd⟩

lemma polynomialBounds_zero (c : GrowthScale I) (d : ℝ) :
    c.PolynomialBounds (fun _ => (0 : MvPolynomial σ A)) d where
  degree := by simp [rate_zero]
  size := c.expRate_zero d

lemma ExpRate.polynomialBounds_C {x : I → A} (h : c.ExpRate x d) :
    c.PolynomialBounds (fun i => (C (x i) : MvPolynomial σ A)) d where
  degree := by simp [rate_zero]
  size := h.of_norm_le (.of_forall fun _ => (norm_C _).le)

lemma PolynomialBounds.add (h : c.PolynomialBounds P d) (k : c.PolynomialBounds Q d) :
    c.PolynomialBounds (fun i => P i + Q i) d where
  degree :=
    (h.degree.max k.degree).of_le (.of_forall fun i => ⟨Nat.cast_nonneg _, by
      rw [← Nat.cast_max, Nat.cast_le]
      exact totalDegree_add ..⟩)
  size := h.size.add k.size

lemma PolynomialBounds.neg (h : c.PolynomialBounds P d) : c.PolynomialBounds (fun i => - P i) d where
  degree := by simpa only [totalDegree_neg] using h.degree
  size := h.size.neg

lemma PolynomialBounds.sub (h : c.PolynomialBounds P d) (k : c.PolynomialBounds Q d) :
    c.PolynomialBounds (fun i => P i - Q i) d := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma PolynomialBounds.mul (h : c.PolynomialBounds P d) (k : c.PolynomialBounds Q d) :
    c.PolynomialBounds (fun i => P i * Q i) d where
  degree :=
    (h.degree.add k.degree).of_le (.of_forall fun i => ⟨Nat.cast_nonneg _, by
      rw [← Nat.cast_add, Nat.cast_le]
      exact totalDegree_mul ..⟩)
  size := h.size.mul k.size

lemma PolynomialBounds.pow (h : c.PolynomialBounds P d) (hd : 0 ≤ d) (n : ℕ) :
    c.PolynomialBounds (fun i => P i ^ n) d := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact c.polynomialBounds_const _ hd
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

lemma PolynomialBounds.pow_rate [NormOneClass A] (h : c.PolynomialBounds P d) {n : I → ℕ}
    (hn : c.Rate (fun i => (n i : ℝ)) e) (hde : 0 ≤ d + e) :
    c.PolynomialBounds (fun i => P i ^ n i) (d + e) where
  degree :=
    (h.degree.mul hn).of_le (.of_forall fun i => ⟨Nat.cast_nonneg _, by
      rw [← Nat.cast_mul, Nat.cast_le, Nat.mul_comm]
      exact totalDegree_pow ..⟩)
  size := h.size.pow_rate hn hde

lemma PolynomialBounds.rename {τ : Type*} (h : c.PolynomialBounds P d) (u : σ → τ) :
    c.PolynomialBounds (fun i => rename u (P i)) d where
  degree := h.degree.of_le (.of_forall fun _ =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (totalDegree_rename_le ..)⟩)
  size := h.size.of_norm_le (.of_forall fun _ => norm_rename_le ..)

lemma PolynomialBounds.map (h : c.PolynomialBounds P d) (φ : A →+* B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    c.PolynomialBounds (fun i => MvPolynomial.map φ (P i)) d where
  degree := h.degree.of_le (.of_forall fun _ =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.sup_mono (support_map_subset ..))⟩)
  size := h.size.of_norm_le (.of_forall fun _ => norm_map_le hφ _)

lemma PolynomialBounds.coeff (h : c.PolynomialBounds P d) (β : I → σ →₀ ℕ) :
    c.ExpRate (fun i => (P i).coeff (β i)) d :=
  h.size.of_norm_le (.of_forall fun _ => norm_coeff_le ..)

/-- Evaluation into another normed ring, e.g., a space of truncated jets. -/
lemma PolynomialBounds.eval₂ [Finite σ] (h : c.PolynomialBounds P d)
    (φ : A →+* B) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) {x : I → σ → B}
    (hx : ∀ j, c.ExpRate (fun i => x i j) e) (he : 0 ≤ e) (hde : 0 ≤ d + e) :
    c.ExpRate (fun i => eval₂Hom φ (x i) (P i)) (d + e) := by
  let _ := Fintype.ofFinite σ
  have hv : c.ExpRate (fun i => 1 + ‖x i‖) e := (c.expRate_const _ he).add (expRate_pi hx).norm
  have hw : c.ExpRate (fun i => (1 + ‖x i‖) ^ (P i).totalDegree) (d + e) := by
    rw [add_comm] at hde ⊢
    exact hv.pow_rate h.degree hde
  refine ((h.size.mono (le_add_of_nonneg_right he)).norm.mul hw).of_bound
    (.of_forall fun i => norm_eval₂Hom_le_pow hφ ?_ ?_ _)
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact fun j => (norm_le_pi_norm (x i) j).trans (le_add_of_nonneg_left zero_le_one)

lemma PolynomialBounds.aeval [Finite σ] (h : c.PolynomialBounds P d) [Algebra A B]
    (hφ : ∀ a, ‖algebraMap A B a‖ ≤ ‖a‖) {x : I → σ → B}
    (hx : ∀ j, c.ExpRate (fun i => x i j) e) (he : 0 ≤ e) (hde : 0 ≤ d + e) :
    c.ExpRate (fun i => aeval (x i) (P i)) (d + e) :=
  h.eval₂ _ hφ hx he hde

lemma polynomialBounds_prod {J : Type*} {s : Finset J} {P : I → J → MvPolynomial σ A}
    (hd : 0 ≤ d) (h : ∀ j ∈ s, c.PolynomialBounds (fun i => P i j) d) :
    c.PolynomialBounds (fun i => ∏ j ∈ s, P i j) d := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact c.polynomialBounds_const _ hd
  | cons j s hj ih =>
    simp only [Finset.prod_cons]
    exact (h j (by simp)).mul (ih fun k hk => h k (by simp [hk]))

lemma polynomialBounds_sum {J : Type*} {s : Finset J} {P : I → J → MvPolynomial σ A}
    (h : ∀ j ∈ s, c.PolynomialBounds (fun i => P i j) d) :
    c.PolynomialBounds (fun i => ∑ j ∈ s, P i j) d := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact c.polynomialBounds_zero _
  | cons j s hj ih =>
    simp only [Finset.sum_cons]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
