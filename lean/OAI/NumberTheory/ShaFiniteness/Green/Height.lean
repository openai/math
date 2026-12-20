module
public import OAI.NumberTheory.ShaFiniteness.Green.Local
public import OAI.NumberTheory.ShaFiniteness.Green.Asum

/-!
# Canonical height and its properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

open Real

lemma cofinite_good (E : Geo) : ∀ᶠ p in cofinite, E.Good p := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    ((Set.finite_Iic (5+(4*E.a^3+27*E.b^2).natAbs)).eventually_cofinite_notMem)] with p hp
  change ¬ p.val ≤ _ at hp
  exact ⟨by omega,fun h => by have := Int.natAbs_le_of_dvd_ne_zero h E.disc; omega⟩

lemma slack_wact (E : Geo) (w g) : E.slack (wact w g) = E.slack w := by
  cases w <;> rfl

lemma WFinite.log_slack (E : Geo) : WFinite (fun w => log (E.slack w)) := by
  refine ⟨⟨⊥, inferInstance, over_iff.mpr fun w g _ => congrArg log (slack_wact ..)⟩, ?_⟩
  filter_upwards [cofinite_good E] with p hp e
  rw [E.slack_good e hp,log_one]

variable {E : Geo} {P Q : Pt}

lemma cofinite_green (h : P ∈ Algebraic E) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, green E (.fin e) P = 1 := by
  filter_upwards [cofinite_good E, cofinite_v_le_one (mem_defined.mp h).1] with p hp h' e
  mist only [green_xy E (.fin e) P, E.slack_good e hp, h' e]

lemma WFinite.log_green (h : P ∈ Algebraic E) :
    WFinite (fun w => log (green E w P)) := by
  obtain ⟨K,_,hK⟩ := exists_defined h
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg log (over_green hK h)⟩, ?_⟩
  filter_upwards [cofinite_green h] with p hp e
  rw [hp e, log_one]

lemma height_parallelogram (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P+Q) + height E (P-Q) = 2 * (height E P + height E Q) := by
  unfold height
  have h := asum_congr (fun w => log_green_chord E w P Q)
  rw [asum_add,asum_add,asum_const_mul,asum_add,asum_log_v (chord_mem E hp hq)] at h
  linarith

lemma quadratic_height (E : Geo) : Quadratic (fun P : Algebraic E => height E P) :=
  fun x y => height_parallelogram x.property y.property

lemma height_nonneg (hp : P ∈ Algebraic E) : 0 ≤ height E P := by
  have hq : Quadratic (fun P : Algebraic E => -height E P) :=
    fun x y => by linarith [quadratic_height E x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x => by
    rw [height, neg_neg]
    exact asum_mono (.log_green x.property) (.log_slack E) fun _ =>
      log_le_log (green_pos ..) (green_le ..)) ⟨P,hp⟩

@[simp] lemma height_zero (E : Geo) : height E 0 = 0 := (quadratic_height E).zero

@[simp] lemma height_neg (E : Geo) (P) : height E (-P) = height E P := by
  simp [height]

lemma height_nsmul (n : ℕ) (hp : P ∈ Algebraic E) :
    height E (n • P) = n ^ 2 * height E P :=
  (quadratic_height E).nsmul n ⟨P,hp⟩

lemma height_zsmul (n : ℤ) (hp : P ∈ Algebraic E) :
    height E (n • P) = n ^ 2 * height E P :=
  (quadratic_height E).zsmul n ⟨P,hp⟩

lemma height_auto (g : AutC) (hp : P ∈ Algebraic E) :
    height E (E.auto g P) = height E P := by
  unfold height
  simp_rw [← green_wact]
  rw [asum_wact (.log_green hp) g]

lemma algebraic_of_tors (E : Geo) (hp : IsOfFinAddOrder P) : P ∈ Algebraic E := by
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hp
  have : NeZero n := ⟨hn.ne'⟩
  exact grid_algebraic E n h

lemma height_add_grid {n} [NeZero n] (hp : P ∈ Algebraic E) (hq : Q ∈ grid n) :
    height E (P+Q) = height E P := by
  have := Nat.pos_of_neZero n
  apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
  rw [← height_nsmul n ((Algebraic E).add_mem hp (grid_algebraic E n hq)),
    ← height_nsmul n hp, smul_add, mem_grid.mp hq, add_zero]

lemma height_add_tors (hp : P ∈ Algebraic E) (hq : IsOfFinAddOrder Q) :
    height E (P+Q) = height E P := by
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hq
  have : NeZero n := ⟨hn.ne'⟩
  exact height_add_grid hp (mem_grid.mpr h)

lemma height_grid (E : Geo) {n} [NeZero n] (hp : P ∈ grid n) :
    height E P = 0 := by simpa using height_add_grid (Algebraic E).zero_mem hp

lemma height_tors (E : Geo) (hp : IsOfFinAddOrder P) :
    height E P = 0 := by simpa using height_add_tors (Algebraic E).zero_mem hp

lemma quadratic_cauchy {A : Type*} [AddCommGroup A] {f : A → ℝ}
    (h : Quadratic f) (hn : ∀ x, 0 ≤ f x) (x y) :
    h.diff x y ^ 2 ≤ 4 * f x * f y := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro z
  refine Rat.denseRange_cast.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro q
  have eq := h.diff_apply (q.num • x) (q.den • y)
  rw [map_nsmul,h.symm,map_zsmul,h.symm y x,h.zsmul,h.nsmul,zsmul_eq_mul,nsmul_eq_mul] at eq
  rw [Rat.cast_def]
  have := q.den_pos
  field_simp
  linarith [hn (q.num • x + q.den • y)]

lemma sqrt_height_add (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    √(height E (P+Q)) ≤ √(height E P) + √(height E Q) := by
  have h : height E (P+Q) - height E P - height E Q ≤
      2 * √(height E P) * √(height E Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (height_nonneg hp),sq_sqrt (height_nonneg hq),show (2:ℝ)^2=4 by norm_num]
    exact quadratic_cauchy (quadratic_height E) (fun x => height_nonneg x.property) ⟨P,hp⟩ ⟨Q,hq⟩
  rw [sqrt_le_iff]
  constructor
  · positivity
  · rw [add_sq,sq_sqrt (height_nonneg hp),sq_sqrt (height_nonneg hq)]
    linarith

lemma height_add_le (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P+Q) ≤ 2 * (height E P + height E Q) := by
  linarith [height_parallelogram hp hq,height_nonneg ((Algebraic E).sub_mem hp hq)]

lemma sqrt_height_sub (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    √(height E (P-Q)) ≤ √(height E P) + √(height E Q) := by
  simpa [sub_eq_add_neg] using sqrt_height_add hp ((Algebraic E).neg_mem hq)

lemma height_sub_le (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P-Q) ≤ 2 * (height E P + height E Q) := by
  simpa [sub_eq_add_neg] using height_add_le hp ((Algebraic E).neg_mem hq)

lemma sqrt_height_sum {ι : Type*} {f : ι → Pt} {s : Finset ι}
    (h : ∀ i ∈ s, f i ∈ Algebraic E) :
    √(height E (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, √(height E (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h1,h2⟩ := h
    exact (sqrt_height_add h1 ((Algebraic E).sum_mem h2)).trans (by gcongr; exact ih h2)

lemma height_sum_le {ι : Type*} {f : ι → Pt} {s : Finset ι}
    (h : ∀ i ∈ s, f i ∈ Algebraic E) :
    height E (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, height E (f i) := by
  rw [← sq_sqrt (height_nonneg ((Algebraic E).sum_mem h))]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_height_sum h) 2).trans ?_
  have eq : ∑ i ∈ s, √(height E (f i))^2 = ∑ i ∈ s, height E (f i) :=
    Finset.sum_congr rfl (fun i hi => sq_sqrt (height_nonneg (h i hi)))
  simpa [eq] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun i => √(height E (f i)))

end OAI.NumberTheory.ShaFiniteness
