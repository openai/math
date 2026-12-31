module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Norm.Transitivity
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Six.ExpDet

/-!
# Six exponentials, integral case with prime bases lines 6227–6270; exactly that exponential determinant;
see `Six/ExpDet.lean` for the analytic side (change: simpler zero-count estimate).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Six

open Finset Real Function

variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]

lemma norm_lower {d : K} (hd : IsIntegral ℤ d) (hne : d ≠ 0)
    (σ : K →ₐ[ℚ] ℂ) {M G : ℝ} (h : ∀ τ : K →ₐ[ℚ] ℂ, ‖τ d‖ ≤ exp M)
    (h' : ‖σ d‖ ≤ exp (M - G)) :
    G ≤ Fintype.card (K →ₐ[ℚ] ℂ) * M := by
  classical
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hd)
  have ha0 : a ≠ 0 := fun he => (Algebra.norm_ne_zero_iff.mpr hne) (by rw [← ha, he, map_zero])
  suffices lb : 1 ≤ exp (∑ τ : K →ₐ[ℚ] ℂ, (M - if τ = σ then G else 0)) by
    simpa [one_le_exp_iff, sum_sub_distrib, sub_nonneg] using lb
  rw [exp_sum]
  calc
    1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ d)‖ := by
      rw [← ha, ← IsScalarTower.algebraMap_apply, eq_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs ha0
    _ = ∏ τ : K →ₐ[ℚ] ℂ, ‖τ d‖ := by rw [Algebra.norm_eq_prod_embeddings, norm_prod]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => by
      split
      · subst τ; exact h'
      · rw [sub_zero]; exact h _

/-- Determinant obstruction for one grid. -/
lemma grid (σ : K →ₐ[ℚ] ℂ) {m n : ℕ} (hm : 1 ≤ m) (hn : n = m ^ 6)
    {x y : Fin n → ℝ} (hx : Injective x) (hy : Injective y)
    {R B : ℝ} (hr : 0 < R) (hxb : ∀ i, |x i| * (10 * R) ≤ B * m ^ 5) (hyb : ∀ j, |y j| ≤ R)
    (A : Matrix (Fin n) (Fin n) K) (ha : ∀ i j, IsIntegral ℤ (A i j))
    (he : ∀ i j, σ (A i j) = exp (x i * y j))
    (hb : ∀ (τ : K →ₐ[ℚ] ℂ) i j, ‖τ (A i j)‖ ≤ exp (B * m ^ 5)) :
    m ≤ 2 * Fintype.card (K →ₐ[ℚ] ℂ) * (B + 6) + 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by subst n; positivity
  have hn'' : n ≤ exp (6 * (m : ℝ) ^ 5) := by
    rw [hn, Nat.cast_pow, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, exp_nat_mul]
    gcongr
    linarith [add_one_le_exp ((m : ℝ) ^ 5), le_self_pow₀ hm' (by decide : (5 : ℕ) ≠ 0)]
  have he' : σ A.det =
      (Matrix.of fun i j => Complex.exp (x i * (y j : ℂ))).det := by
    rw [AlgHom.map_det]
    congr 1
    ext
    simp [he]
  have hne : A.det ≠ 0 := fun h => det_ne hx hy (by rw [← he', h, map_zero])
  have bound : (n : ℝ) * (n - 1) / 2 ≤
      Fintype.card (K →ₐ[ℚ] ℂ) * (n * (B * m ^ 5 + 6 * m ^ 5)) := by
    apply norm_lower (.det ha) hne σ
    · intro τ
      rw [AlgHom.map_det]
      exact crude_det hn'' (hb τ)
    · rw [he']
      refine det_bound (x := fun i => x i) (y := fun j => y j) hr hn''
        (by simpa using hxb) (Complex.ofReal_injective.comp hy) (by simpa using hyb)
  have rough : (n : ℝ) - 1 ≤ 2 * Fintype.card (K →ₐ[ℚ] ℂ) * (B + 6) * m ^ 5 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [bound]
  rw [hn, Nat.cast_pow] at rough
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m : ℝ) ^ 5)
  linarith only [rough, one_le_pow₀ (n := 5) hm']

abbrev Rows (m : ℕ) := Fin (m ^ 3) × Fin (m ^ 3)
abbrev Cols (m : ℕ) := Fin 3 → Fin (m ^ 2)

variable {m : ℕ}

def x (β : ℝ) (a : Rows m) : ℝ := a.1 + a.2 * β
def y (p : Fin 3 → ℕ) (c : Cols m) : ℝ := ∑ i, (c i : ℝ) * log (p i)
def entry (p : Fin 3 → ℕ) (q : Fin 3 → K) (a : Rows m) (c : Cols m) : K :=
  ∏ i, (p i : K) ^ ((a.1 : ℕ) * c i) * q i ^ ((a.2 : ℕ) * c i)

lemma x_inj {β : ℝ} (h : ¬∃ q : ℚ, (q : ℝ) = β) : Injective (x (m := m) β) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  change (a : ℝ) + b * β = (c : ℝ) + d * β at e
  have bd : b = d := by
    by_contra ne
    have hbd : (b : ℝ) ≠ d := fun e => ne (Fin.ext (Nat.cast_injective e))
    apply h
    refine ⟨((c : ℚ) - a) / ((b : ℚ) - d), ?_⟩
    push_cast
    rw [div_eq_iff (sub_ne_zero.mpr hbd)]
    linarith
  subst d
  exact Prod.ext (Fin.ext (Nat.cast_injective (add_right_cancel e))) rfl

variable {p : Fin 3 → ℕ}

lemma y_inj (hp : ∀ i, (p i).Prime) (hi : Injective p) : Injective (y (m := m) p) := by
  let v (c : Cols m) := ∏ i, p i ^ (c i : ℕ)
  have hp' (i) : 0 < (p i : ℝ) := by exact_mod_cast (hp i).pos
  have he (c : Cols m) : exp (y p c) = v c := by
    simp [y, exp_sum, exp_nat_mul, exp_log (hp' _), v]
  have hv (c : Cols m) (j) : (v c).factorization (p j) = c j := by
    unfold v
    rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (hp i).ne_zero)]
    simp [(hp _).factorization_pow, Finsupp.single_apply, hi.eq_iff]
  intro c d h
  have : v c = v d := Nat.cast_injective (R := ℝ) (by rw [← he, ← he, h])
  exact funext fun j => Fin.ext (by rw [← hv, ← hv, this])

omit [FiniteDimensional ℚ K] in
lemma entry_eq {β : ℝ} (hp : ∀ i, (p i).Prime)
    {q : Fin 3 → K} (σ : K →ₐ[ℚ] ℂ) (hq : ∀ i, σ (q i) = ((p i : ℝ) ^ β : ℝ))
    (a : Rows m) (c : Cols m) :
    σ (entry p q a c) = exp (x β a * y p c) := by
  rw [entry, map_prod, y, Finset.mul_sum, exp_sum, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have hp' : 0 < (p i : ℝ) := by exact_mod_cast (hp i).pos
  rw [map_mul, map_pow, map_pow, map_natCast, hq]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [rpow_def_of_pos hp', ← exp_nat_mul, ← exp_log hp']
  simp only [log_exp, ← exp_nat_mul, ← exp_add, x, Nat.cast_mul]
  congr 1
  ring

omit [FiniteDimensional ℚ K] in
lemma entry_bound (τ : K →ₐ[ℚ] ℂ) {q : Fin 3 → K} {L : ℝ} (hl : 0 ≤ L)
    (hp : ∀ i, (p i : ℝ) ≤ L) (hq : ∀ i, ‖τ (q i)‖ ≤ L)
    (a : Rows m) (c : Cols m) :
    ‖τ (entry p q a c)‖ ≤ exp (6 * L * m ^ 5) := by
  have pow_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ L) (r : Fin (m ^ 3)) (s : Fin (m ^ 2)) :
      b ^ ((r : ℕ) * s) ≤ exp (L * m ^ 5) := by
    rw [mul_comm L, ← Nat.cast_pow, exp_nat_mul]
    refine (pow_le_pow_left₀ hb (hb'.trans (by linarith [add_one_le_exp L] : L ≤ exp L)) _).trans ?_
    exact pow_le_pow_right₀ (one_le_exp hl) (by
      simpa [← pow_add] using Nat.mul_le_mul r.isLt.le s.isLt.le)
  rw [entry, map_prod, norm_prod]
  refine le_trans (b := ∏ _i : Fin 3, exp (L * m ^ 5) * exp (L * m ^ 5)) ?_ ?_
  · refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast]
    gcongr
    · exact pow_bound (by positivity) (hp _) _ _
    · exact pow_bound (by positivity) (hq _) _ _
  · rw [prod_const, card_univ, Fintype.card_fin, ← exp_add, ← exp_nat_mul]
    exact le_of_eq (by congr 1; push_cast; ring)

lemma x_bound (β : ℝ) (a : Rows m) : |x β a| ≤ (1 + |β|) * m ^ 3 := by
  rw [x, add_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Nat.abs_cast]
    exact_mod_cast a.1.isLt.le
  · rw [abs_mul, Nat.abs_cast, mul_comm]
    gcongr
    exact_mod_cast a.2.isLt.le

lemma y_bound {L : ℝ} (hp : ∀ i, |log (p i)| ≤ L) (c : Cols m) :
    |y p c| ≤ 3 * (m ^ 2 * L) := by
  unfold y
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have this (i) : |(c i : ℝ) * log (p i)| ≤ m ^ 2 * L := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
    · exact_mod_cast (c i).isLt.le
    · exact hp i
  simpa using sum_le_sum (s := univ) fun i _ => this i

lemma six_field {β : ℝ} (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (σ : K →ₐ[ℚ] ℂ) (q : Fin 3 → K) (hq : ∀ i, IsIntegral ℤ (q i))
    (hq' : ∀ i, σ (q i) = ((p i : ℝ) ^ β : ℝ)) :
    ∃ z : ℚ, (z : ℝ) = β := by
  by_contra hirr
  obtain ⟨L, hl, hp', hlog, hq''⟩ : ∃ L : ℝ, 0 < L ∧ (∀ i, (p i : ℝ) ≤ L) ∧
      (∀ i, |log (p i)| ≤ L) ∧ (∀ (τ : K →ₐ[ℚ] ℂ) i, ‖τ (q i)‖ ≤ L) := by
    obtain ⟨b, hb⟩ := (Set.finite_range (fun i => (p i : ℝ))).bddAbove
    obtain ⟨c, hc⟩ := (Set.finite_range (fun i => |log (p i)|)).bddAbove
    obtain ⟨d, hd⟩ := (Set.finite_range
      (fun x : (K →ₐ[ℚ] ℂ) × Fin 3 => ‖x.1 (q x.2)‖)).bddAbove
    exact ⟨max 1 (max b (max c d)), zero_lt_one.trans_le (le_max_left ..),
      fun i => le_max_of_le_right (le_max_of_le_left (hb ⟨i, rfl⟩)),
      fun i => le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hc ⟨i, rfl⟩))),
      fun τ i => le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hd ⟨(τ, i), rfl⟩)))⟩
  let B := 30 * L * (1 + |β|)
  have hb : 6 * L ≤ B := by unfold B; nlinarith [mul_nonneg hl.le (abs_nonneg β)]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * Fintype.card (K →ₐ[ℚ] ℂ) * (B + 6) + 1)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  let r : Fin (m ^ 6) ≃ Rows m := Fintype.equivOfCardEq (by simp [Rows]; ring)
  let s : Fin (m ^ 6) ≃ Cols m := Fintype.equivOfCardEq (by simp [Cols]; ring)
  let R := 3 * (m ^ 2 * L)
  apply hm.not_ge
  refine grid σ hm0 rfl ((x_inj hirr).comp r.injective) ((y_inj hp hi).comp s.injective)
    (by positivity : 0 < R) ?_ (fun j => y_bound hlog (s j))
    (Matrix.of fun i j => entry p q (r i) (s j)) ?_ (fun i j => entry_eq hp σ hq' (r i) (s j)) ?_
  · intro i
    refine (mul_le_mul_of_nonneg_right (x_bound β (r i)) (by positivity : 0 ≤ 10 * R)).trans ?_
    exact le_of_eq (by unfold B R; ring)
  · intro i j
    rw [Matrix.of_apply, entry]
    exact .prod _ fun k _ => ((isIntegral_natCast _).pow _).mul ((hq k).pow _)
  · intro τ i j
    refine (entry_bound τ hl.le hp' (hq'' τ) (r i) (s j)).trans ?_
    gcongr

/-- If the `β`-th powers of three distinct primes are algebraic integers then `β` is rational. -/
public theorem six {β : ℝ} (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hint : ∀ i, IsIntegral ℤ (((p i : ℝ) ^ β : ℝ) : ℂ)) :
    ∃ z : ℚ, (z : ℝ) = β := by
  let f (i) : ℂ := ((p i : ℝ) ^ β : ℝ)
  let E := IntermediateField.adjoin ℚ (Set.range f)
  have : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hint i).tower_top)
  let q (i) : E := ⟨f i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)⟩
  refine six_field hp hi E.val q ?_ (fun _ => rfl)
  intro i
  exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) (E.val.restrictScalars ℤ).injective).mp
    (hint i)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Six
