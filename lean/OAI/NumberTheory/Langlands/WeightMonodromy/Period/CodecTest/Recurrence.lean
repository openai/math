module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest.Recover

/-!
# Sharp recovery along a recurrence

Paper 7. First, all coefficients are algebraic via the fixed-exponent
argument (`Recover`). Then they have at worst exponential denominator and house, by
recurrence. Thus the recovered value along a linearly growing exponent must be exact.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest

open ArithmeticGeometry.Langlands

open NumberField Module Filter

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {c : Codec E K}

local notation "δ" => (finrank ℚ E)
local notation "p" => (resChar K : ℕ)
local notation "k" => (absDegree K)

private def Short (x : E) (T : ℝ) : Prop :=
  ∃ u v : 𝓞 E, (v : E) ≠ 0 ∧ (u : E) = x * v ∧ house (u : E) ≤ T ∧ house (v : E) ≤ T

private lemma clear {α : Type} [Finite α] (f : α → E) :
    ∃ a : 𝓞 E, (a : E) ≠ 0 ∧ ∀ i, IsIntegral ℤ ((a : E) * f i) := by
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 E)) f
  refine ⟨a, fun h => nonZeroDivisors.ne_zero a.2 (Subtype.ext h), fun i => ?_⟩
  obtain ⟨b, hb⟩ := ha i
  change (b : E) = ((a.1 : 𝓞 E) : E) * f i at hb
  exact hb ▸ b.2

variable {ι : Type} [Fintype ι]

private lemma coarse (x : ℕ → ι → E) (m : ι → ι → E)
    (h : ∀ j i, x (j+1) i = ∑ t, x j t * m t i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j i, Short (x j i) (D ^ (j+1)) := by
  obtain ⟨a, ha, hint⟩ := clear (Sum.elim (x 0) (Function.uncurry m))
  let q : E := a
  let y j i := q ^ (j+1) * x j i
  let M t i := q * m t i
  have eq (j i) : y (j+1) i = ∑ t, y j t * M t i := by
    unfold y M
    rw [h, Finset.mul_sum, pow_succ]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have hy (j i) : IsIntegral ℤ (y j i) := by
    induction j generalizing i with
    | zero => simp only [y, Nat.zero_add, pow_one]; exact hint (.inl i)
    | succ j ih =>
      rw [eq]
      exact IsIntegral.sum _ fun t _ => (ih t).mul (hint (.inr (t, i)))
  let f := Sum.elim (fun i => house (y 0 i)) (fun i => ∑ t, house (M t i))
  obtain ⟨D, hD⟩ := ((Set.finite_range f).insert (house q)).bddAbove
  have hq : house q ≤ D := hD (Set.mem_insert ..)
  have hf (u) : f u ≤ D := hD (Or.inr ⟨u, rfl⟩)
  have hd := (house_nonneg _).trans hq
  refine ⟨D, hd, fun j i =>
    ⟨⟨_, hy j i⟩, a ^ (j+1), pow_ne_zero _ ha, mul_comm _ _, ?_, ?_⟩⟩
  · change house (y j i) ≤ _
    induction j generalizing i with
    | zero => rw [zero_add, pow_one]; exact hf (.inl i)
    | succ j ih =>
      rw [eq, pow_succ]
      apply (house_sum_le_sum_house ..).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (show (∑ t, house (M t i)) ≤ D from hf (.inr i)) (by positivity))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => (house_mul_le ..).trans
        (mul_le_mul_of_nonneg_right (ih t) (house_nonneg _))
  · exact (house_pow (a : E) _).le.trans (pow_le_pow_left₀ (house_nonneg _) hq _)

/-- Asymmetric height bound. -/
def Controlled (x : E) (H R : ℝ) : Prop :=
  ∃ u v : 𝓞 E, (v : E) ≠ 0 ∧ x = (u : E) / v ∧
    house (u : E) ≤ H * R ∧ house (v : E) ≤ H

private lemma exact_recovery {b B n : ℕ} {T : ℝ} {x : E} {z : integers K}
    (h : Collision c b B n z) (hb : b ≤ B) (hn : B ≤ n)
    (hz : c.emb x = z) (hs : Short x T)
    (hp : (4 * c.C * T) * c.base ^ B < c.base ^ n)
    {R : ℝ} (hR : c.base ^ B = c.base ^ b * R) :
    Controlled x (2 * c.C * c.base ^ b) R := by
  obtain ⟨w⟩ := h.approximant hn
  obtain ⟨u, v, hv, hu, h₁, h₂⟩ := hs
  refine ⟨w.u, w.v, w.v_ne', ?_, by rw [mul_assoc, ← hR]; exact w.u_le, w.v_le⟩
  change x = w.frac
  have he : c.int u = z * c.int v := by
    apply Subtype.ext
    change c.emb u = (z : K) * c.emb v
    rw [hu, map_mul, hz]
  have he' : c.red n u = Word.mk n z * c.red n v := by
    change Word.mk n (c.int u) = _ * Word.mk n (c.int v)
    rw [he, map_mul]
  rw [w.frac_eq_of_bound _ _ hv he' h₁ h₂ hb hp, hu, mul_div_cancel_right₀ _ hv]

variable {r : ℕ}

def Sharp (c : Codec E K) (r : ℕ) (x : ℕ → E) : Prop :=
  ∀ M : ℕ, ∀ᶠ t : ℕ in atTop,
    Controlled (x (k * M * t^100)) (2 * c.C * c.base ^ (t^100))
      (((p : ℝ) ^ r) ^ (k * M * t^100))

private lemma sharpen {z : ℕ → integers K} {x : ℕ → E}
    (h : Profile c r z) (hz : ∀ j, c.emb (x j) = z j)
    (D : ℝ) (hD : 0 ≤ D) (hs : ∀ j, Short (x j) (D ^ (j+1))) :
    Sharp c r x := by
  intro M
  let B := 1 + δ * r * M
  let J := k * M
  obtain ⟨N, hN, hc, hp⟩ := ((eventually_ge_atTop B).and ((h M 0).and
    (eventually_precision c B D (D ^ J) hD (by positivity)))).exists
  filter_upwards [hc, eventually_gt_atTop 0] with t ht ht₀
  let b := t ^ 100
  rw [zero_add] at ht
  apply exact_recovery ht (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.mul_le_mul_right _ hN) (hz _) (hs _)
  · rw [pow_succ', pow_mul]
    exact hp b (by unfold b; positivity)
  · rw [add_mul, one_mul, pow_add, mul_assoc, mul_assoc, pow_mul c.base,
      c.base_pow_degree, ← pow_mul, ← pow_mul]
    ring_nf

/-- Recovery of coefficients including sharp height bounds at large indices. -/
lemma sharp_of_step (z : ℕ → ι → integers K) (e : ι → ℕ)
    (step : ∀ j i, z (j+1) i = ∑ t, z j t * z (e t + 1) i)
    (test : ∀ i, Profile c r (z · i)) :
    ∃ x : ℕ → ι → E, (∀ j i, c.emb (x j i) = z j i) ∧
      ∀ i, Sharp c r (x · i) := by
  choose x he using show ∀ j i, ∃ a, c.emb a = z j i from
    fun j i => (test i).recover j
  let m t i := x (e t + 1) i
  have step' (j i) : x (j+1) i = ∑ t, x j t * m t i := by
    apply c.emb.injective
    simp only [he, m, map_sum, map_mul]
    rw [step j]
    simp
  obtain ⟨D, hD, hs⟩ := coarse x m step'
  exact ⟨x, he, fun i => sharpen (test i) (fun _ => he _ _) D hD (fun _ => hs _ _)⟩

/-- Estimate in a normed field, from estimates on fractions with controlled
numerator and denominator. -/
lemma eigenvalue_bound {L : Type} [NormedField L] (σ : E →+* L) {R : ℝ} (hR : 0 < R)
    {x : ℕ → ι → E} (h : ∀ i, Sharp c r (x · i)) (β : L) (e : ι → ℕ)
    (power : ∀ j, β ^ j = ∑ i, σ (x j i) * β ^ e i)
    (bound : ∀ a j H, Controlled a H (((p : ℝ) ^ r) ^ j) →
      ‖σ a‖ ≤ H ^ (δ+1) * R ^ j) : ‖β‖ ≤ R := by
  have hc := c.C_pos
  have hb := c.base_pos
  let A := (2 * c.C) ^ (δ+1) * ∑ i, ‖β ^ e i‖
  have ha : 0 ≤ A := by unfold A; positivity
  have hm (M : ℕ) : (‖β‖ / R) ^ (k * M) ≤ (1 + A) * c.base ^ (δ+1) := by
    obtain ⟨t, ht, hx⟩ := ((eventually_gt_atTop 0).and
      (eventually_all.mpr (fun i => h i M))).exists
    let b := t ^ 100
    have hb' : b ≠ 0 := by unfold b; positivity
    let j := k * M * b
    let H := 2 * c.C * c.base ^ b
    apply le_of_pow_le_pow_left₀ hb' (by positivity)
    rw [← pow_mul, div_pow, div_le_iff₀ (by positivity)]
    calc
      ‖β‖ ^ j ≤ (H ^ (δ+1) * R ^ j) * ∑ i, ‖β ^ e i‖ := by
        rw [← norm_pow, power j, Finset.mul_sum]
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (bound _ j H (hx i)) (norm_nonneg _)
      _ = A * (c.base ^ (δ+1)) ^ b * R ^ j := by unfold H A; ring
      _ ≤ _ := by
        rw [mul_pow (1 + A)]
        gcongr
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_self_pow₀ (le_add_of_nonneg_right ha) hb')
  by_contra! hlt
  have hg : 1 < (‖β‖ / R) ^ k :=
    one_lt_pow₀ ((one_lt_div hR).mpr hlt) (absDegree_pos K).ne'
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((1 + A) * c.base ^ (δ+1)) hg
  rw [← pow_mul] at hM
  exact (hm M).not_gt hM

variable {H R : ℝ} {a : E}

lemma Controlled.arch (σ : E →+* ℂ) (h : Controlled a H R) :
    ‖σ a‖ ≤ H ^ (δ+1) * R := by
  obtain ⟨u, v, hv, rfl, hu, hv'⟩ := h
  have h₁ := one_le_house_of_isIntegral v.2 hv
  have hi : ‖σ v‖⁻¹ ≤ H ^ δ := by
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hv))]
    have hn : 1 ≤ ‖Algebra.norm ℚ (v : E)‖ := by
      rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr (show v ≠ 0 from
        fun he => hv (by simp [he])))
    refine (hn.trans (norm_norm_le_norm_mul_house_pow _ σ)).trans ?_
    rw [mul_comm (H ^ δ)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h₁ (Nat.sub_le ..)).trans
      (pow_le_pow_left₀ (house_nonneg _) hv' _)) (norm_nonneg _)
  rw [map_div₀, norm_div, div_eq_mul_inv]
  refine (mul_le_mul ((norm_embedding_le_house _ σ).trans hu) hi
    (by positivity) ((house_nonneg _).trans hu)).trans ?_
  rw [mul_comm _ (H ^ δ), ← mul_assoc, pow_succ]

lemma Controlled.finite {L : Type} [NormedField L] (σ : E →+* L) (h : Controlled a H R)
    (hint : ∀ x : 𝓞 E, ‖σ x‖ ≤ 1)
    (hn : ∀ n : ℕ, n ≠ 0 → 1 ≤ ‖(n : L)‖ * (n : ℝ)) :
    ‖σ a‖ ≤ H ^ (δ+1) := by
  obtain ⟨u, v, hv, rfl, _, hv'⟩ := h
  have h₁ := (one_le_house_of_isIntegral v.2 hv).trans hv'
  let n := (Algebra.norm ℤ v).natAbs
  have he : (n : ℝ) = |(Algebra.norm ℚ (v : E) : ℝ)| := by
    simp [n, ← Algebra.coe_norm_int]
  have hn₀ : n ≠ 0 := by
    have hm : |(Algebra.norm ℚ (v : E) : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hv)
    exact_mod_cast he.symm ▸ hm
  have hle : (n : ℝ) ≤ H ^ (δ+1) :=
    he.le.trans <| (House.abs_norm_le_house _).trans <|
      (pow_le_pow_left₀ (house_nonneg _) hv' δ).trans (pow_le_pow_right₀ h₁ (Nat.le_succ _))
  have hd : v ∣ (n : 𝓞 E) := Ideal.mem_span_singleton.mp
    (by rw [show n = Ideal.absNorm (Ideal.span {v}) from
        (Ideal.absNorm_span_singleton v).symm]; exact Ideal.absNorm_mem _)
  obtain ⟨w, hw⟩ := hd
  rw [map_div₀, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr ((map_ne_zero σ).mpr hv)), mul_comm]
  refine (hint u).trans ((hn n hn₀).trans (mul_le_mul ?_ hle (by positivity) (norm_nonneg _)))
  have he' : (n : L) = σ v * σ w := by
    simpa using congrArg (fun x : 𝓞 E => σ x) hw
  rw [he', norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hint w)

section

open Polynomial

variable {L : Type} [Field L] [CharZero L]

def Powers (σ : E →+* L) (x : ℕ → ι → E) (β : L) (e : ι → ℕ) : Prop :=
  ∀ j, β ^ j = ∑ i, σ (x j i) * β ^ e i

variable {σ : E →+* L} {x : ℕ → ι → E} {β : L} {e : ι → ℕ}

lemma Powers.algebraic (h : Powers σ x β e) : IsAlgebraic ℚ β := by
  obtain ⟨j, hj⟩ := (Set.finite_range e).exists_notMem
  let P := X ^ j - ∑ i, C (x j i) * X ^ e i
  have hp : P ≠ 0 := by
    have hne (i) : j ≠ e i := fun he => hj ⟨i, he.symm⟩
    have hcoeff : P.coeff j = 1 := by simp [P, hne]
    exact fun he => by simp [he] at hcoeff
  let := σ.toAlgebra
  have ha : IsAlgebraic E β := by
    refine ⟨P, hp, ?_⟩
    simp only [P, map_sub, map_pow, map_sum, map_mul, aeval_X, aeval_C]
    exact sub_eq_zero.mpr (h j)
  exact ha.restrictScalars ℚ

omit [CharZero L] [NumberField E] in
lemma Powers.map {L' : Type} [Field L'] (h : Powers σ x β e) (f : L →+* L') :
    Powers (f.comp σ) x (f β) e := by
  intro j
  rw [← map_pow, h j, map_sum]
  simp

lemma Powers.restrict (h : Powers σ x β e) :
    ∃ β' : algebraicClosure ℚ L, (β' : L) = β ∧
      ∃ σ' : E →+* algebraicClosure ℚ L, Powers σ' x β' e := by
  let β' : algebraicClosure ℚ L := ⟨β, mem_algebraicClosure_iff.mpr h.algebraic⟩
  have hm (a : E) : σ a ∈ algebraicClosure ℚ L :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)
  refine ⟨β', rfl, σ.codRestrict _ hm, fun j => ?_⟩
  apply (algebraicClosure ℚ L).val.injective
  simp only [map_pow, map_sum, map_mul]
  exact h j

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.CodecTest
