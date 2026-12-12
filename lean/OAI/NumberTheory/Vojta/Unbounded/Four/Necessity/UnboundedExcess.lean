module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.LowGenusPoints
public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
import OAI.NumberTheory.Vojta.Unbounded.Four.ReducedDivisor

/-!
# Excess is unbounded

Height estimate from the common setup. Key ingredients:

* Error cancellation for opposite pairs: as in Main's opposite-heights
  formula, but without needing canonical heights. We choose the better sign.
* Precise radical bookkeeping. We charge to 1/(t−1) or to a Weierstrass
  x-coordinate the saving from truncation (contact with `O` above 2).
  So even when the degrees balance we get an unbounded excess.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Necessity

open Filter

variable {F : Type} [Field F] [Algebra K F] {f : Fin 4 → F} {c : ℝ}

-- Radical of the auxiliary tuple

private lemma radical_pow {E : Type} [Field E] [NumberField E] {ι : Type}
    (x : ι → E) {n : ℕ} (hn : n ≠ 0) :
    radical (fun i => x i ^ n) = radical x := by
  classical
  apply finsum_congr
  intro v
  refine if_congr ?_ rfl rfl
  refine forall₂_congr fun i j => ?_
  rw [map_pow, map_pow]
  exact pow_left_inj₀ zero_le zero_le hn

private lemma rad_coe {E : Num} [NumberField E] {ι : Type} {x : ι → K} (y : ι → E)
    (h : ∀ i, x i = y i) : rad E x = radical y := by
  rw [funext h]
  exact rad_eq fun i => (y i).property

private lemma rad_aux (E : Num) [NumberField E] (P : Place F) {t : F} {a n : ℕ}
    (h : P.res t = (a : K) ^ (2 ^ n)) :
    rad E (fun i => P.res (![1, t] i)) = radical ![1, (a : E)] := by
  rw [← radical_pow _ (show (2 : ℕ) ^ n ≠ 0 by positivity)]
  exact rad_coe _ (fun i => by fin_cases i <;> simp [h])

-- Opposition and degree

namespace Setup

variable (w : Setup f c)
open Finsupp (single)

private lemma abs_bound_add {a b c d e : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) (he : e = a + b) :
    |e| ≤ c + d := by
  rw [he]
  exact (abs_add_le ..).trans (add_le_add h k)

variable [IsCurve F] [HeightMachine]

private lemma pair_single (Q : Place F) :
    ∃ C, ∀ P, |divHt P (single Q 1) + divHt (w.j P) (single Q 1) -
      divHt P (single w.O 2)| ≤ C := by
  classical
  obtain ⟨Q, rfl⟩ := w.j.surjective Q
  obtain ⟨z, hz⟩ := w.pair Q
  obtain ⟨A, hA⟩ := divHt_divs z
  rw [hz] at hA
  obtain ⟨B, hB⟩ := divHt_equiv w.σ w.j w.ord_j w.res_j
    (single (w.j Q) 1) (single Q 1) (by simp [Finsupp.single_apply])
  refine ⟨A + B, fun P => ?_⟩
  specialize hA P
  rw [map_sub, map_add] at hA
  exact abs_bound_add hA (hB P) (by abel)

/-- Error cancellation in opposite pairs for any divisor. -/
private lemma pair_sum (D : Divisor F) :
    ∃ C, ∀ P, |divHt P D + divHt (w.j P) D -
      deg D * divHt P (single w.O 2)| ≤ C := by
  induction D using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add Q k D _ _ ih =>
    obtain ⟨A, hA⟩ := w.pair_single Q
    obtain ⟨B, hB⟩ := ih
    refine ⟨|(k : ℝ)| * A + B, fun P => ?_⟩
    have hk := mul_le_mul_of_nonneg_left (hA P) (abs_nonneg (k : ℝ))
    rw [← abs_mul] at hk
    refine abs_bound_add hk (hB P) ?_
    simp only [map_add, deg_single, Int.cast_add]
    rw [show single Q k = k • single Q 1 by simp [Finsupp.smul_single]]
    simp only [map_zsmul, zsmul_eq_mul]
    ring

/-- If L − dR has nonnegative degree, at least one of the pair works. -/
private lemma better (L R : Divisor F) {d : ℝ} (hd : 0 ≤ d) (hle : d * deg R ≤ deg L) :
    ∃ C, ∀ P, ∃ Q, (Q = P ∨ Q = w.j P) ∧ d * divHt Q R ≤ divHt Q L + C := by
  obtain ⟨A, hA⟩ := w.pair_sum L
  obtain ⟨B, hB⟩ := w.pair_sum R
  refine ⟨(A + d * B) / 2, fun P => ?_⟩
  by_cases h : d * divHt P R ≤ divHt P L + (A + d * B) / 2
  · exact ⟨_, .inl rfl, h⟩
  refine ⟨_, .inr rfl, ?_⟩
  have hdeg := mul_le_mul_of_nonneg_right hle
    (divHt_nonneg P (show (0 : Divisor F) ≤ single w.O 2 by simp))
  linear_combination (abs_le.mp (hA P)).1 + d * (abs_le.mp (hB P)).2 + hdeg + (not_le.mp h)

/-- Pick the better sign at each n. Fast growth also ensures genericity. -/
private lemma signed (L R : Divisor F) {d : ℝ} (hd : 0 ≤ d)
    (hle : d * deg R ≤ deg L) (s : Finset F) :
    ∃ (Q : ℕ → Place F) (C : ℝ) (E : Num) (_ : NumberField E),
      Tendsto Q atTop cofinite ∧
      (∀ n, d * divHt (Q n) R ≤ divHt (Q n) L + C) ∧
      Fast (fun n => (Q n).res w.x) ∧
      (∀ n, (Q n).res w.t = (w.a : K) ^ (2 ^ n)) ∧
      ∀ᶠ n in atTop, ∀ z ∈ s, (Q n).res z ∈ E := by
  obtain ⟨C, hC⟩ := w.better L R hd hle
  choose Q hsign hbound using fun n => hC (w.P n)
  have hres (z : F) (hz : w.σ z = z) (n) : (Q n).res z = (w.P n).res z := by
    rcases hsign n with h | h
    · rw [h]
    · rw [h, w.res_j, hz]
  have hx : Fast (fun n => (Q n).res w.x) := (funext (hres _ w.σx)).symm ▸ w.fast
  have ht : Tendsto Q atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite fun m n h => hx.injective (by rw [h])
  obtain ⟨E, _, T, hT, hfixed⟩ := w.fixed
  obtain ⟨E₀, _, hmem⟩ := HeightMachine.res_mem T hT s
  refine ⟨Q, C, E ⊔ E₀, NumberField.mk, ht, hbound, hx,
    fun n => (hres _ w.σt n).trans (w.power n), ?_⟩
  filter_upwards [ht.eventually hmem] with n hn
  refine hn _ le_sup_right fun z hz => (show E ≤ E ⊔ E₀ from le_sup_left) ?_
  rcases hsign n with h | h
  · rw [h]; exact (hfixed n z hz).1
  · rw [h]; exact (hfixed n z hz).2

-- Excess estimate

omit [IsCurve F] [HeightMachine] in
open Classical in
/-- Degree budget. Split the radical coefficient as c−1 + 1.
For the c−1 part we use S; for the 1 part we add O (if not already present),
so we can always use the saving there. -/
private lemma budget (hm : 0 < deg (lineDiv f)) :
    (c - 1) * deg (reduced w.S) ≤ deg (lineDiv f - reduced (insert w.O w.S)) := by
  rw [map_sub, deg_reduced, deg_reduced, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rcases w.S.eq_empty_or_nonempty with h | h
  · have h' : (1 : ℝ) ≤ deg (lineDiv f) := by exact_mod_cast hm
    simpa [h] using sub_nonneg.mpr h'
  · rw [Finset.insert_eq_of_mem (w.origin h)]
    linear_combination w.cost

omit [HeightMachine] in
private lemma combine {r y h a b m z A B C D U : ℝ} (hc : 1 < c)
    (ordinary : r ≤ y + a + A) (saving : r ≤ y + b - z + B)
    (better : (c - 1) * a ≤ m - b + C)
    (line : |m - h| ≤ D)
    (large : c * y + (c - 1) * A + B + C + D + U < z) : c * r + U < h := by
  have : 0 < c - 1 := sub_pos.mpr hc
  linear_combination (c - 1) * ordinary + saving + better + (abs_le.mp line).2 + large

include w in
public theorem excess (hc : 1 < c) (hf : ∀ i, f i ≠ 0) (hm : 0 < deg (lineDiv f)) :
    ∃ (E : Num) (_ : NumberField E), ∀ U : ℝ,
      ∃ᶠ P : Place F in cofinite, (∀ i, P.res (f i) ∈ E) ∧
        c * rad E (P.res ∘ f) + U < hgt (P.res ∘ f) := by
  classical
  -- Ordinary and enhanced radical estimates
  have hy (i) : ![1, w.t] i ≠ 0 := by fin_cases i <;> simp [w.t_ne]
  obtain ⟨s₀, A, ordinary⟩ := rad_compare f _ hf hy _ (reduced_nonneg w.S) w.cover
  let S₁ := insert w.O w.S
  have hp : poles w.x ≤ 2 • reduced S₁ := by
    refine w.poles_x.trans ((single_le_divisor (nsmul_nonneg (reduced_nonneg _) _)).mpr ?_)
    simp [reduced_apply, S₁]
  have cover₁ : marks f ⊆ marks ![1, w.t] ∪ S₁ :=
    w.cover.trans (Set.union_subset_union_right _ (Finset.subset_insert w.O w.S))
  obtain ⟨s₁, B, saving⟩ :=
    rad_compare_save f _ hf hy _ (reduced_nonneg S₁) cover₁ p2 w.x 2 (by decide) hp

  -- Select sequence, field, constants
  obtain ⟨Q, C, E, _, hQ, better, fast, power, fixed⟩ :=
    w.signed _ _ (sub_nonneg.mpr hc.le) (w.budget hm)
      (Finset.univ.image f ∪ (s₀ ∪ s₁))
  obtain ⟨D, line⟩ := divHt_lineDiv f hf

  -- Combine for n sufficiently large
  refine ⟨E, inferInstance, fun U => hQ.frequently (Eventually.frequently ?_)⟩
  have t : Tendsto (fun n : ℕ => n * Real.log 2 / ((2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))).atTop_div_const
      (by norm_num)
  have large := t.eventually (eventually_gt_atTop
    (c * radical ![1, (w.a : E)] + (c - 1) * A + B + C + D + U))
  filter_upwards [fixed, hQ.eventually ordinary, hQ.eventually saving, large]
    with n hn ord save big
  refine ⟨fun i => hn _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem f (Finset.mem_univ i))), ?_⟩
  specialize better n
  rw [map_sub] at better
  apply combine hc
    (ord E (fun z hz => hn z (Finset.mem_union_right _ (Finset.mem_union_left _ hz))))
    (save E (fun z hz => hn z (Finset.mem_union_right _ (Finset.mem_union_right _ hz)))
      _ (fun _ hv => fast.proximity hv n))
    better (line _)
  rw [rad_aux E _ (power n)]
  exact big

end Setup

end OAI.NumberTheory.Vojta.Unbounded.Four.Necessity
