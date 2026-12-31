module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Test bands

Height approximations on a multiplicative band, at precision
exponential in the stage parameter. Failure of the quantitative
separation conclusion gives such bands often enough, in a hierarchy
of two parameters.

`n` is a Padé order unit (`Stage.IsW`); `m` controls
the logarithmic location of the band. We can round the location
to a geometric grid with no loss here, since failure of separation
provides arbitrarily wide multiplicative-band factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter Real

/-- Outside a negligible finite cost of primes we can apply P on a band. -/
def Trim (Y D δ : ℝ) (P : Nat.Primes → Prop) : Prop :=
  ∃ s : Finset Nat.Primes, s.card * log Y ≤ δ * Y ∧
    ∀ q : Nat.Primes, (q.val : ℝ) ∈ Set.Icc Y (D * Y) → q ∉ s → P q

lemma Trim.mono {Y D δ : ℝ} {P Q : Nat.Primes → Prop}
    (h : Trim Y D δ P)
    (i : ∀ q : Nat.Primes, (q.val : ℝ) ∈ Set.Icc Y (D * Y) → P q → Q q) :
    Trim Y D δ Q := by
  obtain ⟨s, hs, good⟩ := h
  exact ⟨s, hs, fun q hq h' => i q hq (good q hq h')⟩

lemma trim_density {P : Nat.Primes → Prop}
    (hp : ∀ᶠ q in primeDensity, P q) {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∀ᶠ Y in atTop, Trim Y D δ P := by
  have hpos := lt_of_lt_of_le zero_lt_one hD
  change PrimeDensity.Large {q | P q} at hp
  unfold PrimeDensity.Large at hp
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_id.const_mul_atTop hpos).eventually (hp.bound (div_pos hδ hpos))]
    with Y hY hb
  let X := D * Y
  have y0 := lt_trans zero_lt_one hY
  have yx : Y ≤ X := le_mul_of_one_le_left y0.le hD
  have lpos : 0 < log X := log_pos (hY.trans_le yx)
  let s := PrimeDensity.missed {q | P q} X
  have hs : s.Finite := PrimeDensity.missed_finite ..
  refine ⟨hs.toFinset, ?_, fun q hq h => of_not_not fun hn =>
    h (hs.mem_toFinset.mpr ⟨hq.2, hn⟩)⟩
  refine (mul_le_mul_of_nonneg_left (log_le_log y0 yx) (Nat.cast_nonneg _)).trans ?_
  rw [← le_div_iff₀ lpos, ← Set.ncard_eq_toFinset_card _ hs]
  change ‖(s.ncard : ℝ)‖ ≤ δ / D * ‖X / log X‖ at hb
  rw [norm_of_nonneg (Nat.cast_nonneg _),
    norm_of_nonneg (div_nonneg (y0.le.trans yx) lpos.le), ← mul_div_assoc] at hb
  refine hb.trans_eq ?_
  unfold X
  rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']


variable {F : Type} [Field F] [NumberField F] {K : Type} [NormedField K] [CharZero K]

/-- A band of exponentially precise approximations. -/
def ApproxBand (f : FinPlace F → K) (n : ℕ) (Y D Z δ : ℝ) : Prop :=
  ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧
    Trim Y D δ fun q => ∀ v : FinPlace F, v.p = q →
      ∃ x ∈ E, Module.finrank ℚ E * (1 + weilHeight x) ≤ δ * n * log Y ∧
        ‖f v - x‖ ≤ Y ^ (-Z * (n : ℝ))

private theorem round_grid {a X : ℝ} (ha : 1 < a) (M : ℕ) (hX : a ^ (M + 1) ≤ X) :
    ∃ m : ℕ, M < m ∧ 1 < X ∧ X ≤ a ^ m ∧ a ^ m ≤ a * X ∧ log (a ^ m) ≤ 2 * log X := by
  have ax : a ≤ X := by
    simpa using ((pow_right_strictMono₀ ha).monotone (show 1 ≤ M + 1 by omega)).trans hX
  have x1 := ha.trans_le ax
  have x0 := (lt_trans zero_lt_one x1)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near x1.le ha
  have hx : a ^ (m+1) ≤ a * X := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hm (zero_le_one.trans ha.le)
  refine ⟨m + 1, ?_, x1, hm'.le, hx, ?_⟩
  · exact lt_of_le_of_lt (Nat.le_succ M)
      ((pow_right_strictMono₀ ha).lt_iff_lt.mp (hX.trans_lt hm'))
  · have := log_le_log (x0.trans hm') (hx.trans (mul_le_mul_of_nonneg_right ax x0.le))
    rwa [log_mul x0.ne' x0.ne', ← two_mul] at this

private theorem approx_of_far {f : FinPlace F → K} {n : ℕ} {X Y D Z δ C B A : ℝ}
    {E : IntermediateField ℚ K} (he : FiniteDimensional ℚ E)
    (hf : (farCount f Set.univ C B A X E : ℝ) < δ / 2 * X / log X)
    (hX : 1 < X) (hY : X ≤ Y) (hC : D * Y ≤ C * X) (hl : log Y ≤ 2 * log X)
    (ha : 0 ≤ A) (hz : 0 < Z) (hd : 0 < δ)
    (hA : A ≤ δ * n) (hB : 2 * Z * n ≤ B * A) :
    ApproxBand f n Y D Z δ := by
  let s : Set Nat.Primes :=
    {q | (q.val : ℝ) ∈ Set.Icc X (C * X) ∧
      ∃ v ∈ Set.univ, v.p = q ∧ Far (f v) E X A B}
  have hs : s.Finite := (finite_primes_le _).subset fun _ h => h.1.2
  have x0 := lt_trans zero_lt_one hX
  have lp := log_pos hX
  refine ⟨E, he, hs.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hs]
    change (s.ncard : ℝ) < _ at hf
    have h' := (lt_div_iff₀ lp).mp hf
    calc
      _ ≤ (s.ncard : ℝ) * (2 * log X) :=
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
      _ ≤ δ * X := by linarith only [h']
      _ ≤ _ := mul_le_mul_of_nonneg_left hY hd.le
  · intro q hq h v hv
    have hnf : ¬ Far (f v) E X A B :=
      fun hfar => h (hs.mem_toFinset.mpr
        ⟨⟨hY.trans hq.1, hq.2.trans hC⟩, v, trivial, hv, hfar⟩)
    unfold Far at hnf
    push Not at hnf
    obtain ⟨x, hx, hx', hx''⟩ := hnf
    refine ⟨x, hx, hx'.trans (mul_le_mul hA (log_le_log x0 hY) lp.le (ha.trans hA)), hx''.trans ?_⟩
    rw [rpow_def_of_pos x0, rpow_def_of_pos (x0.trans_le hY), exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hB lp.le
    have h2 := mul_le_mul_of_nonneg_right hl (mul_nonneg hz.le (Nat.cast_nonneg n))
    linarith only [h1, h2]

/-- Exponential bands available unless there is separation. -/
theorem approxBand_exists (f : FinPlace F → K) (h : ¬ Separation f Set.univ)
    {a D Z δ : ℝ} (ha : 1 < a) (hD : 1 ≤ D) (hZ : 0 < Z) (hd : 0 < δ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ M : ℕ, ∃ m : ℕ, M < m ∧ ApproxBand f n (a ^ m) D Z δ := by
  obtain ⟨T, tN, td⟩ : ∃ T : ℝ, N < T ∧ 1 ≤ δ * T :=
    (exists_gt (max (N : ℝ) (1 / δ))).imp (fun T hT =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hT,
        (div_le_iff₀' hd).mp ((le_max_right _ _).trans hT.le)⟩)
  have t0 : 0 < T := (Nat.cast_nonneg _).trans_lt tN
  unfold Separation at h
  push Not at h
  have hC : 1 < D * a := ha.trans_le (le_mul_of_one_le_left (zero_le_one.trans ha.le) hD)
  obtain ⟨A, hA, hbad⟩ := h _ hC (2 * Z * (T + 1)) (by positivity) (δ/2) (by positivity)
  have a0 := zero_le_one.trans hA
  let n := ⌈T * A⌉₊
  have nt : T * A ≤ n := Nat.le_ceil _
  have nN : N < n :=
    Nat.cast_lt.mp (tN.trans_le ((le_mul_of_one_le_right t0.le hA).trans nt))
  have na : A ≤ δ * n := calc
    _ ≤ δ * T * A := le_mul_of_one_le_left a0 td
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left nt hd.le
  have nb : 2 * Z * n ≤ 2 * Z * (T + 1) * A := by
    rw [mul_assoc (2 * Z), add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((Nat.ceil_lt_add_one (mul_nonneg t0.le a0)).le.trans (add_le_add le_rfl hA)) (by positivity)
  refine ⟨n, nN, fun M => ?_⟩
  obtain ⟨X, hX, E, he, hf⟩ := frequently_atTop.mp hbad (a ^ (M + 1))
  obtain ⟨m, hm, x1, hY, hY', hl⟩ := round_grid ha M hX
  exact ⟨m, hm, approx_of_far he hf x1 hY
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY' (zero_le_one.trans hD))
    hl a0 hZ hd na nb⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
