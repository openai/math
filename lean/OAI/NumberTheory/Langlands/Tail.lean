module

public import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PhaseLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tail bounds

Instead of integrating to the left or right (P4 `solves:cuterror`),
we sample sine tests on a half-spaced ray. This still gives a subadditive
tail test. It grows linearly near the boundary (in fact the exact sine
factor there is helpful).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory
open scoped Real

private def staircase (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, sineHat (x - k / 2)

private lemma stair_succ (n : ℕ) (x : ℝ) :
    staircase (n+1) x = staircase n (x - 1/2) + sineHat x := by
  unfold staircase
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_add, Nat.cast_one, add_div]
  congr 1
  apply Finset.sum_congr rfl
  intro
  intros
  congr 1
  ring

private lemma stair_nonneg (n : ℕ) (x : ℝ) : 0 ≤ staircase n x :=
  Finset.sum_nonneg fun _ _ => sineHat_nonneg _

private lemma stair_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) : staircase n x = 0 :=
  Finset.sum_eq_zero fun k _ => sineHat_of_nonpos (sub_nonpos.mpr (hx.trans (by positivity)))

private lemma stair_small (n : ℕ) {x : ℝ} (hx : x ≤ 1/2) :
    staircase n x ≤ sineHat x := by
  cases n with
  | zero => simpa [staircase] using sineHat_nonneg x
  | succ n => rw [stair_succ, stair_zero _ (sub_nonpos.mpr hx), zero_add]

private lemma stair_le (n : ℕ) (x : ℝ) : staircase n x ≤ 2 := by
  induction n generalizing x with
  | zero => simp [staircase]
  | succ n ih =>
    rw [stair_succ]
    rcases le_total x 1 with h|h
    · have l := (stair_small n (x := x-1/2) (by linarith)).trans (sineHat_le_one _)
      linarith [sineHat_le_one x]
    · rw [sineHat_of_one_le h, add_zero]
      apply ih

private lemma cos_eq_sin (x : ℝ) : Real.cos (π * (1/2-x)) = Real.sin (π*x) := by
  rw [mul_sub, mul_one_div, Real.cos_pi_div_two_sub]

private lemma sine_mono {x y : ℝ} (hx : x ≤ y) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    sineHat x ≤ Real.sin (π*y) := by
  rcases le_total x 0 with hx'|hx'
  · rw [sineHat_of_nonpos hx', ← sineHat_of_mem ⟨hy, by linarith⟩]
    apply sineHat_nonneg
  rw [sineHat_of_mem ⟨hx', by linarith⟩, ← cos_eq_sin, ← cos_eq_sin]
  exact cos_pi_mul_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)

private lemma le_stair {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (n : ℕ) {x : ℝ} (hx : δ ≤ x) (hx' : x ≤ n / 2) :
    Real.sin (π*δ) ≤ staircase n x := by
  induction n generalizing x with
  | zero => norm_num at hx'; linarith
  | succ n ih =>
    rw [stair_succ]
    rcases le_total x (3/4) with h|h
    · refine le_add_of_nonneg_of_le (stair_nonneg _ _) ?_
      rw [sineHat_of_mem ⟨by linarith, by linarith⟩, ← cos_eq_sin, ← cos_eq_sin]
      exact cos_pi_mul_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    · push_cast at hx'
      exact (ih (by linarith) (by linarith)).trans (le_add_of_nonneg_right (sineHat_nonneg _))

private lemma sine_flip (x : ℝ) : sineHat (1 - x) = sineHat x := by
  by_cases h : x ∈ Set.Icc 0 1
  · obtain ⟨l, u⟩ := h
    rw [sineHat_of_mem ⟨by linarith, by linarith⟩, sineHat_of_mem ⟨l, u⟩,
      mul_sub, mul_one, Real.sin_pi_sub]
  · rw [sineHat_of_notMem, sineHat_of_notMem]
    · exact fun hx => h (Set.Ioo_subset_Icc_self hx)
    · rintro ⟨l, u⟩; exact h ⟨by linarith, by linarith⟩

namespace Price

variable {C : TriCat} (P : Price C) {A X B : C} {p δ : ℝ}

private def Steps (v : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k x, sineHat (x - v k) = sineHat (f x - k/2)

private lemma stepsUp (p : ℝ) : Steps (fun k => p + k/2) (fun x => x-p) :=
  fun _ _ => congrArg sineHat (by ring)

private lemma stepsLo (p : ℝ) : Steps (fun k => p - 1 - k/2) (fun x => p-x) :=
  fun _ _ => (sine_flip _).symm.trans (congrArg sineHat (by ring))

variable {v : ℕ → ℝ} {f : ℝ → ℝ}

private lemma stair_int (X : C) (h : Steps v f) (n : ℕ) :
    Integrable (fun x => staircase n (f x)) (P.τ X) ∧
    ∫ x, staircase n (f x) ∂P.τ X = ∑ k ∈ Finset.range n, P.r (v k) X := by
  unfold Steps at h
  simp only [staircase, ← h]
  refine ⟨integrable_finsetSum _ (fun _ _ => integrable_sineHat_sub ..), ?_⟩
  simp only [P.r_eq_sineTransform, sineTransform]
  exact integral_finsetSum _ (fun _ _ => integrable_sineHat_sub ..)

private lemma tail_bound {c : ℝ} (h : Steps v f)
    (hb : ∀ n, ∀ᵐ x ∂P.τ X, staircase n (f x) ≤ c) :
    Summable (fun k => P.r (v k) X) ∧ ∑' k, P.r (v k) X ≤ c * P.mass X := by
  have l (n : ℕ) : ∑ k ∈ Finset.range n, P.r (v k) X ≤ c * P.mass X := by
    obtain ⟨hi, he⟩ := P.stair_int X h n
    simpa [he, integral_const, P.real_τ_univ, mul_comm] using
      integral_mono_ae hi (integrable_const _) (hb n)
  have s := summable_of_sum_range_le (fun _ => P.r_nonneg _ _) l
  exact ⟨s, s.tsum_le_of_sum_range_le l⟩

private lemma tail_two (X : C) (h : Steps v f) :
    Summable (fun k => P.r (v k) X) ∧ ∑' k, P.r (v k) X ≤ 2 * P.mass X :=
  P.tail_bound h (fun _ => Filter.Eventually.of_forall fun _ => stair_le _ _)

private lemma tail_small (h : Steps v f) (d : 0 ≤ δ) (l : δ ≤ 1/2)
    (hi : ∀ᵐ x ∂P.τ X, f x ≤ δ) :
    ∑' k, P.r (v k) X ≤ Real.sin (π*δ) * P.mass X :=
  (P.tail_bound h (fun _ => hi.mono fun _ hx =>
    (stair_small _ (hx.trans l)).trans (sine_mono hx d l))).2

private lemma tail_large {c : ℝ} (h : Steps v f) (d : 0 < δ) (l : δ ≤ 1/4)
    (hi : ∀ᵐ x ∂P.τ X, δ ≤ f x) (hb : ∀ᵐ x ∂P.τ X, f x ≤ c) :
    Real.sin (π*δ) * P.mass X ≤ ∑' k, P.r (v k) X := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*c)
  refine le_trans ?_ ((P.tail_two X h).1.sum_le_tsum (Finset.range n)
    fun _ _ => P.r_nonneg _ _)
  rw [← (P.stair_int X h n).2]
  calc
    _ = ∫ _x, Real.sin (π*δ) ∂P.τ X := by simp [P.real_τ_univ, mul_comm]
    _ ≤ _ := integral_mono_ae (integrable_const _) (P.stair_int X h n).1
      ((hi.and hb).mono fun _ hx => le_stair d l _ hx.1 (hx.2.trans (by linarith)))

public section

/-- Upper tail test from endpoint p. Vanishes on objects bounded above by p. -/
@[expose] def tailUp (p : ℝ) (X : C) := ∑' k : ℕ, P.r (p + k/2) X

/-- Lower tail test to endpoint p. Vanishes on objects bounded below by p. -/
@[expose] def tailLo (p : ℝ) (X : C) := ∑' k : ℕ, P.r (p - 1 - k/2) X

lemma tailUp_small (d : 0 ≤ δ) (l : δ ≤ 1/2) (h : P.Low (p+δ) X) :
    P.tailUp p X ≤ Real.sin (π*δ) * P.mass X :=
  P.tail_small (stepsUp p) d l ((P.ae_le_of_low h).mono fun _ hx => by linarith)

lemma tailLo_small (d : 0 ≤ δ) (l : δ ≤ 1/2) (h : P.Ge (p-δ) X) :
    P.tailLo p X ≤ Real.sin (π*δ) * P.mass X :=
  P.tail_small (stepsLo p) d l ((P.ae_ge_of_ge h).mono fun _ hx => by linarith)

lemma tailUp_large (d : 0 < δ) (l : δ ≤ 1/4) (h : P.Ge (p+δ) X) :
    Real.sin (π*δ) * P.mass X ≤ P.tailUp p X := by
  obtain ⟨_, b, _, hb⟩ := P.bounded X
  exact P.tail_large (c := b-p) (stepsUp p) d l
    ((P.ae_ge_of_ge h).mono fun _ hx => by linarith)
    ((P.ae_le_of_low hb).mono fun _ hx => by linarith)

lemma tailLo_large (d : 0 < δ) (l : δ ≤ 1/4) (h : P.Low (p-δ) X) :
    Real.sin (π*δ) * P.mass X ≤ P.tailLo p X := by
  obtain ⟨a, _, ha, _⟩ := P.bounded X
  exact P.tail_large (c := p-a) (stepsLo p) d l
    ((P.ae_le_of_low h).mono fun _ hx => by linarith)
    ((P.ae_ge_of_high ha).mono fun _ hx => by linarith)

lemma tailUp_nonneg (p : ℝ) (X : C) : 0 ≤ P.tailUp p X :=
  tsum_nonneg fun _ => P.r_nonneg _ _

lemma tailUp_le (p : ℝ) (X : C) : P.tailUp p X ≤ 2 * P.mass X :=
  (P.tail_two X (stepsUp p)).2

lemma summable_tailUp (p : ℝ) (X : C) : Summable (fun k : ℕ => P.r (p + k/2) X) :=
  (P.tail_two X (stepsUp p)).1

lemma tailUp_triangle (p : ℝ) (t : C.ext A X B) :
    P.tailUp p X ≤ P.tailUp p A + P.tailUp p B := by
  rw [tailUp, tailUp, tailUp, ← (P.summable_tailUp p A).tsum_add (P.summable_tailUp p B)]
  exact (P.summable_tailUp p X).tsum_le_tsum (fun _ => P.r_triangle _ t)
    ((P.summable_tailUp p A).add (P.summable_tailUp p B))

lemma tailUp_split (p : ℝ) {q : ℝ} (t : P.IsCut q A X B) :
    P.tailUp p X = P.tailUp p A + P.tailUp p B := by
  rw [tailUp, tailUp, tailUp, ← (P.summable_tailUp p A).tsum_add (P.summable_tailUp p B)]
  exact tsum_congr fun _ => P.r_split _ t

lemma tailUp_low (h : P.Low p X) : P.tailUp p X = 0 := by
  apply le_antisymm _ (P.tailUp_nonneg _ _)
  simpa using P.tailUp_small (p := p) (X := X) (δ := 0) le_rfl (by norm_num) (by simpa)

lemma tailLo_nonneg (p : ℝ) (X : C) : 0 ≤ P.tailLo p X :=
  tsum_nonneg fun _ => P.r_nonneg _ _

lemma tailLo_le (p : ℝ) (X : C) : P.tailLo p X ≤ 2 * P.mass X :=
  (P.tail_two X (stepsLo p)).2

lemma summable_tailLo (p : ℝ) (X : C) : Summable (fun k : ℕ => P.r (p - 1 - k/2) X) :=
  (P.tail_two X (stepsLo p)).1

lemma tailLo_triangle (p : ℝ) (t : C.ext A X B) :
    P.tailLo p X ≤ P.tailLo p A + P.tailLo p B := by
  rw [tailLo, tailLo, tailLo, ← (P.summable_tailLo p A).tsum_add (P.summable_tailLo p B)]
  exact (P.summable_tailLo p X).tsum_le_tsum (fun _ => P.r_triangle _ t)
    ((P.summable_tailLo p A).add (P.summable_tailLo p B))

lemma tailLo_split (p : ℝ) {q : ℝ} (t : P.IsCut q A X B) :
    P.tailLo p X = P.tailLo p A + P.tailLo p B := by
  rw [tailLo, tailLo, tailLo, ← (P.summable_tailLo p A).tsum_add (P.summable_tailLo p B)]
  exact tsum_congr fun _ => P.r_split _ t

lemma tailLo_ge (h : P.Ge p X) : P.tailLo p X = 0 := by
  apply le_antisymm _ (P.tailLo_nonneg _ _)
  simpa using P.tailLo_small (p := p) (X := X) (δ := 0) le_rfl (by norm_num) (by simpa)

lemma tailUp_upper (p : ℝ) (X : C) : P.tailUp p (P.upper p X) = P.tailUp p X := by
  rw [P.tailUp_split p (P.cut p X), P.tailUp_low (P.lower_low _ _), add_zero]

lemma tailLo_lower (p : ℝ) (X : C) : P.tailLo p (P.lower p X) = P.tailLo p X := by
  rw [P.tailLo_split p (P.cut p X), P.tailLo_ge (P.high_ge (P.upper_high _ _)), zero_add]

end
end Price

public section

/-- Cost of extracting tails with margin δ. -/
@[expose] def tailConst (δ : ℝ) := (min δ (1/4))⁻¹

lemma tailConst_pos {δ : ℝ} (h : 0 < δ) : 0 < tailConst δ := by
  unfold tailConst
  positivity

lemma tailConst_bound {δ x y : ℝ} (h : 0 < δ) (hy : 0 ≤ y)
    (hb : ∀ d : ℝ, 0 < d → d ≤ δ → d ≤ 1/4 → Real.sin (π*d) * x ≤ 2*y) :
    x ≤ tailConst δ * y := by
  let d := min δ (1/4)
  have d₀ : 0 < d := lt_min h (by norm_num)
  have d₁ : d ≤ 1/4 := min_le_right ..
  rcases le_total x 0 with hx|hx
  · exact hx.trans (mul_nonneg (tailConst_pos h).le hy)
  have hsin := Real.le_sin_mul (x := 2*d) (by positivity) (by linarith)
  rw [show π/2*(2*d) = π*d by ring] at hsin
  rw [tailConst, le_inv_mul_iff₀ d₀]
  have h' := (mul_le_mul_of_nonneg_right hsin hx).trans (hb d d₀ (min_le_left ..) d₁)
  change d * x ≤ y
  linarith

namespace Price

variable {C : TriCat} (P : Price C) {A X B : C} {δ : ℝ}

lemma mass_upper_triangle (p : ℝ) (h : 0 < δ) (t : C.ext A X B) :
    P.mass (P.upper p X) ≤
      tailConst δ * (P.mass (P.upper (p-δ) A) + P.mass (P.upper (p-δ) B)) := by
  apply tailConst_bound h (add_nonneg (P.mass_nonneg _) (P.mass_nonneg _))
  intro d d₀ ld d₁
  apply (P.tailUp_large d₀ d₁ (p := p-δ)
    (P.high_ge (P.high_mono (P.upper_high _ _) (by linarith)))).trans
  calc
    _ ≤ P.tailUp (p-δ) X := by
      rw [P.tailUp_split _ (P.cut p X)]
      exact le_add_of_nonneg_right (P.tailUp_nonneg ..)
    _ ≤ _ := by
      apply (P.tailUp_triangle _ t).trans
      rw [← P.tailUp_upper _ A, ← P.tailUp_upper _ B, mul_add]
      exact add_le_add (P.tailUp_le ..) (P.tailUp_le ..)

lemma mass_lower_triangle (p : ℝ) (h : 0 < δ) (t : C.ext A X B) :
    P.mass (P.lower p X) ≤
      tailConst δ * (P.mass (P.lower (p+δ) A) + P.mass (P.lower (p+δ) B)) := by
  apply tailConst_bound h (add_nonneg (P.mass_nonneg _) (P.mass_nonneg _))
  intro d d₀ ld d₁
  apply (P.tailLo_large d₀ d₁ (p := p+δ)
    (P.low_mono (P.lower_low _ _) (by linarith))).trans
  calc
    _ ≤ P.tailLo (p+δ) X := by
      rw [P.tailLo_split _ (P.cut p X)]
      exact le_add_of_nonneg_left (P.tailLo_nonneg ..)
    _ ≤ _ := by
      apply (P.tailLo_triangle _ t).trans
      rw [← P.tailLo_lower _ A, ← P.tailLo_lower _ B, mul_add]
      exact add_le_add (P.tailLo_le ..) (P.tailLo_le ..)

lemma tailUp_lower (p : ℝ) (X : C) {d : ℝ}
    (hd : 0 ≤ d) (l : d ≤ 1/2) (h : d ≤ δ) :
    P.tailUp (p-d) (P.lower p X) ≤ Real.sin (π*d) * P.mass (P.piece (p-δ) p X) := by
  rw [P.tailUp_split _ (P.cut_lower (a := p-δ) (b := p) (by linarith) X)]
  rw [P.tailUp_low (P.low_mono (P.lower_low (p-δ) X) (by linarith)), add_zero]
  apply P.tailUp_small hd l
  simpa using (P.piece_ioc (p-δ) p X).2

lemma tailLo_upper (p : ℝ) (X : C) {d : ℝ}
    (hd : 0 ≤ d) (l : d ≤ 1/2) (h : d ≤ δ) :
    P.tailLo (p+d) (P.upper p X) ≤ Real.sin (π*d) * P.mass (P.piece p (p+δ) X) := by
  rw [P.tailLo_split _ (P.cut_upper (a := p) (b := p+δ) (by linarith) X)]
  rw [P.tailLo_ge (P.high_ge (P.high_mono (P.upper_high (p+δ) X) (by linarith))), zero_add]
  apply P.tailLo_small hd l
  simpa using P.high_ge (P.piece_ioc p (p+δ) X).1

end Price
end
end OAI.NumberTheory.Langlands
