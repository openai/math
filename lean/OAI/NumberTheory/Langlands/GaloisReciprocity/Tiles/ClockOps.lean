module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Clock
public import OAI.Logic.Langlands.Pulse.GlimRules
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averages with clocks

All-cell assertions imply estimates on the finite mean and (nonnegative)
weighted sums.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse UFrame
open scoped BigOperators

variable [Scope]

variable {ι : ∀ [Tick], Type*} [∀ [Tick], Fintype ι] [∀ [Tick], Nonempty ι]
variable {a b : ∀ [Tick], ℝ} {f g : ∀ [Tick], ι → ℝ}

lemma often_max (f : ∀ [Tick], ι → ℝ) :
    ∃ i : ∀ [Tick], ι, Often (∀ j, f j ≤ f i) := by
  refine (often_exists (p := fun i => ∀ j, f j ≤ f i)).mp (Often.pure ?_)
  intro
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ f Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

lemma select_high (f : ∀ [Tick], ι → ℝ) :
    ∃ i : ∀ [Tick], ι, glim (𝔼 j, f j) ≤ glim (f i) := by
  obtain ⟨i,h⟩ := often_max f
  refine ⟨i, ?_⟩
  pulse [h] with h
  exact Finset.expect_le Finset.univ_nonempty fun j _ => h j

lemma select_low (f : ∀ [Tick], ι → ℝ) :
    ∃ i : ∀ [Tick], ι, glim (f i) ≤ glim (𝔼 j, f j) := by
  obtain ⟨i,h⟩ := select_high (fun j => -f j)
  exact ⟨i,by pulse [h]; simp only [Finset.expect_neg_distrib, neg_le_neg_iff]; exact id⟩

lemma select_large (f : ∀ [Tick], ι → ℝ) :
    ∃ i : ∀ [Tick], ι, |glim (𝔼 j, f j)| ≤ |glim (f i)| := by
  obtain ⟨i,h⟩ := select_high (fun j => |f j|)
  exact ⟨i,by pulse [h]; exact (Finset.abs_expect_le ..).trans⟩

lemma moderate_avg {s : HR} (h : ∀ i : ∀ [Tick], ι, Moderate s (glim (f i))) :
    Moderate s (glim (𝔼 j, f j)) :=
  (select_large f).elim fun i hi => (h i).of_abs_le hi

lemma negligible_avg {s : HR} (h : ∀ i : ∀ [Tick], ι, Negligible s (glim (f i))) :
    Negligible s (glim (𝔼 j, f j)) :=
  (select_large f).elim fun i hi => (h i).mono (leO_of_abs_le hi)

variable [Clock]
variable {C : HR}

lemma ink_avg_le (h : ∀ i : ∀ [Tick], ι, ink (f i) ≤ C) :
    ink (𝔼 j, f j) ≤ C :=
  (select_high f).elim fun i hi => (ink_le hi).trans (h i)

lemma le_ink_avg (h : ∀ i : ∀ [Tick], ι, C ≤ ink (f i)) :
    C ≤ ink (𝔼 j, f j) :=
  (select_low f).elim fun i hi => (h i).trans (ink_le hi)

lemma ink_avg_const (h : ∀ i : ∀ [Tick], ι, ink (f i) = C) :
    ink (𝔼 j, f j) = C :=
  le_antisymm (ink_avg_le (fun i => (h i).le)) (le_ink_avg (fun i => (h i).ge))

lemma ink_avg_mono (h : ∀ i : ∀ [Tick], ι, ink (f i) ≤ ink (g i)) :
    ink (𝔼 j, f j) ≤ ink (𝔼 j, g j) := by
  have H := ink_avg_le (f := fun j => f j - g j) (C := 0)
    (fun i => (ink_sub ..).trans_le (sub_nonpos.mpr (h i)))
  simpa only [Finset.expect_sub_distrib, ink_sub, sub_nonpos] using H

lemma ink_avg_congr (h : ∀ i : ∀ [Tick], ι, ink (f i) = ink (g i)) :
    ink (𝔼 j, f j) = ink (𝔼 j, g j) :=
  (ink_avg_mono fun i => (h i).le).antisymm (ink_avg_mono fun i => (h i).ge)

/-! ### Useful ink arithmetic -/

lemma ink_le_iff :
    ink a ≤ ink b ↔ Negligible base (glim (max (a-b) 0)) := by
  rw [glim_max,glim_sub,glim_zero]
  exact trim_le

lemma ink_mul_le_left {p : ∀ [Tick], ℝ} (h : ink a ≤ ink b)
    (hp : Moderate base (glim p)) (hp' : 0 ≤ glim p) :
    ink (p*a) ≤ ink (p*b) := by
  rw [ink_le_iff] at *
  simp only [glim_rules] at *
  rw [← mul_sub, ← mul_zero (glim p), ← mul_max_of_nonneg _ _ hp']
  exact hp.mul_negligible h

lemma ink_strict (h : ink a < ink b) : glim a < glim b :=
  (trim_mono base).reflect_lt h

lemma ink_max (a b : ∀ [Tick], ℝ) : ink (max a b) = max (ink a) (ink b) := by
  rw [ink,glim_max]; exact (trim_mono base).map_max

lemma ink_min (a b : ∀ [Tick], ℝ) : ink (min a b) = min (ink a) (ink b) := by
  rw [ink,glim_min]; exact (trim_mono base).map_min

lemma ink_le_of_err {ε : ∀ [Tick], ℝ} (h : glim a ≤ glim b + glim ε)
    (hε : Negligible base (glim ε)) : ink a ≤ ink b := by
  have := ink_le ((glim_add b ε).symm ▸ h : glim a ≤ glim (b+ε))
  rwa [ink_add,ink_eq_zero.mpr hε,add_zero] at this

/-! ### Weighted estimates -/

section

variable {p : ∀ [Tick], ι → ℝ}
variable (hp : Often (∀ i, 0 ≤ p i)) (hm : Moderate base (glim (∑ i, p i)))
include hp hm

/-- Ink comparison under nonnegative weighting of moderate total mass.
No estimates required on zero weights. -/
lemma ink_weighted_mono
    (h : ∀ i : ∀ [Tick], ι, Often (0 < p i) → ink (f i) ≤ ink (g i)) :
    ink (∑ i, p i * f i) ≤ ink (∑ i, p i * g i) := by
  let d : ∀ [Tick], ι → ℝ := fun i => if 0 < p i then f i-g i else 0
  obtain ⟨j,hj⟩ := often_max d
  have hd : ink (d j) ≤ 0 := by
    rw [← ink_zero]
    by_cases hpos : Often (0 < p j)
    · have : glim (d j) = glim (f j-g j) := by pulse [hpos] with h; exact ite_eq_left h
      rw [ink_congr this,ink_sub,ink_zero,sub_nonpos]
      exact h j hpos
    · apply ink_le; pulse [often_not.mpr hpos] with h; exact (ite_eq_right h).le
  replace hd : ink ((∑ i, p i) * d j) ≤ 0 := by
    rw [← ink_zero] at hd
    simpa only [mul_zero,ink_zero] using
      ink_mul_le_left hd hm (by pulse [hp] with h; exact Finset.sum_nonneg fun i _ => h i)
  rw [← sub_nonpos, ← ink_sub]
  refine le_trans (ink_le ?_) hd
  pulse [hj,hp] with hj hp
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  · rw [← mul_sub, ← (show d i = f i - g i from ite_eq_left hi)]
    exact mul_le_mul_of_nonneg_left (hj i) hi.le

lemma ink_weighted_le (ha : Moderate base (glim a))
    (h : ∀ i : ∀ [Tick], ι, Often (0 < p i) → ink (f i) ≤ ink a) :
    ink (∑ i, p i * f i) ≤ ink (∑ i, p i) * ink a := by
  rw [← ink_mul hm ha]
  simpa only [← Finset.sum_mul] using ink_weighted_mono hp hm (g := fun _ => a) h

lemma le_ink_weighted (ha : Moderate base (glim a))
    (h : ∀ i : ∀ [Tick], ι, Often (0 < p i) → ink a ≤ ink (f i)) :
    ink (∑ i, p i) * ink a ≤ ink (∑ i, p i * f i) := by
  rw [← ink_mul hm ha]
  simpa only [← Finset.sum_mul] using ink_weighted_mono hp hm (f := fun _ => a) h

end

lemma ink_sum_mono (hm : Moderate base (glim fun [Tick] => (Fintype.card ι : ℝ)))
    (h : ∀ i : ∀ [Tick], ι, ink (f i) ≤ ink (g i)) :
    ink (∑ i, f i) ≤ ink (∑ i, g i) := by
  simpa using ink_weighted_mono (p := fun _ => 1) (by pulse; simp)
    (by simpa using hm) (fun i _ => h i)

lemma ink_sum {ι : Type*} (s : Finset ι) (f : ∀ [Tick], ι → ℝ) :
    ink (∑ i ∈ s, f i) = ∑ i ∈ s, ink (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ink_zero]
  | @insert i s h ih => simp [h,ink_add,ih]

omit [Clock] in
lemma limited_std (a : ℝ) : Limited (uf.std a) := by
  obtain ⟨n,h⟩ := exists_nat_gt |a|
  refine limited_iff.mpr ⟨n,?_⟩
  pulse; exact h.le

lemma ink_std_mul (c : ℝ) (a : ∀ [Tick], ℝ) :
    ink (c*a) = uf.std c * ink a := by
  rw [ink, glim_mul, glim_std, ← trim_std base c]
  apply trim_mul_trim_left
  exact (limited_std c).moderate

lemma ink_avg {ι : Type*} [Fintype ι] (f : ∀ [Tick], ι → ℝ) :
    ink (𝔼 i, f i) = 𝔼 i, ink (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ink_std_mul, ink_sum]
  simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
