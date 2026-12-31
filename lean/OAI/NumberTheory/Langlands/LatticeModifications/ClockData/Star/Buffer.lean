module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star.StarDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Uniform buffer at a star

A later face `G` (single slot) contains a star in slot `i`, with hub color `t`.
We produce a vector `k` on `G` with zero polarization, positive bounded away from zero
outside the star, uniformly bounded above and below elsewhere. The constants are uniform
whenever ratios (length of any color / hub length) are bounded above,
the star step bounded below, and number of colors bounded.

This lets us lift earlier interior points `x` into later interior points with same
polarization: add `k` multiplied by the minimum star coordinate. At the earlier
barycenter the lifted image remains bounded and bounded away from zero.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star

open Supply Finset

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} (s : c.Star)

lemma sum_face {M} [AddCommMonoid M] (i) (f : Col → M) :
    ∑ a ∈ s.face i, f a = ∑ j, f (i, s.name j) := by
  rw [face, sum_image, names, sum_map]
  exact fun _ _ _ _ h => (Prod.mk.inj h).2


private lemma correction_bound (v : c.Jump → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ j, |v j / s.δ| ≤ L) :
    ∀ k, |s.correction v k| ≤ (1 + Fintype.card c.Jump) * L
  | none => by
    rw [correction, abs_neg]
    calc
      _ ≤ ∑ _ : c.Jump, L := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => h j)
      _ ≤ (1 + Fintype.card c.Jump) * L := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL
  | some j => (h j).trans (le_mul_of_one_le_left hL (le_add_of_nonneg_right (by positivity)))

private lemma buffer_aux {G : Face} {i : ℕ} {cols : Col → c.Color} {t : c.Color}
    {B d : ℝ} {N : ℕ} (hB : 0 < B) (hd : 0 < d)
    (hδ : d ≤ s.δ) (hsize : G.card ≤ N)
    (hsub : s.face i ⊆ G) (hcol : ∀ k, cols (i, s.name k) = s.color t k)
    (hr : ∀ a ∈ G, ∀ j, c.len (cols a) j ≤ B * c.len t j) :
    ∃ k : Col → ℝ, G.supports k ∧
      (∀ j, ∑ a ∈ G, k a * c.len (cols a) j = 0) ∧
      (∀ a ∈ G, a ∉ s.face i → k a = 1) ∧
      ∀ a, |k a| ≤ 1 + (1 + Fintype.card c.Jump) * (N * B / d) := by
  let v := fun j => -(∑ a ∈ G, c.len (cols a) j) / c.len t j
  refine ⟨fun a =>
    (if a ∈ G then 1 else 0) + (if a ∈ s.face i then s.correction v (s.idx a.2) else 0),
    ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [ite_eq_right ha, ite_eq_right (mt (@hsub a) ha), add_zero]
  · intro j
    simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_mem, inter_self,
      inter_eq_right.mpr hsub, sum_face, hcol, idx_name]
    rw [← polar_apply, polar_correction]
    simp only [v, div_mul_cancel₀ _ (c.len_pos t j).ne', add_neg_cancel]
  · intro a ha ha'
    simp only [ite_eq_left ha, ite_eq_right ha', add_zero]
  · intro a
    apply (abs_add_le ..).trans
    apply add_le_add
    · split <;> simp
    split
    · apply s.correction_bound v (by positivity)
      intro j
      dsimp [v]
      rw [abs_div, abs_of_pos (hd.trans_le hδ), abs_div, abs_of_pos (c.len_pos ..), abs_neg]
      apply div_le_div₀ (by positivity) _ hd hδ
      rw [div_le_iff₀ (c.len_pos ..), mul_assoc]
      calc
        _ ≤ ∑ _a ∈ G, B * c.len t j :=
          (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => by
            rw [abs_of_pos (c.len_pos ..)]; exact hr a ha j)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize)
            (mul_nonneg hB.le (c.len_pos ..).le)
    · rw [abs_zero]; positivity

variable (c)

theorem uniform_buffer {B d : ℝ} (hB : 0 < B) (hd : 0 < d) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ {G : Face} {i : ℕ} {cols : Col → c.Color} {t : c.Color}
        (s : c.Star), d ≤ s.δ → G.card ≤ N → s.face i ⊆ G →
        (∀ k, cols (i, s.name k) = s.color t k) →
        (∀ a ∈ G, ∀ j, c.len (cols a) j ≤ B * c.len t j) →
        ∃ k : Col → ℝ, G.supports k ∧
          (∀ j, ∑ a ∈ G, k a * c.len (cols a) j = 0) ∧
          (∀ a ∈ G, a ∉ s.face i → k a = ε) ∧ ∀ a, |k a| ≤ 1 / 2 := by
  let C : ℝ := 1 + (1 + Fintype.card c.Jump) * (N * B / d)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  let ε := 1 / 2 / C
  have he : 0 < ε := div_pos (by norm_num) (zero_lt_one.trans_le hC)
  refine ⟨ε, he, div_le_self (by norm_num) hC, ?_⟩
  intro G i cols t s hδ hsize hsub hcol hr
  obtain ⟨k, hs, hp, h1, h2⟩ := s.buffer_aux hB hd hδ hsize hsub hcol hr
  refine ⟨fun a => ε * k a, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [hs a ha, mul_zero]
  · intro j; simp only [mul_assoc, ← mul_sum, hp, mul_zero]
  · intro a ha hn; simp only [h1 a ha hn, mul_one]
  · intro a
    simp only [abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (h2 a) he.le).trans_eq
      (div_mul_cancel₀ _ (zero_lt_one.trans_le hC).ne')

/-- Lift any nonnegative coordinates (bounded below by `r>0` on the star) to the interior.
Conclusion gives also the uniform upper bound via displacement estimate. -/
theorem uniform_lift {B d : ℝ} (hB : 0 < B) (hd : 0 < d) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Face} {i : ℕ} {cols : Col → c.Color} {t : c.Color}
        (s : c.Star), d ≤ s.δ → G.card ≤ N → s.face i ⊆ G →
        (∀ k, cols (i, s.name k) = s.color t k) →
        (∀ a ∈ G, ∀ j, c.len (cols a) j ≤ B * c.len t j) →
        ∀ x : Col → ℝ, G.supports x → 0 ≤ x →
          ∀ r : ℝ, 0 < r → (∀ a ∈ s.face i, r ≤ x a) →
          ∃ y : Col → ℝ, G.supports y ∧
            (∀ j, ∑ a ∈ G, y a * c.len (cols a) j = ∑ a ∈ G, x a * c.len (cols a) j) ∧
            (∀ a ∈ G, r * ε ≤ y a) ∧ ∀ a, |y a - x a| ≤ r / 2 := by
  obtain ⟨ε, hε, hε', h⟩ := uniform_buffer c hB hd N
  refine ⟨ε, hε, ?_⟩
  intro G i cols t s hδ hsize hsub hcol hr x hxs hx r hr0 hxr
  obtain ⟨k, hs, hp, h1, h2⟩ := h s hδ hsize hsub hcol hr
  have hh (a) : |r * k a| ≤ r / 2 := by
    rw [abs_mul, abs_of_pos hr0, div_eq_mul_one_div r]
    exact mul_le_mul_of_nonneg_left (h2 a) hr0.le
  refine ⟨fun a => x a + r * k a, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [hxs a ha, hs a ha, mul_zero, add_zero]
  · intro j
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hp, mul_zero, add_zero]
  · intro a ha
    change _ ≤ x a + r * k a
    by_cases ha' : a ∈ s.face i
    · have := mul_le_mul_of_nonneg_left hε' hr0.le
      linarith only [this, hxr a ha', (abs_le.mp (hh a)).1]
    · rw [h1 a ha ha']
      exact le_add_of_nonneg_left (hx a)
  · intro a; simpa using hh a

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
