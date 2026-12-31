module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Cube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Discrete trace maximum principle on a cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hop (x : ι → ℝ) (i : ι) (h : ℝ) (j : ι) : ℝ :=
  if j = i then x j + h else x j

/-- A bound on sums of (axis) second differences, not charged per axis. -/
def LapBound (f : (ι → ℝ) → ℝ) (h b : ℝ) : Prop :=
  ∀ x, InCube x → ∀ S : Finset ι,
    (∀ i ∈ S, InCube (hop x i h) ∧ InCube (hop x i (-h))) →
    ∑ i ∈ S, ((f (hop x i h) - f x) + (f (hop x i (-h)) - f x)) ≤ b

private def symAvg (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  𝔼 ξ : ι → Bool, f (corner ξ * x)

variable {f : (ι → ℝ) → ℝ} {h b : ℝ}

private lemma sym_lap (hf : LapBound f h b) : LapBound (symAvg f) h b := by
  intro x hx S hS
  unfold symAvg
  simp_rw [← expect_sub_distrib, ← expect_add_distrib]
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty (fun ξ _ => ?_)
  have in_sym (y : ι → ℝ) (hy : InCube y) : InCube (corner ξ * y) := by
    intro i; rw [Pi.mul_apply, abs_mul, abs_corner, one_mul]; exact hy i
  have mh (i : ι) (z : ℝ) :
      corner ξ * hop x i z = hop (corner ξ * x) i (corner ξ i * z) := by
    funext j
    simp only [Pi.mul_apply, hop]
    split
    · next e => rw [e, mul_add]
    · rfl
  have c (i : ι) : corner ξ i = 1 ∨ corner ξ i = -1 := by unfold corner; split <;> simp
  have hs (i : ι) (hi : i ∈ S) :
      InCube (hop (corner ξ * x) i h) ∧ InCube (hop (corner ξ * x) i (-h)) := by
    have hp := in_sym _ (hS i hi).1
    have hn := in_sym _ (hS i hi).2
    rw [mh] at hp hn
    rcases c i with q|q
    · simp only [q, one_mul] at hp hn
      exact ⟨hp,hn⟩
    · simp only [q, neg_one_mul, neg_neg] at hp hn
      exact ⟨hn,hp⟩
  refine (sum_congr rfl (fun i _ => ?_)).trans_le (hf _ (in_sym x hx) S hs)
  rw [mh, mh]
  rcases c i with q|q
  · simp only [q, one_mul]
  · simp only [q, neg_one_mul, neg_neg]; exact add_comm ..

private lemma sym_corner {x : ι → ℝ} (hx : ∀ i, |x i| = 1) :
    symAvg f x = 𝔼 ξ : ι → Bool, f (corner ξ) := by
  let g (ξ : ι → Bool) (i : ι) := if x i = 1 then ξ i else !(ξ i)
  have hg : Function.Involutive g := by
    intro ξ; funext i; dsimp [g]; split <;> simp
  let e : (ι → Bool) ≃ (ι → Bool) := ⟨g, g, hg, hg⟩
  refine Fintype.expect_equiv e _ _ (fun ξ => congrArg f ?_)
  funext i
  change corner ξ i * x i = corner (g ξ) i
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hx i) with r|r
  · simp [corner, g, r]
  · cases q : ξ i <;> norm_num [corner, g, r, q]

private def rad (x : ι → ℝ) : ℝ :=
  1 + ∑ i, (1 - x i ^ 2)

omit [DecidableEq ι] in
private lemma rad_pos {x : ι → ℝ} (hx : InCube x) : 0 < rad x := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => ?_)
  nlinarith [sq_abs (x i), hx i, abs_nonneg (x i)]

private lemma rad_hop (x : ι → ℝ) (i : ι) (z : ℝ) :
    rad (hop x i z) - rad x = x i ^ 2 - (x i + z) ^ 2 := by
  unfold rad
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single i]
  · simp [hop]
  · intro j _ hji; simp [hop,hji]
  · simp

private lemma log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a) * a ≤ b - a := by
  rw [← Real.log_div hb.ne' ha.ne']
  calc
    _ ≤ (b / a - 1) * a := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    _ = _ := by rw [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul]

private def plus (f : (ι → ℝ) → ℝ) (D : ℝ) (x : ι → ℝ) : ℝ :=
  f x + D * Real.log (rad x)

private lemma full {C : ℝ} (hf : LapBound f h (C * h^2))
    (hh : 0 < h) (hc : 0 < C)
    {x : ι → ℝ} (hx : InCube x)
    (loc : ∀ i, |x i| < 1 → ∀ z, z = h ∨ z = -h →
      InCube (hop x i z) ∧ plus f (2*C) x ≤ plus f (2*C) (hop x i z)) :
    ∀ i, |x i| = 1 := by
  intro k
  by_contra hne
  let S := univ.filter fun i => |x i| < 1
  have hS : 1 ≤ (S.card : ℝ) := by
    have : 1 ≤ S.card := card_pos.mpr ⟨k, by simp [S, lt_of_le_of_ne (hx k) hne]⟩
    exact_mod_cast this
  have hr := rad_pos hx
  have hr' : rad x ≤ 2 * S.card := by
    unfold rad
    have hb : ∑ i, (1 - x i ^ 2) ≤ (S.card : ℝ) := by
      calc
        _ ≤ ∑ i, if |x i| < 1 then (1:ℝ) else 0 := sum_le_sum fun i _ => by
          split
          · linarith only [sq_nonneg (x i)]
          · next hi =>
              rw [← sq_abs, le_antisymm (hx i) (not_lt.mp hi)]
              simp
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    linarith only [hb,hS]
  have low (i) (hi : i ∈ S) (z) (hz : z = h ∨ z = -h) :
      (2 * C) * ((x i + z)^2 - x i ^ 2) ≤
        (f (hop x i z) - f x) * rad x := by
    obtain ⟨hp, he⟩ := loc i (mem_filter.mp hi).2 z hz
    have hlog := log_tangent hr (rad_pos hp)
    rw [rad_hop] at hlog
    unfold plus at he
    linarith only [mul_le_mul_of_nonneg_left hlog hc.le, mul_le_mul_of_nonneg_right he hr.le]
  have hbad : S.card * (4 * (C * h^2)) ≤ (C * h^2) * rad x := by
    have hl := hf x hx S fun i hi => ⟨(loc i (mem_filter.mp hi).2 _ (.inl rfl)).1,
      (loc i (mem_filter.mp hi).2 _ (.inr rfl)).1⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hl hr.le)
    rw [← nsmul_eq_mul, ← sum_const, sum_mul]
    exact sum_le_sum fun i hi => by
      linarith only [low i hi h (.inl rfl), low i hi (-h) (.inr rfl)]
  have hu : rad x < 4 * S.card := by linarith only [hr',hS]
  linarith only [hbad, mul_lt_mul_of_pos_left hu (mul_pos hc (pow_pos hh 2))]

private def grid (n : ℕ) : Set ℝ :=
  (fun k : ℤ => (k:ℝ) / n) '' Set.Icc (-(n:ℤ)) n

private lemma bound {n : ℕ} (hn : 0 < n) {x} (hx : x ∈ grid n) :
    |x| ≤ 1 := by
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨k, ⟨h₁,h₂⟩, rfl⟩ := hx
  rw [abs_le, le_div_iff₀ hn', div_le_iff₀ hn', neg_one_mul, one_mul]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private lemma step {n : ℕ} (hn : 0 < n) {x} (hx : x ∈ grid n) (hl : |x| < 1)
    (z : ℝ) (hz : z = 1/n ∨ z = -(1/n)) :
    x + z ∈ grid n := by
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨k, -, rfl⟩ := hx
  rw [abs_lt, lt_div_iff₀ hn', div_lt_iff₀ hn', neg_one_mul, one_mul] at hl
  have hk : -(n:ℤ) < k ∧ k < n := by exact_mod_cast hl
  rcases hz with rfl|rfl
  · refine ⟨k+1, ⟨by omega, by omega⟩, ?_⟩
    push_cast; ring
  · refine ⟨k-1, ⟨by omega, by omega⟩, ?_⟩
    push_cast; ring

lemma LapBound.corner_le {n : ℕ} {C : ℝ} (hn : 0 < n) (hc : 0 < C)
    (hf : LapBound f (1/n) (C * (1/n)^2)) :
    (𝔼 ξ : ι → Bool, f (corner ξ)) ≤
      f 0 + 2 * C * Real.log (1 + Fintype.card ι) := by
  let K := {x : ι → ℝ | ∀ i, x i ∈ grid n}
  have h0 : 0 ∈ K := fun i => ⟨0, ⟨by omega, by omega⟩, by simp⟩
  have hK : K.Finite := Set.Finite.pi' fun i => (Set.finite_Icc _ _).image _
  obtain ⟨x,hx,h⟩ := hK.isCompact.exists_isMinOn ⟨0,h0⟩
    (hK.continuousOn (f := plus (symAvg f) (2*C)))
  have hall : ∀ i, |x i| = 1 := by
    refine full (sym_lap hf) (by positivity) hc (fun i => bound hn (hx i)) ?_
    intro i hi z hz
    have hm : hop x i z ∈ K := by
      intro j; unfold hop
      split
      · next hji => rw [hji]; exact step hn (hx i) hi z hz
      · exact hx j
    exact ⟨fun j => bound hn (hm j), h hm⟩
  have hr : rad x = 1 := by
    have hs (i) : x i ^ 2 = 1 := by rw [← sq_abs, hall i, one_pow]
    simp [rad, hs]
  have hi := h h0
  simp only [plus, sym_corner hall, hr] at hi
  simpa [symAvg, rad] using hi

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace
