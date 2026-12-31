module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Polygon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Edges
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Fejer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.SmallRoots
public import Mathlib.Data.Nat.Log

/-!
# Stretching the spectrum

For edges to be treated by a single quadrature, choose a positive
step preserving the entire spectrum's distinctness. Choose it
so the polygon degrees themselves give a short window.

Quantitative bounds stated with ceil binary log.
-/

@[expose] public section

noncomputable section

open Function Filter Finset
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


def scale (s : ℕ) := 12 + 3 * Nat.clog 2 s

def cost (s : ℕ) := 4 + 272 * scale s

def stretch {I : Type} (u : I → Circle) (k : ℕ) := fun i => u i ^ k

open Sampler

private theorem safe (s : ℕ) : s^2 * cost s < 4 * 2^(scale s) := by
  have sb := Nat.le_pow_clog (by decide : 1 < 2) s
  unfold cost scale
  generalize Nat.clog 2 s = b at *
  have bp : 0 < 2^b := by positivity
  have lin : (4 + 272 * (12 + 3*b)) < 4 * 2^12 * 2^b := by
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc
    _ ≤ (2^b)^2 * _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sb _)
    _ < (2^b)^2 * (4 * 2^12 * 2^b) := Nat.mul_lt_mul_of_pos_left lin (by positivity)
    _ = _ := by rw [pow_add,mul_comm 3 b,pow_mul]; ring

open Real in
private theorem bound {L} [NeZero L] (z : Circle)
    (cond : orderOf z = 0 ∨ orderOf z ∣ L) (d : ℕ) :
    ∀ᶠ R in atTop,
      𝔼 p : Tickets L R, capped d (z ^ step p) ≤ 4 + 272 * d := by
  rcases cond with zero|dvd
  · filter_upwards [PowerMix.infinite zero L (2^d)] with _ mix
    exact Fejer.budget mix le_rfl

  apply Eventually.of_forall
  intro R
  rcases le_total ((2^d)^5) (orderOf z) with big|small
  · exact Fejer.budget (PowerMix.large dvd big R) le_rfl
  have pos := Nat.pos_of_dvd_of_pos dvd (NeZero.pos _)
  have : NeZero (orderOf z) := ⟨pos.ne'⟩
  rw [Sampler.finite rfl dvd]
  refine (expect_le_expect (fun _ _ => min_le_right _ _)).trans
    ((SmallRoots.cost_bound rfl).trans ?_)
  have h : log (orderOf z) ≤ log (((2:ℝ)^d)^5) :=
    Real.log_le_log (by positivity) (by exact_mod_cast small)
  rw [Real.log_pow,Real.log_pow] at h
  have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  push_cast at h
  have nn : 0 ≤ (d:ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left this nn]

private theorem pick {A : Type} [Fintype A] {L : ℕ} [NeZero L] (z : A → Circle)
    (cond : ∀ a, orderOf (z a) = 0 ∨ orderOf (z a) ∣ L)
    (E : Finset A) {s} (size : E.card ≤ s^2) :
    ∃ R, ∃ p : Tickets L R,
      ∑ a ∈ E, degree (z a ^ step p) ≤ E.card * cost s := by
  have ev : ∀ᶠ R in atTop, ∀ a : A,
      𝔼 p : Tickets L R, capped (scale s) (z a ^ step p) ≤ cost s := by
    rw [eventually_all]
    intro a
    unfold cost; push_cast; exact bound _ (cond a) _
  obtain ⟨R,hR⟩ := ev.exists

  have all :
      𝔼 p : Tickets L R, ∑ a ∈ E, capped (scale s) (z a ^ step p) ≤ E.card * (cost s:ℝ) := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun a _ => hR a)).trans (by simp)
  obtain ⟨p,_,ok⟩ := exists_le_of_expect_le univ_nonempty all
  have below := (Nat.mul_le_mul_right _ size).trans_lt (safe s)
  refine ⟨R,p,?_⟩
  have term (a) (ha : a ∈ E) :
      capped (scale s) (z a ^ step p) = degree (z a ^ step p) := by
    have low : capped (scale s) (z a ^ step p) < 4 * 2^(scale s) :=
      (single_le_sum (fun _ _ => by unfold capped; positivity) ha).trans_lt
        (ok.trans_lt (by exact_mod_cast below))
    exact min_eq_right ((min_lt_iff.mp low).resolve_left (lt_irrefl _)).le
  rw [sum_congr rfl term] at ok
  exact_mod_cast ok

private theorem modulus {A : Type} [Fintype A] (z : A → Circle) :
    ∃ L, 0 < L ∧ ∀ a, orderOf (z a) = 0 ∨ orderOf (z a) ∣ L := by
  let f (a) := max 1 (orderOf (z a))
  refine ⟨∏ a, f a, prod_pos (fun a _ => by unfold f; omega), fun a => ?_⟩
  rcases Nat.eq_zero_or_pos (orderOf (z a)) with h|h
  · exact .inl h
  right
  have := dvd_prod_of_mem f (mem_univ a)
  rwa [show f a = orderOf (z a) from max_eq_right h] at this


variable {I : Type} [Fintype I] {u : I → Circle}

open Edges

theorem schedule (inj : Injective u) (E : Edges I) :
    ∃ k, 0 < k ∧ Injective (stretch u k) ∧
      ∃ a : Blend (Fin (E.points.card * cost (Fintype.card I) + 1)),
        E.Kills (stretch u k) a.w consecutive := by
  obtain ⟨L,pos,cond⟩ := modulus (ratio u)
  have : NeZero L := ⟨pos.ne'⟩
  have size : E.points.card ≤ Fintype.card I ^ 2 := by
    simpa [sq] using card_le_univ E.points
  obtain ⟨R,p,h⟩ := pick _ cond _ size
  have commute (b) : ratio (stretch u (step p)) b = ratio u b ^ step p := by
    rw [ratio,ratio,div_pow]; rfl
  have distinct : Injective (stretch u (step p)) := by
    intro i j eq
    by_contra ne
    have sep := separate (div_ne_one.mpr (inj.ne ne)) (cond (i,j)) p
    exact sep ((commute (i,j)).symm.trans (div_eq_one.mpr eq))
  refine ⟨step p,Sampler.pos p, distinct, ?_⟩
  exact window _ _ (E.ratio_ne distinct) _ (by simp_rw [commute]; exact h)


def targetCount (s : ℕ) := 2 * (s-1) * cost s + 1
def commonCount (s : ℕ) := s * (s-1) * cost s + 1

theorem spacing_target (inj : Injective u) (i : I) :
    ∃ k, 0 < k ∧ Injective (stretch u k) ∧
      ∃ a : Blend (Fin (targetCount (Fintype.card I))),
        Selects a.w consecutive (stretch u k) i := by
  have h := schedule inj (Edges.single i)
  rw [single_card] at h
  obtain ⟨k,p,j,a,h⟩ := h
  exact ⟨k,p,j,a,kills_single.mp h⟩

theorem spacing_common (inj : Injective u) :
    ∃ k, 0 < k ∧ Injective (stretch u k) ∧
      ∃ a : Blend (Fin (commonCount (Fintype.card I))),
        ∀ i, Selects a.w consecutive (stretch u k) i := by
  have h := schedule inj (full I)
  rw [full_card] at h
  obtain ⟨k,p,j,a,h⟩ := h
  exact ⟨k,p,j,a,kills_full.mp h⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
