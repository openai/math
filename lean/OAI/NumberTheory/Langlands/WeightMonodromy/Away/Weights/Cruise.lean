module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.API
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Walking with a fee budget and a speed witness

Specialization of the rank motion theorem at polynomial parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open RankMotion

namespace Cruise

variable {G : Type} [AddCommGroup G]

/-- Additive witnesses for group elements carrying a real speed and paid at
certain nonnegative integer fee. -/
structure Ledger (G : Type) [AddCommGroup G] where
  has : G → ℕ → ℝ → Prop
  zero : has 0 0 0
  neg : ∀ {g n x}, has g n x → has (-g) n (-x)
  add : ∀ {g n x h m y}, has g n x → has h m y → has (g + h) (n + m) (x + y)

def R (k : ℕ) : ℕ := k ^ 10
def M (k : ℕ) : ℕ := k ^ 7

variable (w : Ledger G)

/-- Speed near x after dividing by R. -/
def Near (k : ℕ) (g : G) (x : ℝ) : Prop :=
  ∃ m ≤ M k + R k, ∃ y, w.has g m y ∧ |y / R k - x| ≤ 2 / k

def permits (k : ℕ) : Set G :=
  {g | ∃ x, w.has g 1 x ∧ |x| ≤ k}

theorem permits_neg {k : ℕ} (g : G) : g ∈ permits w k → -g ∈ permits w k :=
  fun ⟨_, h, h'⟩ => ⟨_, w.neg h, by simpa using h'⟩

lemma Ledger.sum {n : ℕ} (f : Fin n → G) (x : Fin n → ℝ)
    (h : ∀ i, w.has (f i) 1 (x i)) :
    w.has (∑ i, f i) n (∑ i, x i) := by
  induction n with
  | zero => simpa using w.zero
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have e := w.add (h 0) (ih _ _ (fun i => h i.succ))
    rwa [Nat.add_comm 1 n] at e

variable {k : ℕ} {g : G}

lemma price_short (hk : 1 ≤ k)
    (hs : Short (M k) (permits w k) g) :
    ∃ m ≤ M k, ∃ y, w.has g m y ∧ |y| ≤ (k : ℝ) ^ 9 := by
  obtain ⟨m, f, hm, h, rfl⟩ := hs
  choose x hx hr using h
  refine ⟨m, hm, _, w.sum _ x hx, (Finset.abs_sum_le_sum_abs ..).trans ?_⟩
  calc
    _ ≤ m * (k : ℝ) := by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hr i
    _ ≤ (k : ℝ) ^ 7 * k := by
      gcongr
      exact_mod_cast hm
    _ ≤ (k : ℝ) ^ 9 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by exact_mod_cast hk) (by decide)

lemma near_bound (hk : 1 ≤ k)
    (x y : ℝ) (h : |y - R k * x| ≤ 2 * (k : ℝ) ^ 9) :
    |y / R k - x| ≤ 2 / k := by
  have hp : (0 : ℝ) < k := by positivity
  have hr : (0 : ℝ) < R k := by unfold R; positivity
  rw [div_sub' hr.ne', abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine h.trans (le_of_eq ?_)
  simp only [R, Nat.cast_pow]
  field_simp

lemma near_short (hk : 1 ≤ k) (hs : Short (M k) (permits w k) g) :
    Near w k g 0 := by
  obtain ⟨m, h, y, e, r⟩ := price_short w hk hs
  refine ⟨m, h.trans (Nat.le_add_right ..), y, e, near_bound hk _ _ ?_⟩
  rw [mul_zero, sub_zero]
  linarith [abs_nonneg y]

lemma near_terminal (hk : 1 ≤ k) {J : Type} [Fintype J] (p : J → ℝ)
    (f : J → G) (z : J → ℝ) (h : ∀ j, p j ≠ 0 → w.has (f j) 1 (z j))
    (ht : Terminal (M k) (R k) (permits w k) p f (fun j (_ : Unit) => z j)
      ((k : ℝ) ^ 9) g) :
    Near w k g (∑ j, p j * z j) := by
  obtain ⟨_, a, hs, ha, rfl, ht⟩ := ht
  obtain ⟨m, hm, y, e, r⟩ := price_short w hk hs
  refine ⟨_, Nat.add_le_add_right hm _, _,
    w.add e (w.sum _ _ (fun i => h _ (ha i))), near_bound hk _ _ ?_⟩
  rw [add_sub_assoc, two_mul]
  exact (abs_add_le ..).trans (add_le_add r (ht ()))

def noise (b : ℝ) : ℝ := 7 * b + 22 * (b + 3) ^ 2 + (11 * (b + 3) ^ 2 + 8 * b)

lemma loss_le {ε b : ℝ} (hk : 1 ≤ k) (he : ε ≤ ((k : ℝ) ^ 16)⁻¹) :
    loss ε b (((k : ℝ) ^ 6)⁻¹) ((k : ℝ)⁻¹) (k ^ 5) (R k) ≤ noise b / k := by
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he' : ε ≤ ((k : ℝ) ^ 6)⁻¹ := by
    refine he.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr ?_)
    exact pow_le_pow_right₀ hp (by decide)
  have he'' : ε ≤ (k : ℝ)⁻¹ := by
    refine he'.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr ?_)
    exact le_self_pow₀ hp (by decide)
  simp only [loss, R, Nat.cast_pow, noise]
  rw [add_div, add_div]
  apply add_le_add
  · apply add_le_add
    · apply le_of_eq
      field_simp
      ring
    · rw [div_eq_mul_inv]
      gcongr
  · calc
      _ ≤ (k : ℝ) ^ 10 / (k : ℝ) ^ 5 *
          (11 * (b + 3) ^ 2 * ((k : ℝ) ^ 6)⁻¹ + 8 * ((k : ℝ) ^ 6)⁻¹ * b) := by gcongr
      _ = _ := by field_simp

variable {L I : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I]

/-- A starting law reusable for motion with any allowed graph and kicks.
Per-site payments may depend on graph edge. -/
structure Start (ledger : I → Ledger G) (k : ℕ) (v : I → L) (μ : FinLaw (I → G)) : Prop where
  baseline : ∀ s ∈ μ.support, ∀ i, Near (ledger i) k (s i) 0
  fire {J : Type} [Fintype J] {p : I → J → ℝ} {ε b : ℝ}
      (he : ε ≤ ((k : ℝ) ^ 16)⁻¹) (hg : Graph ε b v p)
      (kick : J → G) (z : I → J → ℝ)
      (hz : ∀ i j, p i j ≠ 0 → (ledger i).has (kick j) 1 (z i j) ∧ |z i j| ≤ k) :
    ∃ (ν : FinLaw (I → G)) (η : ℝ), η ≤ noise b / k ∧ Close η v μ ν ∧
      ∀ s ∈ ν.support, ∀ i, Near (ledger i) k (s i) (∑ j, p i j * z i j)

theorem exists_start (walk : WalkTheorem) [Finite G]
    (ledger : I → Ledger G) (hk : 2 < k)
    (hc : (k : ℝ) * Nat.card G ≤ (2 : ℝ) ^ k) (v : I → L) :
    ∃ μ, Start ledger k v μ := by
  have hp : (2 : ℝ) < k := by exact_mod_cast hk
  have hk1 : 1 ≤ k := by omega
  have small : (k : ℝ)⁻¹ < 1 / 2 := by rw [← one_div]; gcongr
  have grid : (2 : ℝ) * (k ^ 5 : ℕ) * ((k : ℝ) ^ 6)⁻¹ ≤ 1 := by
    rw [Nat.cast_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul, pow_succ' _ 5]
    gcongr
  have room : Nat.card G ≤ (k : ℝ)⁻¹ * (1 + ((k : ℝ) ^ 6)⁻¹) ^ M k := by
    rw [le_inv_mul_iff₀ (by positivity)]
    refine hc.trans ?_
    rw [M, pow_succ _ 6, pow_mul]
    refine pow_le_pow_left₀ (by positivity)
      (le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 ≤ ((k : ℝ) ^ 6)⁻¹ by positivity]) _)) _
    rw [Nat.cast_pow, mul_inv_cancel₀ (by positivity)]
    norm_num
  obtain ⟨μ, h⟩ := walk v (fun i => permits (ledger i) k)
    (fun i => permits_neg (ledger i)) _ _ _ _ (R k)
    (show 0 < ((k : ℝ) ^ 6)⁻¹ by positivity) (by positivity) small (by positivity) grid room
  refine ⟨μ, fun s hs i => near_short _ hk1 (h.short s hs i), ?_⟩
  intro J _ p ε b he hg kick z hz
  obtain ⟨ν, cl, term⟩ := h.walk hg kick (fun i j h => ⟨_, hz i j h⟩)
    (fun i j (_ : Unit) => z i j)
    (show 0 < (k : ℝ) ^ 9 by positivity)
    (by
      intro i
      rw [Fintype.sum_unique, R, Nat.cast_pow]
      have hz' (j) : p i j * (z i j) ^ 2 ≤ p i j * (k : ℝ) ^ 2 := by
        by_cases h : p i j = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr ((hz i j h).2.trans (le_abs_self _))) (hg.prob i j).1
      have s := Finset.sum_le_sum (s := Finset.univ) fun j _ => hz' j
      rw [← Finset.sum_mul, hg.sum, one_mul] at s
      refine (mul_le_mul_of_nonneg_left s (pow_nonneg (Nat.cast_nonneg k) 10)).trans ?_
      rw [le_inv_mul_iff₀ (by positivity), ← pow_add, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by decide))
  exact ⟨ν, _, loss_le hk1 he, cl, fun s hs i =>
    near_terminal _ hk1 _ _ _ (fun j hp => (hz i j hp).1) (term s hs i)⟩

end Cruise
end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
