module

public import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Cyclic CAT(0)-cone sum with an energy certificate

We need explicit hull expressions imitating the sum (scaled barycenter),
notably so their energies can be tested by positive primitive ranks.
Use weighted cycles: update by `coneAdd`, visiting all inputs in turn,
cycle weights proportional to 1,2,... . Superadditivity gives one side
of the pairing test exactly. If the aggregate pairing passes an energy
bound in Young form, then the expression itself has at most this energy
plus an O(1/n) discretization error. No completeness or minimization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

variable {ι X : Type*} [MetricSpace X] [Zero X]

namespace Cycle

/-- Add `x i` from the tail of the list first. -/
def append (x : ι → X) (u : X) (l : List ι) : X :=
  l.foldr (fun i v => coneAdd v (x i)) u

variable [CAT0Cone X]

private theorem append_dist (x y : ι → X) (u v : X) (l : List ι) :
    dist (append x u l) (append y v l) ≤ dist u v + (l.map fun i => dist (x i) (y i)).sum := by
  induction l with
  | nil => simp [append]
  | cons i l ih =>
    refine (dist_coneAdd_le (append x u l) (x i) (append y v l) (y i)).trans ?_
    rw [List.map_cons, List.sum_cons, add_comm (dist (x i) _), ← add_assoc]
    gcongr

private theorem append_zero (u : X) (l : List ι) :
    append (fun _ => (0:X)) u l = u := by
  induction l <;> simp_all [append]

private theorem append_pair (x : ι → X) (u z : X) (l : List ι) :
    pairing u z + (l.map fun i => pairing (x i) z).sum ≤ pairing (append x u l) z := by
  induction l with
  | nil => simp [append]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, add_comm (pairing (x i) _), ← add_assoc]
    exact (add_le_add_left ih _).trans (pairing_coneAdd_ge (append x u l) (x i) z)

private theorem append_energy (x : ι → X) (u : X) (l : List ι) :
    dist (append x u l) 0 ^ 2 ≤ dist u 0 ^ 2 + (l.map fun i => dist (x i) 0).sum ^ 2 +
      2 * (l.map fun i => pairing (x i) u).sum := by
  induction l with
  | nil => simp [append]
  | cons i l ih =>
    have h := append_dist x (fun _ => 0) u u l
    rw [append_zero, dist_self, zero_add] at h
    have hp := (abs_le.mp (abs_pairing_sub_le (append x u l) u (x i))).2.trans
      (mul_le_mul_of_nonneg_right h dist_nonneg)
    rw [pairing_comm u] at hp
    change dist (coneAdd (append x u l) (x i)) 0 ^ 2 ≤ _
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ← pairing_self, pairing_coneAdd_self, pairing_self, pairing_self]
    linear_combination ih + 2 * hp

end Cycle

namespace Cycle

def old (n : ℕ) : ℝ := n / (n+2 : ℝ)

def fresh (n : ℕ) : ℝ := 2 / (n+2 : ℝ)

theorem old_nonneg (n : ℕ) : 0 ≤ old n := by unfold old; positivity

theorem fresh_nonneg (n : ℕ) : 0 ≤ fresh n := by unfold fresh; positivity

theorem weights (n : ℕ) : old n + fresh n = 1 := by
  rw [old, fresh, ← add_div, div_self (by positivity)]

end Cycle

open Cycle

variable [Fintype ι]

/-- A finite expression imitating the sum of the inputs. -/
def cycle (x : ι → X) : ℕ → X
  | 0 => 0
  | n+1 => append (fun i => dilate (fresh n) (x i)) (dilate (old n) (cycle x n))
      Finset.univ.toList

variable [CAT0Cone X]

theorem cycle_dist (x y : ι → X) (n : ℕ) :
    dist (cycle x n) (cycle y n) ≤ ∑ i, dist (x i) (y i) := by
  induction n with
  | zero => rw [cycle, cycle, dist_self]; exact Finset.sum_nonneg fun _ _ => dist_nonneg
  | succ n ih =>
    rw [cycle, cycle]
    refine (append_dist ..).trans ?_
    simp only [Finset.sum_map_toList, dist_dilate _ _ (old_nonneg n),
      dist_dilate _ _ (fresh_nonneg n), ← Finset.mul_sum]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih (old_nonneg n)) _).trans ?_
    rw [← add_mul, weights, one_mul]

theorem cycle_bound (x : ι → X) (n : ℕ) :
    dist (cycle x n) 0 ≤ ∑ i, dist (x i) 0 := by
  have h : cycle (fun _ : ι => (0:X)) n = 0 := by
    induction n <;> simp_all only [cycle, dilate_zero, append_zero]
  simpa only [h] using cycle_dist x (fun _ => 0) n

theorem cycle_pair (x : ι → X) (z : X) {n : ℕ} (hn : 0 < n) :
    ∑ i, pairing (x i) z ≤ pairing (cycle x n) z := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    rw [cycle]
    refine le_trans ?_ (append_pair ..)
    simp only [Finset.sum_map_toList, pairing_dilate _ _ (old_nonneg n),
      pairing_dilate _ _ (fresh_nonneg n), ← Finset.mul_sum]
    have h : old n * ∑ i, pairing (x i) z ≤ old n * pairing (cycle x n) z := by
      cases n
      · simp [old]
      · exact mul_le_mul_of_nonneg_left (ih (by omega)) (old_nonneg _)
    refine le_trans ?_ (add_le_add_left h _)
    rw [← add_mul, weights, one_mul]

/-- Sufficient that the energy bound is tested in the one-norm ball. -/
theorem cycle_energy (x : ι → X) (n : ℕ) (D : ℝ)
    (young : ∀ z, dist z 0 ≤ ∑ i, dist (x i) 0 →
      2 * ∑ i, pairing (x i) z ≤ dist z 0 ^ 2 + D) :
    dist (cycle x n) 0 ^ 2 ≤ D + 4 / (n+1 : ℝ) * (∑ i, dist (x i) 0) ^ 2 := by
  have hD : 0 ≤ D := by simpa using young 0 (cycle_bound x 0)
  induction n with
  | zero =>
    rw [cycle, dist_self, zero_pow (by decide : 2 ≠ 0)]
    positivity
  | succ n ih =>
    rw [cycle]
    refine (append_energy ..).trans ?_
    simp only [Finset.sum_map_toList, dist_dilate_zero _ (old_nonneg n),
      dist_dilate_zero _ (fresh_nonneg n), pairing_dilate _ _ (fresh_nonneg n),
      pairing_dilate_right _ _ (old_nonneg n), ← Finset.mul_sum]
    have fee : fresh n ^ 2 + old n * (4 / (n + 1 : ℝ)) ≤ 4 / (↑(n+1) + 1 : ℝ) := by
      push_cast
      rw [add_assoc, show (1:ℝ)+1=2 by norm_num]
      unfold fresh old
      field_simp
      linarith
    have ha := old_nonneg n
    have hb := fresh_nonneg n
    linear_combination
      old n * ih +
      old n * fresh n * young _ (cycle_bound x n) +
      fresh n ^ 2 * hD +
      (∑ i, dist (x i) 0) ^ 2 * fee +
      (old n * dist (cycle x n) 0 ^ 2 + (1 + fresh n) * D) * weights n



/-- An arbitrarily near optimal supporting vector exists. -/
theorem exists_support (x : ι → X) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ∑ i, pairing (x i) v ≤ M * dist v 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, dist c 0 ≤ M + ε ∧ ∀ v, ∑ i, pairing (x i) v ≤ pairing c v := by
  let B := ∑ i, dist (x i) 0
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * B^2 / ε^2)
  have np : 0 < n := by
    have : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  refine ⟨cycle x n, ?_, fun _ => cycle_pair x _ np⟩
  apply le_of_sq_le_sq _ (by positivity)
  refine (cycle_energy x n (M^2) (fun v _ => ?_)).trans ?_
  · linarith [h v, sq_nonneg (dist v 0 - M)]
  have le : 4 / (n+1:ℝ) * B^2 ≤ ε^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity),← div_le_iff₀ (by positivity)]
    linarith
  exact le_trans (add_le_add_right le _) (by nlinarith)

open Real

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ]

/-- Error in the prefix-vs-joint test. -/
def jointErr (δ L J : ℝ) : ℝ :=
  √(δ * (2 + 6*L + 8*δ)) * J + δ * (1 + L + 2*δ)

/-- At approximate equality of low-vs-high support bounds, the
postgrading joint signal pairs at most a small amount with the prefix.
That is the CAT(0) obstruction used by the pole argument. -/
theorem joint_test
    (x : ι → X) (y : κ → X) (z : ρ → X)
    (G : X → X) (norm : ∀ a, dist (G a) 0 = dist a 0)
    (pair : ∀ a b, pairing a b ≤ pairing (G a) (G b))
    (L J : X) {δ : ℝ} (hδ : 0 < δ)
    (low : ∀ v, (∑ i, pairing (x i) v) + pairing L v ≤ δ * dist v 0)
    (high : ∀ v, (∑ i, pairing (G (y i)) v) + pairing L v ≤ δ * dist v 0)
    (joint : ∀ v, (∑ i, pairing (G (z i)) v) ≤ pairing J v + δ * dist v 0)
    (cross : dist L 0 ^ 2 - δ ≤ ∑ i, ∑ j, pairing (x j) (y i))
    {loss : ℝ} (signal : -loss - δ ≤ ∑ i, ∑ j, pairing (x j) (z i)) :
    pairing L J ≤ loss + jointErr δ (dist L 0) (dist J 0) := by
  obtain ⟨c,cn,cp⟩ := exists_support x (M := dist L 0 + δ) (by positivity)
    (fun v => by linarith [low v, (abs_le.mp (abs_pairing_le L v)).1]) hδ
  have gn : dist (G c) 0 ≤ dist L 0 + 2*δ := by rw [norm]; linarith
  have push v : (∑ j, pairing (x j) v) ≤ pairing (G v) (G c) := by
    rw [pairing_comm]
    exact (cp v).trans (pair ..)
  have oppose : dist (coneAdd L (G c)) 0 ≤ √(δ * (2 + 6 * dist L 0 + 8*δ)) := by
    have sx := cross.trans (Finset.sum_le_sum fun _ _ => push _)
    apply le_sqrt_of_sq_le
    rw [← pairing_self,pairing_coneAdd_self,pairing_self,pairing_self]
    linear_combination
      pow_le_pow_left₀ dist_nonneg gn 2 +
      2 * high (G c) +
      2 * sx +
      2 * δ * gn
  have sz := (signal.trans (Finset.sum_le_sum fun _ _ => push _)).trans (joint (G c))
  rw [pairing_comm] at sz
  have add := ((pairing_coneAdd_ge L (G c) J).trans (abs_le.mp (abs_pairing_le _ _)).2).trans
    (mul_le_mul_of_nonneg_right oppose dist_nonneg)
  unfold jointErr
  linear_combination sz + add + δ * gn

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
