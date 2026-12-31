module

import Mathlib.Tactic.LinearCombination

public import OAI.Geometry.Langlands.Frame
public import OAI.NumberTheory.Langlands.ConeLine

/-!
# A frame comparison via greedy sums

The geometric gap for the smooth argument. Work with the **negative** points
of the shifted readings, active registers only.

Final readings: support bound by a frame of independent omissions. A greedy sum
has little energy.

Initial readings: cross-pairings with a frame of constraints. A single constraint
and a group of line-frame constraints. Positive pairings witness that all omissions
lie in a smaller common subspace. Any sum has more energy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open Geometry.Langlands

variable {X : Type} [MetricSpace X] [Zero X]
variable {ι : Type}

def pile (x : ι → X) (l : List ι) : X := l.foldr (fun i v => coneAdd (x i) v) 0

lemma pile_nil (x : ι → X) : pile x [] = 0 := rfl

lemma pile_cons (x : ι → X) (i : ι) (l : List ι) :
    pile x (i::l) = coneAdd (x i) (pile x l) := rfl

variable [CAT0Cone X]

lemma pile_pair {x : ι → X} {z : X} {b : ℝ} (h : ∀ i, b ≤ pairing z (x i)) (l : List ι) :
    l.length * b ≤ pairing z (pile x l) := by
  induction l with
  | nil => simp [pile]
  | cons i l ih =>
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul]
      refine (add_le_add (h i) ih).trans ?_
      rw [pairing_comm z, pairing_comm z, pairing_comm z]
      exact pairing_coneAdd_ge ..

/-- Negative and positive points parallel to a signed full line. -/
structure Sides (x y : ι → X) (f n : X) (b : ℝ) : Prop where
  opp : ConeOpposite f n
  para (i) : ConeParallel f n (x i)
  pair (i) : pairing n (x i) = b
  add (i) : y i = coneAdd (x i) f

lemma Sides.pile_norm {x y : ι → X} {f n : X} {b : ℝ} (s : Sides x y f n b) (l : List ι) :
    dist (pile x l) 0 ^ 2 =
      dist (pile y l) 0 ^ 2 + (l.length : ℝ)^2 * (2*b - pairing f f) := by
  suffices ConeParallel f n (pile x l) ∧ pairing (pile x l) f = -(l.length * b) ∧
    pile y l = coneAdd (pile x l) (coneLine f n l.length) by
    rw [this.2.2, ← pairing_self, ← pairing_self, this.1.pairing_add_line_add this.1, this.2.1]
    ring
  induction l with
  | nil =>
    refine ⟨⟨s.opp, by simp [pile]⟩, ?_⟩
    simp [pile]
  | cons i l ih =>
    rw [pile_cons, pile_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm _ 1]
    refine ⟨(s.para i).add ih.1, ?_, ?_⟩
    · rw [(s.para i).pairing_add ih.1, ih.2.1, (s.para i).symm.pairing_right,
        pairing_comm, s.pair]
      ring
    · rw [← (s.para i).redistribute ih.1, coneLine_one, ← ih.2.2, ← s.add]

lemma greedy [Fintype ι] [Nonempty ι] {x : ι → X} {z : X}
    (h : FrameSupport x z) {a b : ℝ} (ha : 0 ≤ a)
    (cost : ∀ l : List ι, l.length * b ≤ a * dist (pile x l) 0) :
    b ≤ a * (dist z 0 / Fintype.card ι) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let r := dist z 0 / Fintype.card ι
  have hr : 0 ≤ r := by unfold r; positivity
  have step (w) : ∃ i, pairing (x i) w ≤ r * dist w 0 := by
    by_contra! gt
    apply not_lt_of_ge ((h w).trans ((neg_le_abs _).trans (abs_pairing_le ..)))
    convert Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => gt i) using 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    unfold r
    field_simp
  by_contra! bad
  let c := (b - a*r) / (a+1)
  have hc : 0 < c := div_pos (sub_pos.mpr bad) (by positivity)
  let d := r+c
  have hd : 0 ≤ d := by unfold d; positivity
  have e : b - a*d = c := by
    unfold d c
    field_simp
    ring
  obtain ⟨K, hK, B⟩ : ∃ K ≥ (0:ℝ), ∀ i, dist (x i) 0 ^ 2 ≤ 2*c*K := by
    obtain ⟨k, hk⟩ := (Set.finite_range (fun i => dist (x i) 0 ^ 2)).bddAbove
    refine ⟨max k 0 / (2*c), by positivity, fun i => ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    exact (hk (Set.mem_range_self i)).trans (le_max_left ..)
  have claim (n : ℕ) : ∃ l, l.length = n ∧ dist (pile x l) 0 ≤ n*d+K := by
    induction n with
    | zero => exact ⟨[], rfl, by simpa [pile_nil]⟩
    | succ n ih =>
      obtain ⟨l, len, low⟩ := ih
      obtain ⟨i, hi⟩ := step (pile x l)
      refine ⟨i::l, by simp [len], le_of_sq_le_sq ?_ (by positivity)⟩
      rw [pile_cons, ← pairing_self, pairing_coneAdd_self, pairing_self, pairing_self, Nat.cast_succ]
      have rdef : d-r = c := by unfold d; ring
      have ne : 0 ≤ c*(n*d) := by positivity
      linear_combination B i + (pow_le_pow_left₀ dist_nonneg low 2) + 2*hi + 2*r*low -
        2*(n*d+K)*rdef + 2*ne + sq_nonneg d
  obtain ⟨n, hn⟩ := exists_nat_gt (a*K/c)
  obtain ⟨l, rfl, low⟩ := claim n
  rw [div_lt_iff₀ hc, ← e] at hn
  apply not_lt_of_ge _ hn
  linear_combination cost l + a*low

/-- The two endpoint frames force initial hole dimension at least final dimension. -/
theorem gap [Fintype ι] [Nonempty ι] {x x' y y' : ι → X} {f n : X} {b : ℝ}
    (before : Sides x y f n b) (after : Sides x' y' f n b)
    (move : ∀ l, dist (pile y l) 0 ≤ dist (pile y' l) 0)
    {κ : Type} [Fintype κ] {a : κ → X} {j w hole z : X}
    (cross : ∀ i m, 0 ≤ pairing (a i) (x m))
    (guard : ∀ m, 0 ≤ pairing w (x m))
    (init : FrameSupport a j)
    (budget : coneAdd w (coneAdd n hole) = j)
    (term : FrameSupport x' z)
    (final : dist z 0 ^ 2 = Fintype.card ι * b) :
    Fintype.card ι * b ≤ dist hole 0 ^ 2 := by
  have cost (l : List ι) : l.length * b ≤ dist hole 0 * dist (pile x' l) 0 := by
    have eq : dist (pile x l) 0 ≤ dist (pile x' l) 0 := by
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg, before.pile_norm, after.pile_norm]
      exact add_le_add (pow_le_pow_left₀ dist_nonneg (move l) 2) le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left eq dist_nonneg)
    let v := pile x l
    have hw : 0 ≤ pairing w v := by simpa using pile_pair guard l
    have hj : 0 ≤ - pairing j v :=
      le_trans (Finset.sum_nonneg fun i _ => by simpa using pile_pair (cross i) l) (init v)
    rw [← budget] at hj
    have hn : l.length * b ≤ pairing n v := pile_pair (fun m => (before.pair m).ge) l
    change _ ≤ _ * dist v 0
    linear_combination hj + hw + hn + pairing_coneAdd_ge w (coneAdd n hole) v +
      pairing_coneAdd_ge n hole v + (abs_le.mp (abs_pairing_le hole v)).1
  have e := greedy term dist_nonneg cost
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast Fintype.card_pos),
    mul_comm b, ← final] at e
  linear_combination 2*e + sq_nonneg (dist hole 0 - dist z 0) - final

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
