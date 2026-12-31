module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Strike
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid

/-! # Equilibrium on the grid -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe

abbrev Nodes (k : ℕ) := Fin (k+1)

variable {k : ℕ}

def bin (n : ℕ) : ℝ := Nat.centralBinom n / (4:ℝ)^n

def mass (i : Nodes k) : ℝ := bin i * bin (k-i.val)

def point (i : Nodes k) : ℝ := i.val

def pot (k : ℕ) (u t : ℝ) : ℝ :=
  ∑ j : Nodes k, mass j * G |u - point j| t

def value (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j : Nodes k, mass j * J |u - point j|

def R (i j : Nodes k) : ℝ := J |point i - point j|

/-- Full equilibrium statement (lem:infinity-equilibrium). -/
structure Equilibrium (k : ℕ) : Prop where
  pos (i : Nodes k) : 0 < mass i
  sum : ∑ i : Nodes k, mass i = 1
  node (i : Nodes k) : (∑ j, mass j * R i j) = H k
  min (u t : ℝ) : G 0 0 + H k ≤ pot k u t
  eq (u t : ℝ) : G 0 0 + H k = pot k u t ↔ t = 0 ∧ ∃ i : Nodes k, point i = u
  neg {x : Nodes k → ℝ} : ∑ i, x i = 0 → x ≠ 0 → (∑ i, x i * ∑ j, x j * R i j) < 0

lemma mass_eq (i : Nodes k) : mass i = Grid.mass i / (4:ℝ)^k := by
  have e := Grid.add_rev i
  rw [mass, show k - i.val = i.rev.val by omega, bin, bin, div_mul_div_comm,
    ← pow_add, e, Grid.mass, Nat.cast_mul]

lemma pos (i : Nodes k) : 0 < mass i := by
  rw [mass_eq]
  exact div_pos (by exact_mod_cast Grid.mass_pos i) (by positivity)

lemma mass_sum (k) : ∑ i : Nodes k, mass i = 1 := by
  simp_rw [mass_eq, ← Finset.sum_div, ← Nat.cast_sum, Grid.sum_mass]
  push_cast
  exact div_self (by positivity)

lemma pot_zero (k) (u) : pot k u 0 = value k u + G 0 0 := by
  simp only [value, J, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum, one_mul,
    sub_add_cancel, pot]

lemma R_comm (i j : Nodes k) : R i j = R j i := by rw [R, abs_sub_comm]; rfl

lemma R_eq (i j : Nodes k) : R i j = Grid.entry ((i.val : ℤ)-j.val) := by
  rw [Grid.entry, ← Tools.J_nat]
  simp [R, point]

lemma node (i : Nodes k) : value k (point i) = H k := by
  change (∑ j, mass j * R i j) = _
  have e := Grid.equilibrium k (d := i.val) (by omega) (by omega)
  simp_rw [mass_eq, div_mul_eq_mul_div, R_eq, Grid.entry_comm i.val, ← Finset.sum_div]
  rw [← Grid.potential, e, mul_div_cancel_left₀ _ (by positivity)]
  rfl

lemma neg {x : Nodes k → ℝ} (hx : ∑ i, x i = 0) (hn : x ≠ 0) :
    (∑ i, x i * ∑ j, x j * R i j) < 0 := by
  simp_rw [R_eq]
  exact lt_of_not_ge fun h => hn (funext (Grid.rigid x hx h))

open Set

lemma continuous_value (k) : Continuous (value k) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (Tools.continuous.comp_continuous
    (continuous_id'.sub continuous_const).abs (fun _ => mem_Ici.mpr (abs_nonneg _)))

private lemma outside {u} (hu : u ∉ Icc (0:ℝ) k) : H k < value k u := by
  have aux (i : Nodes k) (h : ∀ j : Nodes k, |point i - point j| < |u - point j|) :
      H k < value k u := by
    rw [← node i]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      mul_lt_mul_of_pos_left (Tools.strictMono (mem_Ici.mpr (abs_nonneg _))
        (mem_Ici.mpr (abs_nonneg _)) (h j)) (pos j)
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hu|hu
  · apply aux 0
    intro j
    simp [point]
    exact lt_abs.mpr (Or.inr (by linarith))
  · apply aux (Fin.last k)
    intro j
    have hj : point j ≤ k := by unfold point; exact_mod_cast (show j.val ≤ k by omega)
    rw [show point (Fin.last k) = k from rfl, abs_of_nonneg (sub_nonneg.mpr hj)]
    exact lt_abs.mpr (Or.inl (by linarith))

private lemma slope {x ε : ℝ} (he : 0 < ε) (hx : ε ≤ |x|) :
    J |x-ε| + J |x+ε| < 2 * J |x| := by
  have h (y : ℝ) (hy : ε ≤ y) : J |y-ε| + J |y+ε| < 2 * J |y| := by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    convert Tools.mid (a := y-ε) (b := y+ε) (by linarith) (by linarith) (by linarith) using 1
    rw [show (y-ε+(y+ε))/2 = y by ring]
  rcases le_abs.mp hx with h₁ | h₂
  · exact h x h₁
  · specialize h _ h₂
    rw [show -x-ε = -(x+ε) by ring, show -x+ε = -(x-ε) by ring, abs_neg, abs_neg, abs_neg] at h
    rwa [add_comm]

private lemma min_node {u} (hm : ∀ v, value k u ≤ value k v) :
    ∃ i : Nodes k, point i = u := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Nodes k => |u-point i|)
  use i
  by_contra hn
  let ε := |u-point i|
  have he : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  suffices value k (u-ε) + value k (u+ε) < 2 * value k u by
    linarith [hm (u-ε), hm (u+ε)]
  unfold value
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  rw [← mul_add, mul_left_comm (2:ℝ), sub_right_comm u ε, add_sub_right_comm]
  exact mul_lt_mul_of_pos_left (slope he (hi j)) (pos j)

lemma min_value (k) (u) : H k ≤ value k u := by
  obtain ⟨v,-,hv⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ k by positivity))
    (continuous_value k).continuousOn
  have hm (x) : value k v ≤ value k x := by
    by_cases hx : x ∈ Icc (0:ℝ) k
    · exact hv hx
    · apply le_trans _ (outside hx).le
      rw [← node (0 : Nodes k)]
      exact hv (by simp [point])
  obtain ⟨i,rfl⟩ := min_node hm
  rw [← node i]
  exact hm u

private lemma nonzero_frequency (k) (u) {t} (ht : t ≠ 0) :
    G 0 0 + H k < pot k u t := by
  apply lt_of_le_of_lt (b := pot k u 0)
  · rw [pot_zero, add_comm]; gcongr; exact min_value _ _
  · exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      mul_lt_mul_of_pos_left (Tools.min_t (abs_nonneg _) ht) (pos j)

lemma equilibrium (k) : Equilibrium k where
  pos := pos
  sum := mass_sum k
  node := node
  min u t := by
    obtain rfl | ht := eq_or_ne t 0
    · rw [pot_zero, add_comm]; gcongr; exact min_value _ _
    · exact (nonzero_frequency k u ht).le
  eq u t := by
    constructor
    · intro h
      obtain rfl | ht := eq_or_ne t 0
      · rw [pot_zero] at h
        exact ⟨rfl, min_node (fun v => by linarith [min_value k v])⟩
      · exact (h.not_lt (nonzero_frequency k u ht)).elim
    · rintro ⟨rfl,i,rfl⟩
      rw [pot_zero, node, add_comm]
  neg := neg

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
