module

public import OAI.NumberTheory.ShaAV.MX.Setup
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.Taylor.Index

/-!
# Template and packet sizes

We choose the explicit sizes as functions of the dynamic data, grid
level, and precision index. A few coarse bounds are included here.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.DynData

open OAI.NumberTheory.ShaFiniteness Filter

variable {X : AV} (A : DynData X)

/-- Template size parameter. -/
@[no_expose] def T (l : ℕ) : ℕ :=
  ⌈if 2 ^ l = A.u.D then A.u.P ^ (200 * Param.A) else A.u.L ^ 100⌉₊

/-- Downstairs degree per unit packet scale (reference target). -/
def rate (l : ℕ) : ℝ :=
  if 2 ^ l = A.u.D then 1 / A.u.P ^ (2000 * Param.A) else 20 * A.u.dim

/-- Multiplicity. -/
@[no_expose] def t (l j : ℕ) : ℕ := ⌊j * A.rate l / A.T l⌋₊

/-- Downstairs degree. -/
def J (l j : ℕ) : ℕ := (A.T l - 1) * A.t l j

/-- Packet threshold parameter. -/
def H (l j : ℕ) : ℕ := (A.T l - 2) * A.t l j

section
variable [NNData]

/-- Maximum packet weight. -/
def N (l j : ℕ) : ℕ := X.e * A.H l j - 1

abbrev idx (l j : ℕ) := Taylor.idx X.wt (A.N l j)

abbrev Slot (l j : ℕ) := A.u.Grid (2^l) × A.idx l j

end

/-- Rank-comparison defect at this template size. -/
def defect (l : ℕ) : ℝ :=
  if 2 ^ l = A.u.D then 1 / A.u.P ^ (190 * Param.A) else 1 / A.u.L ^ 90

lemma level_bound {l : ℕ} (hl : 2^l ∣ A.u.D) : (l : ℝ) ≤ A.u.L ^ (1.01 : ℝ) := by
  money only [Nat.le_of_dvd A.u.D_pos hl]

lemma T_coarse {l : ℕ} (hl : 2^l ≠ A.u.D) :
    A.u.L ^ 100 ≤ A.T l ∧ (A.T l : ℝ) ≤ 2 * A.u.L ^ 100 := by
  rw [T, if_neg hl]
  money

lemma T_full {l : ℕ} (hl : 2^l = A.u.D) :
    A.u.P ^ (200 * Param.A) ≤ A.T l ∧ (A.T l : ℝ) ≤ 2 * A.u.P ^ (200 * Param.A) := by
  rw [T, if_pos hl]
  money

@[money_add T]
lemma T_bounds (l : ℕ) : A.u.L ^ 100 ≤ A.T l := by
  by_cases h : 2^l = A.u.D
  · money only [A.T_full h]
  · exact (A.T_coarse h).1

lemma T_pos (l : ℕ) : 0 < A.T l := by money

lemma rate_coarse {l : ℕ} (hl : 2^l ≠ A.u.D) : A.rate l = 20 * A.u.dim := if_neg hl

lemma rate_full {l : ℕ} (hl : 2^l = A.u.D) :
    A.rate l = 1 / A.u.P ^ (2000 * Param.A) := if_pos hl

@[money_add rate]
lemma rate_bounds (l : ℕ) : 0 < A.rate l ∧ A.rate l ≤ 20 * A.u.dim := by
  unfold rate
  split <;> money only

lemma rate_pos (l : ℕ) : 0 < A.rate l := (A.rate_bounds l).1

lemma defect_coarse {l : ℕ} (hl : 2^l ≠ A.u.D) :
    A.defect l = 1 / A.u.L ^ 90 := if_neg hl

lemma defect_full {l : ℕ} (hl : 2^l = A.u.D) :
    A.defect l = 1 / A.u.P ^ (190 * Param.A) := if_pos hl

@[money_add defect]
lemma defect_bounds (l : ℕ) :
    A.u.L / A.T l ≤ A.defect l ∧ A.defect l ≤ 1 / A.u.L ^ 90 := by
  by_cases h : 2^l = A.u.D
  · money only [A.defect_full h, A.T_full h]
  · money only [A.defect_coarse h]

lemma defect_pos (l : ℕ) : 0 < A.defect l := by money

lemma tendsto_t (l : ℕ) : Tendsto (A.t l) atTop atTop :=
  tendsto_nat_floor_atTop.comp <| (tendsto_natCast_atTop_atTop.atTop_mul_const
    (A.rate_pos l)).atTop_div_const (Nat.cast_pos.mpr <| A.T_pos l)

@[money_add t]
lemma t_all (l j : ℕ) :
    j * A.rate l / A.T l ≤ (A.t l j : ℝ) + 1 ∧
    (A.t l j : ℝ) ≤ j * A.rate l / A.T l := by
  unfold t
  money

lemma t_bounds (l : ℕ) : ∀ᶠ j in atTop,
    j * A.rate l / (2 * A.T l) ≤ A.t l j ∧
    (A.t l j : ℝ) ≤ j * A.rate l / A.T l := by
  filter_upwards [(A.tendsto_t l).eventually (eventually_ge_atTop 10)] with j hj
  exact ⟨by money, (A.t_all l j).2⟩

lemma H_le (l j : ℕ) : A.H l j ≤ A.J l j :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by decide) _)

@[money_add J]
lemma J_le (l j : ℕ) : (A.J l j : ℝ) ≤ j * A.rate l := by
  unfold J
  money

lemma dF_lt : A.u.dF < A.u.D := by money

lemma H_ge (l : ℕ) : ∀ᶠ j in atTop,
    0.7 * (j * A.rate l) ≤ (A.H l j : ℝ) := by
  filter_upwards [(A.tendsto_t l).eventually (eventually_ge_atTop 10)] with j hj
  have haux (a b : ℕ) (x : ℝ) (ha : 100 ≤ a) (hb : 10 ≤ b)
      (h : x / a ≤ b + 1) : 0.7 * x ≤ ((a-2:ℕ) * b : ℕ) := by
    rw [div_le_iff₀ (by money only [ha])] at h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    have ha' : (100 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (10 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith only [h, ha', hb']
  exact haux _ _ _ (by money) hj (A.t_all l j).1

lemma J_bounds (l : ℕ) : ∀ᶠ j in atTop,
    j * A.rate l / 2 ≤ A.J l j ∧ (A.J l j : ℝ) ≤ j * A.rate l := by
  filter_upwards [A.H_ge l] with j hj
  exact ⟨le_trans (by money only [hj]) (Nat.cast_le.mpr <| A.H_le l j), A.J_le l j⟩

lemma tendsto_H (l : ℕ) : Tendsto (A.H l) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by money)) (A.tendsto_t l)

lemma tendsto_J (l : ℕ) : Tendsto (A.J l) atTop atTop :=
  tendsto_atTop_mono (A.H_le l) (A.tendsto_H l)

variable [NNData]

lemma N_le (l j : ℕ) : A.N l j ≤ X.e * A.J l j :=
  le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left _ (A.H_le l j))

lemma N_bounds (l : ℕ) : ∀ᶠ j in atTop,
    (X.e : ℝ) * j * A.rate l / 2 ≤ A.N l j ∧
    (A.N l j : ℝ) ≤ (X.e : ℝ) * j * A.rate l := by
  filter_upwards [A.H_ge l, (A.tendsto_H l).eventually (eventually_ge_atTop 10)]
    with j hj hj'
  constructor
  · unfold N
    money only [hj, hj', X.e_pos]
  · money only [A.N_le l j]

end SAV.MX.DynData
