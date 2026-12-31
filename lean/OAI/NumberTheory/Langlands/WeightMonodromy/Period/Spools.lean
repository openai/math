module

public import OAI.NumberTheory.Langlands.GradeSeq
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ClockDial

/-!
# Primary window setup

A `Spool` determines the widths used for the graded geometry. The same
unit can be tested at many different multiples. Here we give also the
three spools for the primary windows, all with multiplier one; and the
divisibility used in grading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Filter

/-- Micro widths: constant multiplier times a width unit at each tick. -/
def wu (u : ℕ → PosReal) (L : PosReal) (i : ℕ) : PosReal :=
  L * u i

theorem wu_one (u : ℕ → PosReal) : wu u 1 = u := by
  funext; exact one_mul _

/-- Combination of unit and multiplier. -/
structure Spool where
  u : ℕ → PosReal
  L : PosReal

abbrev Spool.width (s : Spool) : ℕ → PosReal := wu s.u s.L

/-- Trim at given denominators. -/
def narrower (W : ℕ → PosReal) (d : ℕ → ℕ) (hd : ∀ i, 0 < d i)
    (i : ℕ) : PosReal :=
  ⟨(W i : ℝ) / d i, div_pos (W i).2 (Nat.cast_pos.mpr (hd i))⟩

namespace Run

variable (r : Run) (W : ℕ → PosReal)

/-- Primary width before forming the spool. Reduces on the first window. -/
def band : Window → (ℕ → PosReal)
  | .first => W
  | .second => narrower W (r.win .second) (r.win_pos _)
  | .third => narrower W (r.win .third) (r.win_pos _)

/-- Spool for primary window (tested at multiplier one). -/
def primary (w : Window) : Spool := ⟨r.band W w, 1⟩

theorem primary_width (w : Window) : (r.primary W w).width = r.band W w :=
  wu_one _

theorem primary_first_width : (r.primary W .first).width = W :=
  wu_one _

theorem primary_value (w : Window) (i : ℕ) :
    ((r.primary W w).width i : ℝ) = W i / (r.win w i : ℝ) := by
  rw [primary_width]
  cases w
  · change _ = (W i : ℝ) / ((1 : ℕ) : ℝ)
    rw [Nat.cast_one, div_one]; rfl
  all_goals rfl

/-- The full subdivision of primary windows through a phase. -/
def major (phase : Phase) :
    WidthDiv UFrame.omega (r.primary W phase.broad).width
      (r.primary W phase.narrow).width where
  n i := ⟨(r.dial i).charge phase * (r.dial i).Z,
    Nat.mul_pos (r.dial_positive i).charge_pos (r.dial i).Z_pos⟩
  eventually_eq := Eventually.of_forall fun i => by
    let n := (r.dial i).charge phase * (r.dial i).Z
    have hn : 0 < n := Nat.mul_pos (r.dial_positive i).charge_pos (r.dial i).Z_pos
    have hw : r.win phase.narrow i = r.win phase.broad i * n :=
      ((r.dial i).win_narrow phase).trans (Nat.mul_assoc ..)
    change _ = (n : ℝ) * _
    rw [primary_value, primary_value, hw, Nat.cast_mul _ n, ← div_div]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')).symm

/-- Convenient slot envelope (for arithmetic). -/
def Bright (j : ℕ → ℕ) (w : ℕ → PosReal) : Prop :=
  ∀ᶠ i in UFrame.omega.f,
    (W i : ℝ) / (2 ^ (r.t i ^ 30) * (r.P.Q : ℝ) ^ j i) ≤ (w i : ℝ)

end Run

namespace Dial

variable (d : Dial)

/-- One envelope after removing the exponential shift factor. -/
def cap : ℕ := d.win .second * (d.Z * d.Ns) * d.Z

lemma win_third : d.win .third = d.cap * d.Q ^ d.J := by
  change d.win .second * (d.Z * d.Ns * d.Q ^ d.J) * d.Z = _
  simp only [cap, Nat.mul_assoc]
  rw [Nat.mul_comm _ d.Z]

namespace Positive

variable {d} (h : d.Positive)
include h

lemma cap_pos : 0 < d.cap :=
  Nat.mul_pos (Nat.mul_pos h.win_pos (Nat.mul_pos d.Z_pos h.Ns_pos)) d.Z_pos

lemma broad_le (p : Phase) : d.win p.broad ≤ d.win .second := by
  cases p
  · exact h.win_pos (w := .second)
  · exact le_rfl

lemma source_le_cap (p : Phase) (j) :
    d.source p j ≤ d.cap * d.Q ^ j := by
  rw [source, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul (h.broad_le p) (Nat.le_mul_of_pos_right _ h.Ns_pos)).trans
    (Nat.le_mul_of_pos_right _ d.Z_pos)

lemma target_le_cap (p : Phase) :
    d.target p ≤ d.cap * d.Q ^ d.targetShift p := by
  rw [target, charge, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ (h.broad_le p)).trans
    (Nat.le_mul_of_pos_right _ d.Z_pos)

lemma win_second_le : d.win .second ≤ d.cap :=
  (Nat.le_mul_of_pos_right _ (Nat.mul_pos d.Z_pos h.Ns_pos)).trans
    (Nat.le_mul_of_pos_right _ d.Z_pos)

lemma win_le (w : Window) (j : ℕ) (h₃ : w = .third → j = d.J) :
    d.win w ≤ d.cap * d.Q ^ j := by
  have hb : d.win .second ≤ d.cap * d.Q ^ j :=
    h.win_second_le.trans <| Nat.le_mul_of_pos_right _ (Nat.pow_pos h.Q_pos)
  cases w
  · exact (h.broad_le .herm).trans hb
  · exact hb
  · rw [h₃ rfl, d.win_third]

end Positive

lemma cap_le (he : d.e ≤ d.t) (hQ : d.Q ≤ d.t) (ht : 7 + 10*d.D ≤ d.t) :
    d.cap ≤ 2 ^ (d.t ^ 2) := by
  have hz : d.t ≤ d.Z := Nat.lt_two_pow_self.le
  let n := 1 + d.D * 5
  have hn : d.Ns ≤ d.Z ^ n := by
    rw [Ns, s, show n = 1 + d.D * 5 from rfl, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (he.trans hz)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left hz _) _)
  have h : d.win .second = d.Z * d.Ns * d.Q * d.Z := by
    rw [win, Nat.one_mul, charge, targetShift, pow_one]
  rw [cap, h]
  have hmax := Nat.mul_le_mul_right d.Z (Nat.mul_le_mul
    (Nat.mul_le_mul_right d.Z (Nat.mul_le_mul (Nat.mul_le_mul_left d.Z hn) (hQ.trans hz)))
    (Nat.mul_le_mul_left d.Z hn))
  apply hmax.trans
  calc
    _ = d.Z ^ (5 + 2*n) := by rw [pow_add, mul_comm 2 n, pow_mul]; ring
    _ ≤ d.Z ^ d.t := Nat.pow_le_pow_right d.Z_pos (by dsimp [n]; omega)
    _ = _ := by rw [Z, sq, pow_mul]

end Dial

namespace Run

variable (r : Run) (W : ℕ → PosReal)

lemma cap_le : ∀ᶠ i in UFrame.omega.f, (r.dial i).cap ≤ 2 ^ (r.t i ^ 2) := by
  filter_upwards [r.t_ultra.eventually (eventually_ge_atTop r.P.ram),
    r.t_ultra.eventually (eventually_ge_atTop r.P.Q),
    r.t_ultra.eventually (eventually_ge_atTop (7 + 10 * 1000))]
      with i he hQ ht
  exact (r.dial i).cap_le he hQ ht

lemma bright_of_cap {j : ℕ → ℕ} {w : ℕ → PosReal}
    (h : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ (r.dial i).cap * r.P.Q ^ j i ∧
      (W i : ℝ) / k ≤ (w i : ℝ)) : r.Bright W j w := by
  filter_upwards [r.cap_le] with i hc
  obtain ⟨k, hk, hmax, hw⟩ := h i
  apply le_trans _ hw
  apply div_le_div_of_nonneg_left (W i).property.le (Nat.cast_pos.mpr hk)
  have he : (r.dial i).cap ≤ 2 ^ (r.t i ^ 30) :=
    hc.trans <| Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (r.t_pos i) (by decide))
  exact_mod_cast hmax.trans (Nat.mul_le_mul_right _ he)

lemma primary_bright {w : Window} {j : ℕ → ℕ} (h : ∀ i, w = .third → j i = r.J i) :
    r.Bright W j (r.primary W w).width :=
  r.bright_of_cap W fun i => ⟨r.win w i, r.win_pos w i,
    (r.dial_positive i).win_le w _ (h i), (r.primary_value W w i).ge⟩

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
