module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck

abbrev Two := Fin 2
abbrev Square := Matrix Two Two

/-- A scaled shear-and-turn. -/
def cup {R} [Ring R] (p a : R) : Square R := !![a,p;-p,0]

lemma cup_det {R} [CommRing R] (p a : R) :
    (cup p a).det = p ^ 2 := by simp [cup, Two, sq]

lemma cup_map {R S} [Ring R] [Ring S] (f : R →+* S) (p a : R) :
    (cup p a).map f = cup (f p) (f a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cup]

lemma cup_smul {R} [Ring R] (x p a : R) :
    x • cup p a = cup (x*p) (x*a) := by
  simp [cup]

/-- Product strategy certificate, carrying exact determinant. -/
structure Suede (R : Type*) where
  (a b c d : R)

variable {R : Type*}

def Suede.mat [Ring R] (W : Suede R) (p : R) :=
  cup p W.a * cup p W.b * cup p W.c * cup 1 W.d

lemma Suede.det [CommRing R] (W : Suede R) (p : R) :
    (W.mat p).det = p ^ 6 := by
  simp only [mat, Matrix.det_mul, cup_det]
  ring

open Matrix

private lemma cup_factor [Field R] (A : Square R) (h : A.det = 1) (d : R)
    (b : R) (nz : b ≠ 0) (hb : b = A 1 0 - A 1 1 * d) :
    cup 1 ((1 - A 0 0 + A 0 1*d) / b) *
      cup 1 b * cup 1 ((1 - A 1 1)/b) * cup 1 d = A := by
  rw [Matrix.det_fin_two] at h
  simp [cup, Two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> subst b
  · linear_combination d * h
  · linear_combination h
  · ring
  · ring

def Tucked (A : Square ℂ) (r : ℝ) : Prop :=
  ∀ i j, ‖A i j‖ ≤ r

variable {A B : Square ℂ} {r s : ℝ}

lemma Tucked.nonneg (h : Tucked A r) : 0 ≤ r :=
  le_trans (norm_nonneg _) (h 0 0)

lemma Tucked.add (h : Tucked A r) (h' : Tucked B s) :
    Tucked (A+B) (r+s) :=
  fun i j => le_trans (norm_add_le ..) (add_le_add (h i j) (h' i j))

lemma Tucked.neg (h : Tucked A r) : Tucked (-A) r := by
  intro i j; simpa using h i j

lemma Tucked.mul (h : Tucked A r) (h' : Tucked B s) :
    Tucked (A*B) (2 * (r*s)) := by
  intro i j
  rw [mul_apply, Fin.sum_univ_two, two_mul]
  apply le_trans (norm_add_le ..)
  simp only [norm_mul]
  exact add_le_add
    (mul_le_mul (h ..) (h' ..) (norm_nonneg _) h.nonneg)
    (mul_le_mul (h ..) (h' ..) (norm_nonneg _) h.nonneg)

lemma Tucked.cup {a p : ℂ} (ha : ‖a‖ ≤ r) (hp : ‖p‖ ≤ r) :
    Tucked (cup p a) r := by
  intro i j
  have : 0 ≤ r := le_trans (norm_nonneg a) ha
  fin_cases i <;> fin_cases j <;> simpa [Deck.cup]

lemma Tucked.cup_diff {a b : ℂ} (p : ℂ) (h : ‖a-b‖ ≤ r) :
    Tucked (Deck.cup p a - Deck.cup p b) r := by
  intro i j
  have : 0 ≤ r := le_trans (norm_nonneg _) h
  fin_cases i <;> fin_cases j <;> simpa [Deck.cup]

lemma Tucked.mono (h : Tucked A r) (hl : r ≤ s) : Tucked A s :=
  fun i j => le_trans (h i j) hl

lemma Tucked.ball (h : Tucked A r) (h' : Tucked (A-B) s) : Tucked B (r+s) := by
  simpa using h.add h'.neg

private lemma diff_four {A B C D X Y Z : Square ℂ} {t u : ℝ}
    (ha : Tucked A t) (hb : Tucked B t) (hc : Tucked C t)
    (hd : Tucked D 1)
    (hx : Tucked (A-X) u) (hy : Tucked (B-Y) u) (hz : Tucked (C-Z) u) :
    Tucked (A*B*C*D - X*Y*Z*D) (24*(t+u)^2*u) := by
  rw [← sub_mul, show A*B*C-X*Y*Z = A*B*(C-Z)+A*(B-Y)*Z+(A-X)*Y*Z by
    simp only [mul_sub, sub_mul]; abel]
  have hY := hb.ball hy
  have hZ := hc.ball hz
  replace ha := ha.mono (le_add_of_nonneg_right hx.nonneg)
  replace hb := hb.mono (le_add_of_nonneg_right hx.nonneg)
  exact ((((ha.mul hb).mul hz).add ((ha.mul hy).mul hZ) |>.add
    ((hx.mul hY).mul hZ)).mul hd).mono (by apply le_of_eq; ring)

private lemma pivot (h : Tucked A r) (detA : A.det = 1) :
    ∃ d : ℤ, ‖(d : ℂ)‖ ≤ 1 ∧ 1 ≤ ‖A 1 0 - A 1 1 * d‖ * (3*r) := by
  rw [det_fin_two] at detA
  have z : (1:ℝ) ≤ r*‖A 1 1‖ + r*‖A 1 0‖ := by
    rw [← norm_one (α := ℂ), ← detA]
    apply le_trans (norm_sub_le ..)
    simp only [norm_mul]
    gcongr
    · exact h _ _
    · exact h _ _
  have e : ‖A 1 1‖ ≤ ‖A 1 0‖ + ‖A 1 0 - A 1 1‖ := by
    simpa using norm_sub_le (A 1 0) (A 1 0 - A 1 1)
  by_cases h' : 1 ≤ ‖A 1 0‖ * (3*r)
  · exact ⟨0, by simp, by simpa using h'⟩
  refine ⟨1, by simp, ?_⟩
  simp only [Int.cast_one, mul_one]
  linarith [mul_le_mul_of_nonneg_left e h.nonneg]

lemma cup_decompose (h : Tucked A r) (detA : A.det = 1) (hr : 1 ≤ r) :
    ∃ (a b c : ℂ) (d : ℤ), ‖a‖ ≤ 10*r^2 ∧ ‖b‖ ≤ 10*r^2 ∧ ‖c‖ ≤ 10*r^2 ∧
      ‖(d : ℂ)‖ ≤ 1 ∧
      cup 1 a * cup 1 b * cup 1 c * cup 1 (d : ℂ) = A := by
  obtain ⟨d, hd, hp⟩ := pivot h detA
  set b := A 1 0 - A 1 1 * (d : ℂ)
  have hb : ‖b‖ ≤ r+r := by
    apply le_trans (norm_sub_le ..)
    rw [norm_mul]
    refine add_le_add (h ..) ?_
    simpa using mul_le_mul (h 1 1) hd (norm_nonneg _) h.nonneg
  have nz : b ≠ 0 := by
    intro e
    rw [e] at hp
    norm_num at hp
  have divl (x : ℂ) (hx : ‖x‖ ≤ 3*r) : ‖x/b‖ ≤ 10*r^2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr nz)]
    linarith [mul_le_mul_of_nonneg_left hp h.nonneg, h.nonneg]
  refine ⟨_, b, _, d, divl _ ?_, ?_, divl _ ?_, hd, cup_factor A detA d b nz rfl⟩
  · apply le_trans (norm_add_le ..)
    rw [norm_mul]
    linarith [h 0 0, norm_sub_le 1 (A 0 0), norm_one (α := ℂ),
      mul_le_mul (h 0 1) hd (norm_nonneg _) h.nonneg]
  · nlinarith
  · apply le_trans (norm_sub_le ..)
    rw [norm_one]
    linarith [h 1 1]

/-- Round a target complex determinant-one matrix through the lattice at
scale `p^3`, preserving (p^6) determinant with an exact decomposition. -/
lemma round_cup [Ring R] (f : R →+* ℂ) {t : ℝ}
    (dense : ∀ z : ℂ, ∃ x, ‖z - f x‖ ≤ t)
    (h : Tucked A r) (detA : A.det = 1) (hr : 1 ≤ r) (p : ℕ) :
    ∃ W : Suede R, Tucked ((p : ℂ)^3 • A - (W.mat p).map f)
      (24*(p*(10*r^2)+t)^2*t) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := cup_decompose h detA hr
  let s : ℂ := p
  obtain ⟨x, hx⟩ := dense (s*a)
  obtain ⟨y, hy⟩ := dense (s*b)
  obtain ⟨z, hz⟩ := dense (s*c)
  refine ⟨⟨x,y,z,d⟩, ?_⟩
  have sc (u : ℂ) (hu : ‖u‖ ≤ 10*r^2) :
      Tucked (cup s (s*u)) (p*(10*r^2)) := by
    apply Tucked.cup
    · rw [norm_mul, show ‖s‖ = p by simp [s]]
      gcongr
    · rw [show ‖s‖ = p by simp [s]]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith)
  simp only [Suede.mat, Matrix.map_mul, cup_map, map_natCast, _root_.map_one,
    map_intCast]
  have e (A B C D : Square ℂ) :
      s^3 • (A*B*C*D) = (s • A)*(s • B)*(s • C)*D := by
    simp [show s^3=s*s*s by ring, mul_smul]
  rw [e]
  simp only [cup_smul, mul_one]
  exact diff_four (sc a ha) (sc b hb) (sc c hc)
    (Tucked.cup hd (by simp)) (Tucked.cup_diff _ hx)
    (Tucked.cup_diff _ hy) (Tucked.cup_diff _ hz)
