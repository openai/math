module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefMask
public import Mathlib.Data.Matrix.Mul

/-!
# Localizer matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open Polynomial Finset

variable {N k m d : ℕ}

def startAt (k m : ℕ) : ℕ := (m-1)*k
def base (k m d : ℕ) : ℕ := startAt k m + m*d

def Room (N k m d) := base k m d + startAt k m ≤ N

def rot (q : Fin m) (i : Fin d) : Fin (m*d) := finProdFinEquiv (q,i)
def rotator (q : Fin m) (i : Fin d) := phase (m*d) (rot q i).val

def rwPoly (k) (q : Fin m) (i : Fin d) := pane (base k m d) m k (rotator q i)

def row (N k d : ℕ) (q : Fin m) : Matrix (Fin d) (Fin N) ℂ :=
  .of fun i j => (rwPoly k q i).coeff j

def back (N k d : ℕ) (q : Fin m) : Matrix (Fin N) (Fin d) ℂ :=
  .of fun j i =>
    if startAt k m ≤ j.val ∧ j.val < base k m d
    then rotator q i ^ j.val / ↑(m*d) else 0

@[simp] lemma norm_rot (q : Fin m) (i : Fin d) : ‖rotator q i‖ = 1 := norm_phase ..

lemma rot_val (q : Fin m) (i : Fin d) : (rot q i).val = q.val*d+i.val := by
  simp [rot]; ring

lemma row_norm (k) (q : Fin m) (i : Fin d) (j : Fin N) :
    ‖row N k d q i j‖ ≤ 1 := by
  simp [row, rwPoly, pane_coeff]
  exact m_norm q.pos _ _

lemma back_norm (k) (q : Fin m) (i : Fin d) (j : Fin N) :
    ‖back N k d q j i‖ ≤ 1 := by
  rw [back, Matrix.of_apply]
  split
  · rw [norm_div, norm_pow, norm_rot, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast (rot q i).pos) (by positivity)
  · simp

lemma Room.base_le (h : Room N k m d) : base k m d ≤ N :=
  (Nat.le_add_right ..).trans h

private lemma sum_win {l n} (h : l+n ≤ N) (f : ℕ → ℂ) :
    ∑ j : Fin N, (if l ≤ j.val ∧ j.val < l+n then f j.val else 0) =
      ∑ t ∈ range n, f (l+t) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if l ≤ j ∧ j < l+n then f j else 0), ← sum_filter]
  refine (sum_bij (fun t _ => l+t) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · simp; omega
  · simp
  · intro j hj
    simp at hj
    exact ⟨j-l, mem_range.mpr (by omega), by omega⟩

lemma row_back (h : Room N k m d) (q r : Fin m) :
    row N k d q * back N k d r = if q = r then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  have e := sum_win (l := startAt k m) (n := m*d) h.base_le
    (fun t => (rotator r j / rotator q i)^t * (↑(m*d):ℂ)⁻¹)
  refine (sum_congr rfl ?_).trans (e.trans ?_)
  · intro t _
    rw [back, Matrix.of_apply, base]
    split
    · rename_i w
      rw [row, Matrix.of_apply, rwPoly, pane_coeff, base, m_center q.pos _ _ w.1 w.2,
        one_mul, div_pow, inv_pow]
      ring
    · rw [mul_zero]
  · simp_rw [pow_add]
    rw [← sum_mul, ← mul_sum]
    unfold rotator
    rw [orth (rot r j).isLt (rot q i).isLt]
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective
        (show rot r j = rot q i from Fin.ext he))
      have p : (↑(m*d):ℂ) ≠ 0 := by exact_mod_cast (rot r j).pos.ne'
      rw [div_self (phase_ne _ _), one_pow, one_mul, mul_inv_cancel₀ p, ite_eq_left rfl,
        Matrix.one_apply_eq]
    · rename_i he
      rw [mul_zero, zero_mul]
      split
      · subst r
        rw [Matrix.one_apply_ne (by rintro rfl; contradiction)]
      · rfl

lemma rw_end (h : Room N k m d) (q : Fin m) (i : Fin d) (j) (hj : N ≤ j) :
    (rwPoly k q i).coeff j = 0 := by
  have e : base k m d + (m-1)*k ≤ j := Nat.le_trans h hj
  rw [rwPoly, pane_coeff, m_end _ _ e, zero_mul]

lemma far_rw (h : Room N k m d) (q : Fin m) (i : Fin d)
    (z : ℂ) (hz : ‖z‖ = 1) (hf : 1000 / m < dist z (phase m q))
    {b : ℝ} (hr : m * Real.exp (-b) ≤ 1/1000) (j) :
    ‖(taylor z (rwPoly k q i)).coeff j‖ ≤
      N * Real.exp (N*Real.exp (-b) + j*b - 3*k) := by
  rw [rwPoly]
  have hfar : 980 / m ≤ ‖z-rotator q i‖ := by
    replace hf := hf.trans_le (dist_triangle z (rotator q i) (phase m q))
    simp only [dist_eq_norm] at hf
    replace hf := hf.trans_le (add_le_add le_rfl
      (show ‖rotator q i - phase m q‖ ≤ 16 / m from by
        rw [rotator, rot_val]; exact arc q.pos i.isLt))
    have := q.pos
    field_simp at hf ⊢
    linarith
  grw [far_pane _ _ q.pos hz (norm_rot ..) hfar hr, h.base_le, h.base_le]
  exact le_of_eq (by ring_nf)

end ReefDFT

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
