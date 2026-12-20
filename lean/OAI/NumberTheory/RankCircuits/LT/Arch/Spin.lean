module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Triangle

/-!
# Weight one phase
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

lemma dim_real : dim ℝ = 1 := by simp [dim]

lemma dim_complex : dim ℂ = 2 := by simp [dim]

lemma rots_real_det {k : GL2 ℝ} (hk : k ∈ rots ℝ) : det k = 1 :=
  Units.ext <| by simpa [Real.norm_eq_abs, abs_of_pos (pos_real.mp hk.2)] using orth_det hk.1

lemma rots_a {k : GL2 ℝ} (hk : k ∈ rots ℝ) : k.a = k.d := by
  have h := congrArg (fun m ↦ m 1 1) (orth_inv hk.1)
  simpa [inv_d, rots_real_det hk] using h

lemma rots_b {k : GL2 ℝ} (hk : k ∈ rots ℝ) : k.b = -k.c := by
  have h := congrArg (fun m ↦ m 1 0) (orth_inv hk.1)
  simpa [inv_c, rots_real_det hk] using h.symm

def letter (g : GL2 ℝ) : ℂ := g.c * Complex.I + g.d

lemma letter_norm_sq (g : GL2 ℝ) : ‖letter g‖^2 = rowSize g := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, letter, rowSize, pow_two, add_comm]

lemma letter_ne (g : GL2 ℝ) : letter g ≠ 0 := by
  intro h
  have b := rowSize_pos g
  simp [← letter_norm_sq, h] at b

lemma letter_mul (g : GL2 ℝ) {k : GL2 ℝ} (hk : k ∈ rots ℝ) :
    letter (g*k) = letter g * letter k := by
  apply Complex.ext <;> simp [letter, rots_a hk, rots_b hk] <;> ring

lemma letter_one : letter 1 = 1 := by simp [letter]

lemma letter_inv {k : GL2 ℝ} (hk : k ∈ rots ℝ) : letter (k⁻¹) = (letter k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← letter_mul _ hk, inv_mul_cancel, letter_one])

lemma letter_conj {k : GL2 ℝ} (hk : k ∈ rots ℝ) : conj (letter k) = (letter k)⁻¹ := by
  rw [← letter_inv hk]
  simp [letter, inv_c, inv_d, rots_real_det hk, rots_a hk]

lemma spin_left (g : GL2 ℝ) {k : GL2 ℝ} (hk : k ∈ rots ℝ) :
    spin (k*g) = letter k * spin g := by
  rw [spin, spin, map_mul, rots_real_det hk, one_mul, ← mul_div_assoc]
  congr 1
  apply Complex.ext <;> simp [letter, rots_a hk, rots_b hk] <;> ring

lemma spin_ne {g : GL2 ℝ} (hg : g ∈ pos ℝ) : spin g ≠ 0 := by
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_norm_pos g)).ne')
  intro h
  have ha : g.a = -g.d := eq_neg_of_add_eq_zero_left (by simpa using congrArg Complex.re h)
  have hc : g.c = g.b := sub_eq_zero.mp (by simpa using congrArg Complex.im h)
  have p := pos_real.mp hg
  rw [val_det, ha, hc] at p
  nlinarith [sq_nonneg g.d, sq_nonneg g.b]

lemma spin_snap (g : GL2 ℝ) : spin (snap g) = spin g := by
  rw [spin, det_snap]
  simp [snap, spin, add_comm]

lemma spin_inv {g : GL2 ℝ} (hg : g ∈ pos ℝ) : spin g⁻¹ = conj (spin g) := by
  let r := Real.sqrt ‖(det g : ℝ)‖
  have hr : 0 < r := Real.sqrt_pos.mpr (det_norm_pos g)
  have er : (det g : ℝ) = r^2 := by
    rw [Real.sq_sqrt (det_norm_pos g).le, Real.norm_eq_abs, abs_of_pos (pos_real.mp hg)]
  simp only [spin, inv_a, inv_b, inv_c, inv_d, map_inv, Units.val_inv_eq_inv_val,
    norm_inv, Real.sqrt_inv, show Real.sqrt ‖(det g : ℝ)‖ = r from rfl]
  rw [er]
  simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

lemma val_real_ray (x : ℝ) : (ray ℝ x : ℝ) = Real.exp x := by
  simp [val_ray, dim_real]

lemma sqrt_det_tri (z t u : ℝ) :
    Real.sqrt ‖(det (tri z t u) : ℝ)‖ = Real.exp z := by
  rw [tri_det, norm_ray, dim_real, div_one, two_mul, Real.exp_add, ← sq]
  exact Real.sqrt_sq (Real.exp_pos z).le

lemma spin_tri_pair (z t u : ℝ) :
    (spin (tri z t u) + spin (tri z t (-u))) / 2 = 2 * (Real.cosh (t/2) : ℂ) := by
  simp only [spin, tri_a, tri_b, tri_c, tri_d, sqrt_det_tri, val_real_ray,
    sub_eq_add_neg, Real.exp_add, Real.cosh_eq, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have : (Real.exp z : ℂ) ≠ 0 := by simp
  field_simp; ring

def minus : rots ℝ :=
  ⟨scalar (-1), rots_iff.mpr ⟨orth_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]),
    pos_iff.mpr (by rw [det_scalar, Units.val_pow_eq_pow_val]; exact ⟨_, sq _⟩)⟩⟩

lemma minus_coe : (minus : GL2 ℝ) = scalar (-1) := rfl

lemma letter_minus : letter minus = -1 := by simp [letter, minus_coe]

end Arch
end OAI.NumberTheory.RankCircuits.LT
