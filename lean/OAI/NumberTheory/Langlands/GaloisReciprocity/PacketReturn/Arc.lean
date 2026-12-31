module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Kernel
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Multiplier
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Spectrum
import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Pair.Beam

/-!
# Dimension-independent return estimate

Use the midpoint coefficients D, but keep indexing by the
original frequencies: no need to collect coincident powers.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn


private def e (x : ℝ) : ℂ := (Circle.exp x : ℂ)

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp [e, Circle.exp_add]

private lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  unfold e
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj]

private lemma e_re (x : ℝ) : (e x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

private lemma symm (x y : ℝ) (g : ℂ) :
    ((e y * g).re + (e x * conj g).re) / 2 =
      Real.cos ((x + y) / 2) * (e ((y - x) / 2) * g).re := by
  have hy : e y = e ((x + y) / 2) * e ((y - x) / 2) := by
    rw [← e_add]
    congr 1
    ring
  have hx : e x = e ((x + y) / 2) * conj (e ((y - x) / 2)) := by
    rw [← e_neg, ← e_add]
    congr 1
    ring
  rw [hy, hx, mul_assoc, mul_assoc, ← map_mul,
    Complex.mul_re, Complex.mul_re _ (conj _), Complex.conj_re, Complex.conj_im, e_re]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Midpoint coefficients. -/
private def mid (t : Circle → ℝ) (A : Circle → V) (u : Circle) : V :=
  e (t u / 2) • A u

private lemma mid_gram (t : Circle → ℝ) (A : Circle → V) (u w : Circle) :
    ⟪mid t A u, mid t A w⟫_ℂ = e ((t w - t u) / 2) * ⟪A u, A w⟫_ℂ := by
  unfold mid
  rw [inner_smul_right, inner_smul_left, ← mul_assoc, ← e_neg, ← e_add,
    sub_div, sub_eq_add_neg]

private lemma first_sum (s : Finset Circle) (t : Circle → ℝ) (A : Circle → V) :
    (⟪∑ u ∈ s, A u, ∑ w ∈ s, e (t w) • A w⟫_ℂ).re =
      ∑ u ∈ s, ∑ w ∈ s, Real.cos ((t u + t w) / 2) * (⟪mid t A u, mid t A w⟫_ℂ).re := by
  simp_rw [mid_gram, ← symm, inner_conj_symm, ← Finset.sum_div,
    Finset.sum_add_distrib, sum_inner, inner_sum, inner_smul_right, Complex.re_sum]
  have h : ∑ u ∈ s, ∑ w ∈ s, (e (t u) * ⟪A w, A u⟫_ℂ).re =
           ∑ u ∈ s, ∑ w ∈ s, (e (t w) * ⟪A u, A w⟫_ℂ).re :=
    Finset.sum_comm
  rw [h, add_self_div_two]

private lemma second_sum {s : Finset Circle} {t : Circle → ℝ} {A : Circle → V}
    {ε : ℝ} (hε : ε < π / 2) (h : ℤ) (l : Circle)
    (ht : ∀ w ∈ s, |t w| ≤ ε) (ha : ∀ w ∈ s, w ^ h = l * Circle.exp (t w))
    (H : Flat s A 2) :
    2 * Real.cos ε = ∑ u ∈ s, ∑ w ∈ s,
      Real.cos (ε - |t w - t u| / 2) * (⟪mid t A u, mid t A w⟫_ℂ).re := by
  let d (r : Circle) := Complex.arg ↑(r ^ h)
  have hd (u) (hu : u ∈ s) (w) (hw : w ∈ s) : d (w / u) = t w - t u := by
    obtain ⟨_, _⟩ := abs_le.mp (ht _ hu)
    obtain ⟨_, _⟩ := abs_le.mp (ht _ hw)
    dsimp only [d]
    rw [div_zpow, ha _ hu, ha _ hw, mul_div_mul_left_eq_div, ← Circle.exp_sub,
      Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith
  let f (r : Circle) : ℂ := Real.cos (ε - |d r| / 2) * e (d r / 2)
  have h1 : f 1 = Real.cos ε := by simp [f, d, e]
  calc
    _ = (f 1 * ((2 : ℝ) : ℂ)).re := by rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    _ = _ := by
      rw [← H.multiplier]
      simp_rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
      dsimp only [f]
      rw [hd _ hu _ hw, mul_assoc, Complex.re_ofReal_mul, mid_gram]

namespace Score

variable {m : Multiset Circle} {Z : ℤ → V}

theorem cos_le (H : Score m Z) (j : ℤ) {h : ℤ} {l : Circle} {ε : ℝ}
    (hε : ε < π / 2) (arc : OnArc m h l ε) :
    2 * Real.cos ε ≤ (conj (l : ℂ) * ⟪Z j, Z (j + h)⟫_ℂ).re := by
  classical
  obtain ⟨A, hA⟩ := H.expand j
  let s := m.toFinset
  have hF : Flat s A 2 := fun n => by dsimp [s]; rw [← hA, H.norm_sq]
  have hex (w) (hw : w ∈ s) := arc w (Multiset.mem_toFinset.mp hw)
  choose! t ht ha using hex
  have hj : Z j = ∑ w ∈ s, A w := by simpa using hA 0
  have hjh : conj (l : ℂ) • Z (j + h) = ∑ w ∈ s, e (t w) • A w := by
    rw [hA, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← mul_smul, ← Circle.coe_zpow, ha w hw,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel_left]
    rfl
  rw [← inner_smul_right, hjh, hj, first_sum, second_sum hε h l ht ha hF]
  apply sub_nonneg.mp
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  exact kernel_positive hε.le s t ht _

theorem arc_bound (H : Score m Z) (j : ℤ) {h : ℤ} {l : Circle} {ε : ℝ}
    (hε : ε < π / 2) (arc : OnArc m h l ε) :
    ‖Z (j + h) - (l : ℂ) • Z j‖ ^ 2 ≤ 4 * (1 - Real.cos ε) := by
  rw [norm_sq_error (H.norm_sq _) (H.norm_sq _)]
  linear_combination 2 * H.cos_le j hε arc

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {U U' M : W} {x x' : ℂ →ₗ[ℝ] W}

/-- Return estimate (second part): dimension-free bounds. -/
theorem return_arc (H : Score m Z) (j : ℤ) {h : ℤ} {l : Circle} {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε < π / 2) (arc : OnArc m h l ε)
    (P : Pair (Z j) (Z (j + h)) U U' M x x') :
    ‖Z (j + h) - (l : ℂ) • Z j‖ ^ 2 ≤ 4 * (1 - Real.cos ε) ∧
    ‖U' - U‖ ^ 2 ≤ 2 * Real.sin ε ^ 2 := by
  refine ⟨H.arc_bound j hε arc, P.flag_bound.trans ?_⟩
  have hk : Real.cos ε ≤ ‖⟪Z j, Z (j + h)⟫_ℂ‖ / 2 := by
    have hb := (H.cos_le j hε arc).trans (Complex.re_le_norm _)
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe] at hb
    linarith
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hε.le
  linarith [pow_le_pow_left₀ hc hk 2, Real.sin_sq_add_cos_sq ε]

end Score

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
