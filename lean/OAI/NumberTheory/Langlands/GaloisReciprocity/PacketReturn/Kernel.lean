module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup

/-!
# The positive arc kernel

Positivity of the minimum kernel by subtracting one level
at a time. Scale it to the arc kernel.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn


private theorem min_sum {ι : Type*} (G : ι → ι → ℝ)
    (hG : ∀ s : Finset ι, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, G i j)
    (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, min (r i) (r j) * G i j := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨k, hk, hmin⟩ := s.exists_min_image r h
    let f i j := (min (r i) (r j) - r k) * G i j
    have hstep : 0 ≤ ∑ i ∈ s.erase k, ∑ j ∈ s.erase k, f i j := by
      simp only [f, ← min_sub_sub_right]
      exact ih _ (Finset.erase_ssubset hk) (fun i => r i - r k)
        (fun i hi => sub_nonneg.mpr (hmin i (s.erase_subset _ hi)))
    have hstep' : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
      apply hstep.trans_eq
      calc
        _ = ∑ i ∈ s.erase k, ∑ j ∈ s, f i j := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.sum_erase_eq_sub hk]
          simp [f, min_eq_right (hmin i (s.erase_subset _ hi))]
        _ = _ := by
          rw [Finset.sum_erase_eq_sub hk, sub_eq_self]
          exact Finset.sum_eq_zero (fun j hj => by simp [f, min_eq_left (hmin j hj)])
    simp only [f, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hstep'
    exact (mul_nonneg (hr k hk) (hG s)).trans (sub_nonneg.mp hstep')

def kernel (ε x y : ℝ) : ℝ :=
  Real.cos ((x + y) / 2) - Real.cos (ε - |y - x| / 2)

private def L (ε x : ℝ) := Real.sin ((ε + x) / 2)
private def R (ε x : ℝ) := Real.sin ((ε - x) / 2)
private def ratio (ε x : ℝ) := L ε x / R ε x

private lemma LR {ε x : ℝ} (he : ε ≤ π / 2) (hx : |x| ≤ ε) :
    0 ≤ L ε x ∧ 0 ≤ R ε x := by
  obtain ⟨_, _⟩ := abs_le.mp hx
  constructor <;> apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith

private lemma kernel_LR (ε : ℝ) {x y : ℝ} (h : x ≤ y) :
    kernel ε x y = 2 * L ε x * R ε y := by
  unfold kernel L R
  rw [abs_of_nonneg (sub_nonneg.mpr h), Real.cos_sub_cos,
    show ((x + y) / 2 + (ε - (y - x) / 2)) / 2 = (ε + x) / 2 by ring,
    show ((x + y) / 2 - (ε - (y - x) / 2)) / 2 = -((ε - y) / 2) by ring, Real.sin_neg]
  ring

private lemma kernel_ratio {ε x y : ℝ} (he : ε ≤ π / 2) (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    kernel ε x y = 2 * min (ratio ε x) (ratio ε y) * R ε x * R ε y := by
  wlog h : x ≤ y generalizing x y
  · have hsym : kernel ε x y = kernel ε y x := by
      unfold kernel
      rw [abs_sub_comm, add_comm x]
    rw [hsym, this hy hx (le_of_not_ge h), min_comm]
    ring
  rw [kernel_LR ε h]
  rcases (LR he hy).2.eq_or_lt with heq | hpos
  · rw [← heq, mul_zero, mul_zero]
  have hL := (LR he hy).1
  obtain ⟨_, _⟩ := abs_le.mp hx
  obtain ⟨_, _⟩ := abs_le.mp hy
  have hLxy : L ε x ≤ L ε y := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  have hRxy : R ε y ≤ R ε x := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  have hrat : ratio ε x ≤ ratio ε y := div_le_div₀ hL hLxy hpos hRxy
  rw [min_eq_left hrat, ratio, mul_assoc 2 (_ / _) _, div_mul_cancel₀ _ (hpos.trans_le hRxy).ne']

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma positive {ι : Type*} (B : ι → V) (s : Finset ι) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, (⟪B i, B j⟫_ℂ).re := by
  simp_rw [← Complex.re_sum, ← inner_sum, ← sum_inner]
  exact inner_self_nonneg (𝕜 := ℂ)

theorem kernel_positive {ε : ℝ} (he : ε ≤ π / 2) {ι : Type*}
    (s : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ s, |t i| ≤ ε) (D : ι → V) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, kernel ε (t i) (t j) * (⟪D i, D j⟫_ℂ).re := by
  let r i := ratio ε (t i)
  have hr (i) (hi : i ∈ s) : 0 ≤ r i := div_nonneg (LR he (ht i hi)).1 (LR he (ht i hi)).2
  let B i := (R ε (t i) : ℂ) • D i
  calc
    0 ≤ 2 * ∑ i ∈ s, ∑ j ∈ s, min (r i) (r j) * (⟪B i, B j⟫_ℂ).re :=
      mul_nonneg (by norm_num) (min_sum (fun i j => (⟪B i, B j⟫_ℂ).re) (positive B) s r hr)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      dsimp only [r, B]
      rw [kernel_ratio he (ht i hi) (ht j hj), inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
