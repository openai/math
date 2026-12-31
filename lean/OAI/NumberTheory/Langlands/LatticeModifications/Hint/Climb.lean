module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Aperture monotonicity of the contact forecast.

After differentiating in the aperture x and removing
the volume factor in the summands (and common power of x),
what's left is polynomial in x / (speed × width) per panel,
with positive constant term.

Thus contact is increasing uniformly while these ratios are small.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

open ClockData Finset

private def unitTerm (n a : ℕ) (u : ℝ) :=
  (n.factorial : ℝ) * (ctPanel n a 1 1) * u ^ a

private lemma panel (n a : ℕ) (le : a ≤ n)
    (x w H : ℝ) (h : H ≠ 0) :
    x ^ a * ctPanel n a w H =
      (H ^ n / n.factorial) * w⁻¹ ^ n * unitTerm n a (x / (w * H)) := by
  have e : H ^ n = H ^ (n - a) * H ^ a := by rw [← pow_add, Nat.sub_add_cancel le]
  have en : (n.factorial : ℝ) ≠ 0 := by positivity
  have ea : H ^ a ≠ 0 := by positivity
  simp only [ctPanel, unitTerm, one_pow, inv_one, div_eq_mul_inv,
    mul_inv, mul_pow, pow_add, e]
  have expand (L : ℝ) :
      L = L * (H^a * (H^a)⁻¹) * ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) := by
    rw [mul_inv_cancel₀ ea, mul_inv_cancel₀ en, mul_one, mul_one]
  refine (expand _).trans ?_
  ring

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)

open Classical

private def rise (u : c.Panel → ℝ) :=
  ∑ a : c.ContactIndex,
    (↑(c.totalDim + c.ctOrder a) : ℝ) *
      ((c.totalDim + c.ctOrder a).factorial : ℝ)⁻¹ *
      ∏ i, unitTerm (c.dim i) (a i) (u i)

private lemma rise_zero (hd : 0 < c.totalDim) :
    0 < rise c 0 := by
  refine sum_pos' (fun a _ => mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_))
    ⟨(fun _ => 0), mem_univ _, mul_pos (by positivity)
      (prod_pos fun _ _ => ?_)⟩
  · by_cases h : (a i).val = 0
    · simp only [h, unitTerm, ctPanel, one_pow, pow_zero]
      positivity
    · simp [unitTerm, h]
  · simp only [Fin.val_zero, unitTerm, ctPanel, one_pow, pow_zero, Nat.choose_zero_right]
    positivity

private lemma rise_cont : Continuous (rise c) := by
  unfold rise unitTerm
  fun_prop

private lemma speed (hd : 0 < c.totalDim) (w H : c.Panel → ℝ)
    (ne : ∀ i, H i ≠ 0) (x : ℝ) :
    HasDerivAt (c.contact w H)
      (x ^ (c.totalDim - 1) * c.volume H * (∏ i, (w i)⁻¹ ^ c.dim i) *
        rise c (fun i => x / (w i * H i))) x := by
  have e : c.contact w H = ∑ a : c.ContactIndex,
      (fun j => j ^ (c.totalDim + c.ctOrder a) * c.ctCoeff a w H) := by
    funext j
    simp only [contact, contactRed, mul_sum, ← mul_assoc, ← pow_add, Finset.sum_apply]
  rw [e, rise, mul_sum]
  apply HasDerivAt.sum
  intro a _
  convert (hasDerivAt_pow (c.totalDim + c.ctOrder a) x).mul_const (c.ctCoeff a w H) using 1; try rfl
  have e' : x ^ c.ctOrder a * (∏ i, ctPanel (c.dim i) (a i) (w i) (H i)) =
      c.volume H * (∏ i, (w i)⁻¹ ^ c.dim i) *
        ∏ i, unitTerm (c.dim i) (a i) (x / (w i * H i)) := by
    simp only [ctOrder, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, volume]
    exact prod_congr rfl fun i _ => panel _ _ (Nat.le_of_lt_succ (a i).isLt) _ _ _ (ne i)
  rw [show c.totalDim + c.ctOrder a - 1 = c.totalDim - 1 + c.ctOrder a by omega,
    pow_add, ctCoeff]
  linear_combination
    - (↑(c.totalDim + c.ctOrder a) * x ^ (c.totalDim - 1) *
      ((c.totalDim + c.ctOrder a).factorial : ℝ)⁻¹) * e'

public theorem climb (hd : 0 < c.totalDim) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w H : c.Panel → ℝ) (J : ℝ),
      Even (∑ i, c.dim (.inl i)) →
      (∀ i, 0 < w i) → (∀ i, 0 < H i) →
      (∀ i, J ≤ δ * (w i * H i)) →
      MonotoneOn (c.contact w (c.signed H)) (Set.Icc 0 J) := by
  obtain ⟨δ, d, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((rise_cont c).continuousAt.preimage_mem_nhds (lt_mem_nhds (rise_zero c hd)))
  refine ⟨δ, d, ?_⟩
  intro w H J ev hw hh j
  have ab (i) : |c.signed H i| = H i := by
    cases i <;> simp [abs_of_pos, hh]
  have ne i : c.signed H i ≠ 0 :=
    abs_pos.mp ((hh i).trans_eq (ab i).symm)
  have s := speed c hd w _ ne
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun x _ => (s x).continuousAt.continuousWithinAt)
    (fun x _ => (s x).hasDerivWithinAt) ?_
  intro x hx
  obtain ⟨a, b⟩ := interior_subset hx
  rw [c.volume_signed ev]
  refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg a _) (c.volume_pos hh).le)
    (prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (hw i).le) _)))
    (le_of_lt (h ?_))
  refine (dist_pi_le_iff d.le).mpr fun i => ?_
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_div, abs_mul, ab, abs_of_nonneg a,
    abs_of_pos (hw i)]
  exact (div_le_iff₀ (mul_pos (hw i) (hh i))).mpr (b.trans (j i))

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
