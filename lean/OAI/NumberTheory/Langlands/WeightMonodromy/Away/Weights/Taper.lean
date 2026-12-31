module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Geometric taper for recurrence shifts

Section R, “A motion selected by the prime sums”, combinatorial core.
Instead of adding motions from shifted low sides to make the input
almost geometric, we use one motion and additional shifted *high*
sides, taking a linear combination of shifted recurrence relations.

Input: `b j` comparable from above to `E ^ j`, and comparable both
ways at a central index. Test a given relation by averaging shifted
copies with coefficients `E ^ (-j)` times a slowly varying bump.
The test approaches (after positive rescaling) the value at `E` of
the relation polynomial, in particular nonzero. This needs only
comparability, not precise prime alignment between different shifts.
Round to integer coefficients on the compact input box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Taper

set_option autoImplicit false

open Filter Topology Real Finset

abbrev Ix (d : ℕ) := Fin (d + 1)

/-- The allowed input vectors. -/
def box (d : ℕ) (c : Ix d) (E A : ℝ) : Set (Ix d → ℝ) :=
  {b | b ∈ Set.Icc 0 (fun j => A * E ^ j.val) ∧ A⁻¹ * E ^ c.val ≤ b c}

lemma compact_box (d : ℕ) (c : Ix d) (E A : ℝ) :
    IsCompact (box d c E A) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_apply c))

variable {d k : ℕ}

def add (j : Ix k) (i : Ix d) : Ix (k + d) := ⟨j + i, by omega⟩

def test (P : Ix d → ℝ) (v : Ix k → ℝ) (b : Ix (k + d) → ℝ) :=
  ∑ i, P i * ∑ j, v j * b (add j i)

private def bump (n j : ℕ) :=
  exp (-|(j : ℝ) - (n + 1)^2| / (n + 1))

private def mass (n : ℕ) (u : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range (2 * (n + 1)^2 + 1), bump n j * u (j + i)

private lemma shift (n : ℕ) {A : ℝ} (u : ℕ → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc 0 A) (i : ℕ) :
    mass n u (i+1) ∈ Set.Icc
      (exp (-1 / (n+1 : ℝ)) * (mass n u i - exp (-(n+1 : ℝ)) * A))
      (exp (1 / (n+1 : ℝ)) * mass n u i + exp (-(n+1 : ℝ)) * A) := by
  have left : bump n 0 = exp (-(n+1 : ℝ)) := by
    unfold bump
    congr 1
    rw [Nat.cast_zero, zero_sub, abs_neg, abs_sq]
    field_simp
  have right : bump n (2 * (n+1)^2) = exp (-(n+1 : ℝ)) := by
    unfold bump
    push_cast
    rw [two_mul, add_sub_cancel_right, abs_sq]
    congr 1
    field_simp
  let k := 2 * (n+1)^2
  let s (f : ℕ → ℝ) := ∑ j ∈ range k, f j * u (j+i+1)
  have h0 : mass n u i = s (fun j => bump n (j+1)) + exp (-(n+1 : ℝ)) * u i := by
    unfold mass
    rw [sum_range_succ', left, zero_add]
    simp [s, k, add_right_comm _ 1 i]
  have h1 : mass n u (i+1) = s (bump n) + exp (-(n+1 : ℝ)) * u (k+(i+1)) := by
    unfold mass
    rw [sum_range_succ, right]
    simp [s, k, add_assoc]
  constructor
  · rw [h1, h0]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (hu _).1))
    have cut := (sub_le_iff_le_add.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_left (hu i).2 (exp_pos (-(n+1:ℝ))).le)
      (s fun j => bump n (j+1))))
    refine le_trans (mul_le_mul_of_nonneg_left cut (exp_pos _).le) ?_
    unfold s
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hu _).1
    unfold bump
    rw [← exp_add, exp_le_exp, ← add_div]
    gcongr
    push_cast
    grind
  · rw [h1, h0, mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hu _).2 (exp_pos _).le)
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
      (mul_nonneg (exp_pos _).le (hu _).1)))
    unfold s
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hu _).1
    unfold bump
    rw [← exp_add, exp_le_exp, ← add_div]
    gcongr
    push_cast
    grind

private lemma flat {A : ℝ} (hA : 0 < A) (u : ℕ → ℕ → ℝ)
    (hu : ∀ n j, u n j ∈ Set.Icc 0 A) (low : ∀ n, A⁻¹ ≤ mass n (u n) 0) (i) :
    Tendsto (fun n => mass n (u n) i / mass n (u n) 0) atTop (𝓝 1) := by
  have h n : 0 < mass n (u n) 0 := lt_of_lt_of_le (by positivity) (low n)
  induction i with
  | zero => simp [fun n => (h n).ne']
  | succ i ih =>
    have t : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have g : Tendsto (fun n : ℕ => exp (-(n+1:ℝ)) * A / mass n (u n) 0)
        atTop (𝓝 0) := by
      have ty := ((tendsto_exp_neg_atTop_nhds_zero.comp t).mul_const A).div_const A⁻¹
      rw [zero_mul, zero_div] at ty
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ty
        (fun n => div_nonneg (by positivity) (h n).le) ?_
      exact fun n => div_le_div_of_nonneg_left (by positivity) (by positivity) (low n)
    have s := ((t.const_div_atTop (-1)).rexp).mul (ih.sub g)
    have p := (((t.const_div_atTop 1).rexp).mul ih).add g
    rw [exp_zero, sub_zero, one_mul] at s
    rw [exp_zero, one_mul, add_zero] at p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le s p ?_ ?_
    · intro n
      dsimp only
      rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (h n)]
      exact (shift n _ (hu n) i).1
    · intro n
      dsimp only
      rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (h n)]
      exact (shift n _ (hu n) i).2

variable {E A : ℝ}

private theorem detect (P : Ix d → ℝ) (hE : 0 < E) (hA : 0 < A)
    (hP : (∑ i, P i * E ^ i.val) ≠ 0) :
    ∃ (k : ℕ) (c : Ix (k+d)) (v : Ix k → ℝ),
      ∀ b ∈ box (k+d) c E A, 0 < test P v b := by
  let p := ∑ i, P i * E ^ i.val
  let k (n : ℕ) := 2 * (n+1)^2
  let c (n) : Ix (k n + d) := ⟨(n+1)^2, by unfold k; omega⟩
  let v (n) (j : Ix (k n)) := p * bump n j / E ^ j.val

  by_contra! fail
  choose b hb hf using fun n => fail (k n) (c n) (v n)
  let u n j := if h : j < k n + d + 1 then b n ⟨j,h⟩ / E ^ j else 0
  have hu n j : u n j ∈ Set.Icc 0 A := by
    unfold u
    split
    · exact ⟨div_nonneg ((hb n).1.1 _) (by positivity),
        (div_le_iff₀ (by positivity)).mpr ((hb n).1.2 _)⟩
    · exact ⟨le_rfl, hA.le⟩
  have low n : A⁻¹ ≤ mass n (u n) 0 := by
    have h : (n+1)^2 ∈ range (k n + 1) := by
      rw [mem_range]
      unfold k
      omega
    refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (exp_pos _).le (hu n _).1) h)
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, sub_self, abs_zero, neg_zero,
      zero_div, exp_zero, one_mul, add_zero]
    change A⁻¹ ≤ u n (c n)
    rw [show u n (c n) = b n (c n) / E ^ (c n).val from dite_eq_left (c n).isLt,
      le_div_iff₀ (by positivity)]
    exact (hb n).2

  have t : Tendsto (fun n =>
      ∑ i, (p * (P i * E ^ i.val)) * (mass n (u n) i / mass n (u n) 0))
      atTop (𝓝 (p * p)) := by
    have e : p * p = ∑ i, p * (P i * E ^ i.val) * 1 := by
      simp only [mul_one, ← mul_sum]
      rfl
    rw [e]
    exact tendsto_finsetSum _ fun i _ => (flat hA u hu low i).const_mul _
  obtain ⟨n, hn⟩ := (t.eventually (eventually_gt_nhds (mul_self_pos.mpr hP))).exists
  simp only [← mul_div_assoc, ← Finset.sum_div] at hn
  apply (div_nonpos_of_nonpos_of_nonneg (hf n)
    (le_trans (by positivity) (low n))).not_gt
  convert hn using 2
  unfold test mass
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : u n (j + i : ℕ) = b n (add j i) / E ^ _ := dite_eq_left (add j i).isLt
  rw [e, pow_add]
  unfold v
  field_simp

private lemma rounded (x : ℝ) :
    Tendsto (fun y : ℝ => (⌊x * y⌋ : ℝ) / y) atTop (𝓝 x) := by
  have h : Tendsto (fun y : ℝ => x - 1 / y) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub (tendsto_id.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [le_div_iff₀ hy, sub_mul, div_mul_cancel₀ _ hy.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (div_le_iff₀ hy).mpr (Int.floor_le _)

theorem integer_detect (P : Ix d → ℝ) (hE : 0 < E) (hA : 0 < A)
    (hP : (∑ i, P i * E ^ i.val) ≠ 0) :
    ∃ (k : ℕ) (c : Ix (k+d)) (v : Ix k → ℤ),
      ∀ b ∈ box (k+d) c E A, 0 < test P (fun j => v j) b := by
  obtain ⟨k, c, w, hw⟩ := detect P hE hA hP
  have ev : ∀ᶠ w' in 𝓝 w, ∀ b ∈ box (k+d) c E A, 0 < test P w' b := by
    apply (compact_box ..).eventually_forall_of_forall_eventually
    intro b hb
    exact (isOpen_lt continuous_const (by unfold test; fun_prop)).mem_nhds (hw b hb)
  have t : Tendsto (fun y : ℝ => (fun j => (⌊w j * y⌋ : ℝ) / y)) atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun _ => rounded _
  obtain ⟨y, hy, hy'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (t.eventually ev)).exists
  refine ⟨k, c, fun j => ⌊w j * y⌋, fun b hb => ?_⟩
  specialize hy' b hb
  simp only [test, div_mul_eq_mul_div, ← mul_div_assoc, ← Finset.sum_div] at hy'
  exact (div_pos_iff_of_pos_right hy).mp hy'

private def conv (P : Ix d → ℤ) (v : Ix k → ℤ) (i : Ix (k+d)) :=
  ∑ l, ∑ j, if add j l = i then P l * v j else 0

theorem combine (P : Ix d → ℤ) (hE : 0 < E) (hA : 0 < A)
    (hP : (∑ i, P i * E ^ i.val) ≠ 0) :
    ∃ (k : ℕ) (c : Ix (k+d)) (w : Ix (k+d) → ℤ) (D : ℝ), 0 < D ∧
      (∀ z : Ix (k+d) → ℤ, (∀ j, ∑ l, P l * z (add j l) = 0) → ∑ i, w i * z i = 0) ∧
      ∀ b ∈ box (k+d) c E A, (∑ i, w i * b i) ∈ Set.Icc D⁻¹ D := by
  obtain ⟨k, c, v, hv⟩ := integer_detect (fun i => P i) hE hA hP
  have hc (z : Ix (k+d) → ℤ) (hz : ∀ j, ∑ l, P l * z (add j l) = 0) : ∑ i, conv P v i * z i = 0 := by
    simp only [conv, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp_rw [sum_comm (γ := Ix (k+d)) (α := Ix k), sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_comm (P _) (v j), mul_assoc, ← mul_sum, hz, mul_zero]

  let f (b : Ix (k+d) → ℝ) := ∑ i, conv P v i * b i
  have hcf : Continuous f := by unfold f; fun_prop
  have hf b (hb : b ∈ box (k+d) c E A) : 0 < f b := by
    refine lt_of_lt_of_eq (hv b hb) ?_
    simp only [test, f, conv, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, sum_mul,
      ite_mul, zero_mul, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    simp [mul_assoc]
  obtain ⟨M, hM⟩ := ((compact_box ..).image_of_continuousOn
    (hcf.continuousOn.sup (hcf.continuousOn.inv₀ fun b hb => (hf b hb).ne'))).bddAbove
  have pos : 0 < max M 1 := by positivity
  refine ⟨k, c, conv P v, max M 1, pos, hc, fun b hb => ?_⟩
  obtain ⟨lo, hi⟩ := max_le_iff.mp ((hM ⟨b, hb, rfl⟩).trans (le_max_left M 1))
  exact ⟨(inv_le_comm₀ pos (hf _ hb)).mpr hi, lo⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Taper
