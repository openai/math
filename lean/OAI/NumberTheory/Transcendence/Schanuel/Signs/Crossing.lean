module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Binary
import OAI.NumberTheory.Transcendence.Schanuel.Signs.Maximum

/-!
# Crossing bound by testing coincident dyadic slopes

A macroscopic two-point inequality. Use two discs, one depending
positively on the parameter, the other negatively, that cross slopes on
a vertical fence. At the center, the parameters are distinct.
At tiny-scale knots around the fence we see the same slope on both
discs to high precision. In fact we can use a dyadic approximation
with controlled common denominator there.
-/

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Growth LimitState MovingFlags Metric Real Filter
open scoped Alphabet

variable {ι : Type}

private theorem count (M : DigitScale ι) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in M.U, M.k i ^ 2 ≤ (2:ℝ) ^ (cut M (c+6) i - cut M c i) := by
  filter_upwards [cut_eventually M c, cut_eventually M (c+6),
    M.K.log.grows.eventually (eventually_ge_atTop 1)] with i e e' hr
  have hc' := Nat.ceil_lt_add_one (mul_nonneg hc (M.r_pos i).le)
  have hb := Nat.le_ceil ((c+6)*M.r i)
  rw [← log_le_log_iff (by have := M.k_pos i; positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub (cut_mono M (by linarith : c ≤ c+6) i),
    e', e, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub, Nat.cast_ofNat]
  change 2 * M.r i ≤ _
  change 1 ≤ M.r i at hr
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

open Fence

private theorem knot_binary {d : ℕ} (hd : d ≠ 0) (j : ℕ) :
    Binary d (knot (2^d) j) := by
  obtain _|d := d
  · exact (hd rfl).elim
  rw [Binary, re_knot, im_knot, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity), pow_succ, mul_assoc, mul_one_div, div_self (by norm_num),
    mul_one]
  exact ⟨pow_mem (ofNat_mem ..) _, natCast_mem ..⟩

private theorem fence_flip (z : ℂ) (n j : ℕ) :
    ‖star (1 - z) - knot n j‖ = ‖z - knot n j‖ := by
  rw [show star (1 - z) - knot n j = - star (z - knot n j) by
    apply Complex.ext <;> simp <;> ring, norm_neg, norm_star]

variable {M : DigitScale ι}

private theorem tiny_of_close {z w : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ᶠ i in M.U, M.k i ^ 2 ≤ (n i : ℝ))
    (h : ∀ i, ‖z i - w i‖ ≤ exp (-(n i : ℝ))) :
    M.K.Tiny (seqGerm M.U z - seqGerm M.U w) := by
  apply (M.K.tiny_seqGerm (fun i => z i - w i)).mpr
  intro c _
  filter_upwards [hn, M.K.grows.eventually (eventually_ge_atTop c)] with i hi hi'
  exact (h i).trans (exp_le_exp.mpr (by
    change _ ≤ - c * M.k i
    change c ≤ M.k i at hi'
    nlinarith [M.k_pos i]))

variable [StateSpace.Facts] {X : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/--
Fence principle. `F` accepts a holomorphic slope; `G` an
antiholomorphic slope. Both ignore tiny changes in slope.
To bound D between the values at 0 and 1, suffice:
* overall bound by some finite value;
* target bound when slopes coincide and are dyadic of limited denominator.

Outputs the ε-weakened inequality since an arbitrary RealGerm target bound
needn't be trimmed.
-/
public theorem crossing {c : ℝ} (hc : 0 ≤ c)
    (F G : UltraGerm M.U ℂ → LimitState M.toScaledFamily X)
    (hF : ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
      (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
      Disc (fun z => F (seqGerm M.U fun i => f i (z i))))
    (hG : ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
      (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
      Disc (fun z => G (seqGerm M.U fun i => star (f i (z i)))))
    (tF : ∀ z w, M.K.log.Sub z → M.K.log.Sub w → M.K.Tiny (z-w) → F z = F w)
    (tG : ∀ z w, M.K.log.Sub z → M.K.log.Sub w → M.K.Tiny (z-w) → G z = G w)
    {Y : RealGerm M.U}
    (global : ∃ C : ℝ, ∀ z w, M.K.log.Sub z → M.K.log.Sub w →
      D (F z) (G w) ≤ algebraMap ℝ _ C)
    (match_bound : ∀ z : ι → ℂ, M.K.log.Sub (seqGerm M.U z) →
      (∀ᶠ i in M.U, Binary (cut M (c+6) i - cut M c i) (z i)) →
      D (F (seqGerm M.U z)) (G (seqGerm M.U z)) ≤ Y) :
    ∀ ε > (0 : ℝ), D (F 0) (G 1) ≤ Y + algebraMap ℝ _ ε := by
  obtain ⟨C, hC⟩ := global
  apply estimate_end ⟨C, le_rfl⟩
  intro L hL
  let R := 2 + exp L
  let f (_ : ι) (z : ℂ) := (R:ℂ) * z
  let g (i : ι) (z : ℂ) := 1 - f i z
  have hf i z (h : ‖z‖ ≤ 1) : ‖f i z‖ ≤ ‖(R:ℂ)‖ := by
    simp only [f, norm_mul]
    exact mul_le_of_le_one_right (by positivity) h
  have hg i z (h : ‖z‖ ≤ 1) : ‖g i z‖ ≤ ‖(1:ℂ)‖ + ‖(R:ℂ)‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hf i z h))
  have df := hF f (fun _ => (differentiable_const _ |>.mul differentiable_id).diffContOnCl) ⟨_,hf⟩
  have dg := hG g (fun _ => diffContOnCl_const.sub
    ((differentiable_const _ |>.mul differentiable_id).diffContOnCl))
    ⟨_,hg⟩
  have sf := small_slope M (f := f) ⟨_,hf⟩
  have sg := small_star_slope M (f := g) ⟨_,hg⟩
  let n i := 2 ^ (cut M (c+6) i - cut M c i)
  have hn : ∀ᶠ i in M.U, M.k i ^ 2 ≤ (n i : ℝ) := by simpa [n] using count M hc
  refine estimate_subharmonicProfile (n := n) (fun i => pow_pos (by decide) _) hL (show 2 + exp L ≤ R from le_rfl)
    (df.subharmonicProfile_D dg) ?_ (fun z => ⟨D_nonneg .., hC _ _ (sf z) (sg z)⟩) ?_
  · simp only [f,g, mul_zero, sub_zero, star_one]
    rfl
  intro z j hj hj'
  let w i := knot (n i) (j i)
  have sw : M.K.log.Sub (seqGerm M.U w) :=
    M.K.log.sub_of_bounded 2 (.of_forall fun i => norm_knot (hj i))
  rw [tF _ _ (sf z) sw (tiny_of_close hn hj'),
      tG _ _ (sg z) sw (tiny_of_close hn (fun i => (fence_flip _ _ _).trans_le (hj' i)))]
  apply match_bound w sw
  filter_upwards [count M hc] with i hi
  refine knot_binary ?_ _
  intro e
  rw [e, pow_zero] at hi
  have : 2 ≤ M.k i := M.two_le i
  nlinarith

end OAI.NumberTheory.Transcendence.Schanuel.Signs
