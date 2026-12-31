module

public import OAI.NumberTheory.Langlands.Satake.Cauchy.Difference
import OAI.Combinatorics.Langlands.Orthant.Sum

/-!
# The Cauchy identity by discrete adjunction

For two solutions of the elementary recurrence, sum the product with
geometric weight. After multiplying by one Euler row, the increment operator
can be moved from the first factor to the second as a decrement operator.
Alternation on the second factor removes the boundary terms (and, with
the scalar recurrences, gives absolute convergence throughout). The
decrement removes a characteristic root of the scalar recurrence. Induction
ends at the staircase.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.Satake.Cauchy

open Combinatorics.Langlands Extensions

variable {n : ℕ} {A B : Multiset ℂ} {f g G : Vec n → ℂ} {z : ℂ}

/-- Inverse Euler factor. -/
def factor (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (A.map (fun a => 1 - a*z)).prod

def Small (A B : Multiset ℂ) (z : ℂ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ‖a*b*z‖ < 1

lemma Small.factor_ne (h : Small A B z) : factor (A.tensor B) z ≠ 0 := by
  rw [factor, ne_eq, Multiset.prod_eq_zero_iff]
  intro h0
  obtain ⟨x,hx,hzero⟩ := Multiset.mem_map.mp h0
  obtain ⟨a,ha,b,hb,rfl⟩ := Multiset.mem_tensor.mp hx
  exact (h a ha b hb).ne (by rw [← sub_eq_zero.mp hzero, norm_one])

lemma factor_tensor_cons (A B : Multiset ℂ) (b z : ℂ) :
    factor (A.tensor (b ::ₘ B)) z = factor A (b*z) * factor (A.tensor B) z := by
  simp [factor, mul_assoc]

lemma factor_eq (A : Multiset ℂ) (z : ℂ) :
    factor A z = ∑ r ∈ range (A.card+1), (-z)^r * A.esymm r := by
  induction A using Multiset.induction_on with
  | empty => simp [factor]
  | cons a A ih =>
    have he : factor A z = ∑ r ∈ range (A.card+1+1), (-z)^r * A.esymm r := by
      rw [sum_range_succ]
      simp [ih, Multiset.esymm_of_card_lt]
    rw [show factor (a ::ₘ A) z = factor A z - a*z*factor A z by simp [factor, sub_mul]]
    conv_lhs => lhs; rw [he, sum_range_succ']
    rw [ih, mul_sum, Multiset.card_cons, add_sub_right_comm, ← sum_sub_distrib,
      sum_range_succ' _ (A.card+1)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun r _ => ?_) (by simp)
    rw [pow_succ, Multiset.esymm_cons_succ]
    ring

private lemma recDiff (i : Fin n)
    (h : ∀ x : Vec n, (n:ℤ) ≤ x i → diff A G x i = 0) :
    Orthant.Rec i {a | a ∈ A} G := by
  induction A using Multiset.induction_on generalizing G with
  | empty =>
    exact .tail ⟨n, fun x hx => by simpa [diff, spot_zero] using h x hx⟩
  | cons a A ih =>
    refine .step (a:=a) (by simp) ((ih ?_).mono (fun _ h => Multiset.mem_cons_of_mem h))
    intro x hx
    have he := h (x + spot i 1) (le_add_of_le_of_nonneg hx (spot_nn i 1 i))
    rw [diff_cons, add_sub_cancel_right] at he
    rw [← he]
    unfold diff
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [Orthant.diff, show Orthant.step i = spot i 1 by simp [spot, Orthant.step_eq_single],
      sub_add_eq_add_sub]
    ring

private lemma Kernel.shift_rec (h : Kernel A G) {u} (hu : 0 ≤ u) (i) :
    Orthant.Rec i {a | a ∈ A} (fun x => G (x + u)) := by
  apply recDiff
  intro x hx
  simpa [diff, sub_add_eq_add_sub] using
    h.diff_zero (x+u) i (le_add_of_le_of_nonneg hx (hu i))

/-- Weight relative to the staircase. -/
def weight (z : ℂ) (x : Vec n) : ℂ := z ^ (wt x - wt (stair n))

lemma weight_add (hz : z ≠ 0) (x y : Vec n) :
    weight z (x+y) = weight z x * z ^ wt y := by
  rw [weight, weight, ← zpow_add₀ hz, wt_add, add_sub_right_comm]

lemma summable_shift (hf : Series A f) (hg : Kernel B G)
    (hz : z ≠ 0) (hs : Small A B z) {u} (hu : 0 ≤ u) :
    Summable (fun x => tr f (x + u) * G x * weight z x) := by
  have h : Summable (fun x => alt (tr f) (x + u) * G x * weight z x) := by
    apply Orthant.summable_weight (fun _ => {a | a ∈ A.tensor B})
      (w := weight z) (r := fun _ => z)
    · intro i
      refine ⟨-1, fun x h => ?_⟩
      have hn : ¬ 0 ≤ x := fun h' => (show ¬ (0:ℤ) ≤ -1 by decide) ((h' i).trans h)
      dsimp only
      rw [hg.nn x hn, mul_zero]
    · intro i
      exact (hf.kernel.shift_rec hu i).mul (recDiff i (fun x => hg.diff_zero x i))
        (fun _ ha _ hb => Multiset.mem_tensor.mpr ⟨_,ha,_,hb,rfl⟩)
    · intro i x
      rw [weight_add hz, show Orthant.step i = spot i 1 by simp [spot, Orthant.step_eq_single],
        wt_spot, Nat.cast_one, zpow_one, mul_comm]
    · intro i a ha
      obtain ⟨_,h₁,_,h₂,rfl⟩ := Multiset.mem_tensor.mp ha
      exact hs _ h₁ _ h₂
  refine (h.indicator {x | Strict (x+u)}).congr fun x => ?_
  by_cases hx : Strict (x+u)
  · simp [hx, hf.alt_strict hx]
  · simp [hx, hf.tr_supp _ hx]

/-- Pairing, the first argument being a function on partitions. -/
def pair (z : ℂ) (f G : Vec n → ℂ) : ℂ :=
  ∑' x, tr f x * G x * weight z x

private lemma slide {ι X : Type} [Fintype ι] (H : ι → X → ℂ)
    (e : ι → X ≃ X) (h : ∀ i, Summable (H i)) :
    ∑' x, ∑ i, H i x = ∑' x, ∑ i, H i (e i x) := by
  rw [Summable.tsum_finsetSum (fun i _ => h i),
    Summable.tsum_finsetSum (f := fun i x => H i (e i x))
      (fun i _ => (e i).summable_iff.mpr (h i))]
  exact sum_congr rfl fun i _ => ((e i).tsum_eq _).symm

private lemma raise (hf : Series A f) {x : Vec n} (hn : 0 ≤ x)
    (hi : Function.Injective x) (t : ℂ) :
    factor A t * tr f x = ∑ J : Finset (Fin n), (-t)^J.card * tr f (x + inc J) := by
  rw [factor_eq, hf.card, sum_mul, subsets_card (fun r J => (-t)^r * tr f (x + inc J))]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_assoc, ← hf.tr_up hn hi r (Nat.lt_succ_iff.mp (mem_range.mp hr)), up, mul_sum]

lemma adjoint (hf : Series A f) (hg : Kernel B G) (hz : z ≠ 0)
    (hs : Small A B z) (b : ℂ) :
    factor A (b*z) * pair z f G = pair z f (down b G) := by
  let H (J : Finset (Fin n)) (x) :=
    (-(b*z))^J.card * (tr f (x + inc J) * G x * weight z x)
  refine Eq.trans ?_ ((slide H (fun J => Equiv.subRight (inc J)) (fun J =>
    (summable_shift hf hg hz hs (inc_nn J)).mul_left _)).trans ?_)
  · rw [pair, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    by_cases hx : G x = 0
    · simp [H, hx]
    have hn : 0 ≤ x := by_contra fun h => hx (hg.nn x h)
    have hi : Function.Injective x := by_contra fun h => hx (hg.isAlt.vanish x h)
    rw [← mul_assoc, ← mul_assoc, raise hf hn hi, sum_mul, sum_mul]
    simp only [H, mul_assoc]
  · refine tsum_congr fun x => ?_
    rw [down, mul_sum, sum_mul]
    refine sum_congr rfl fun J _ => ?_
    have he := weight_add hz (x - inc J) (inc J)
    rw [sub_add_cancel, wt_inc, zpow_natCast] at he
    change H J (x - inc J) = _
    dsimp only [H]
    rw [sub_add_cancel, ← neg_mul, mul_pow, he]
    ring

lemma pair_identity (hf : Series A f) (hg : Kernel B G) (hz : z ≠ 0)
    (hs : Small A B z) :
    factor (A.tensor B) z * pair z f G = f 0 * G (stair n) := by
  induction B using Multiset.induction_on generalizing G with
  | empty =>
    rw [pair, tsum_eq_single (stair n)]
    · simp [weight, factor, tr]
    · intro x hx
      by_cases h : Strict x
      · rw [hg.nil h hx, mul_zero, zero_mul]
      · rw [hf.tr_supp _ h, zero_mul, zero_mul]
  | cons b B ih =>
    have hs' : Small A B z := fun _ ha _ hb => hs _ ha _ (Multiset.mem_cons_of_mem hb)
    rw [factor_tensor_cons, mul_comm (factor A _), mul_assoc,
      adjoint hf hg hz hs, ih hg.step hs', hg.step_stair]

/-- The Cauchy identity for solutions of the elementary recurrence,
in the region of absolute convergence predicted by the roots. -/
theorem cauchy (hf : Series A f) (hg : Series B g) (hz : z ≠ 0)
    (hs : Small A B z) :
    HasSum (fun x => f x * g x * z ^ wt x)
      (f 0 * g 0 / factor (A.tensor B) z) := by
  have h := summable_shift hf hg.kernel hz hs (le_refl 0)
  simp only [add_zero] at h
  have he := pair_identity hf hg.kernel hz hs
  rw [hg.alt_strict (strict_stair n), tr, sub_self] at he
  rw [← he, mul_div_cancel_left₀ _ hs.factor_ne]
  have ht : HasSum (fun x => tr f x * alt (tr g) x * weight z x) (pair z f _) := h.hasSum
  have hs' := (Equiv.addRight (stair n)).hasSum_iff.mpr ht
  refine hs'.congr_fun (fun x => ?_)
  change _ = tr f (x + stair n) * alt (tr g) (x + stair n) * weight z (x + stair n)
  rw [tr, add_sub_cancel_right]
  by_cases hx : Part x
  · rw [hg.alt_strict hx.strict, tr, add_sub_cancel_right,
      weight, wt_add, add_sub_cancel_right]
  · simp [hf.supp _ hx]

end OAI.NumberTheory.Langlands.Satake.Cauchy
