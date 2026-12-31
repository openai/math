module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Lens.Squares
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
import Mathlib.Tactic.LinearCombination

/-!
# Integrating a lower bound by frequency tails

Recognition of the asymptotic radix loss rate from window increments.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Lens

open Filter _root_.MeasureTheory

private theorem chop (f T : ℝ → ℝ)
    (h : ∀ s t, 0 ≤ s → s < t → f t - f s ≤ (t-s) * (T s - T t))
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 := by
  have step (n : ℕ) : ∀ s t, 0 ≤ s → s < t →
      (2:ℝ)^n * (f t - f s) ≤ (t-s) * (T s - T t) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro s t hs lt
      let u := (s + t)/2
      rw [pow_succ]
      have i := ih s u hs (by dsimp [u]; linarith)
      have j := ih u t (by dsimp [u]; linarith) (by dsimp [u]; linarith)
      unfold u at i j
      linear_combination 2*i + 2*j
  rcases ht.eq_or_lt with e|e
  · rw [e]
  by_contra! a
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t-0) * (T 0 - T t)/(f t - f 0))
    (show (1:ℝ) < 2 from one_lt_two)
  exact ((div_lt_iff₀ (sub_pos.mpr a)).mp hn).not_ge (step n 0 t le_rfl e)

variable {K : Sky}

lemma highMask (s : ℝ) :
    MeasurableSet {z : K.Z | s < Real.exp z.1.toAdd} :=
  isOpen_lt continuous_const (by fun_prop) |>.measurableSet

variable (f : Profile K.G) (c r : ℝ)

@[expose] def tailFee (s : ℝ) :=
  (f.restrict (highMask s)).mass + if s < c then r else 0

private def col (s : ℝ) :=
  (∫ z, min s (Real.exp z.1.toAdd) * f z ∂K.κ) + min s c * r

private lemma col_step (hr : 0 ≤ r) {s t : ℝ} (lt : s < t) :
    col f c r t - col f c r s ≤ (t-s) * tailFee f c r s := by
  simp only [col, tailFee, add_sub_add_comm, mul_add]
  have h (x y : ℝ) (hy : 0 ≤ y) :
      min t x * y - min s x * y ≤ (t-s) * if s < x then y else 0 := by
    rw [← sub_mul]
    split_ifs with k
    · exact mul_le_mul_of_nonneg_right (by rw [min_eq_left k.le]; gcongr; exact min_le_left ..) hy
    · rw [min_eq_right (le_of_not_gt k), min_eq_right ((le_of_not_gt k).trans lt.le)]
      simp
  refine add_le_add ?_ (h _ _ hr)
  have i (s : ℝ) : Integrable (fun z => min s (Real.exp z.1.toAdd) * f z) K.κ :=
    (f.isSignal.continuous_mul (by fun_prop)).integrable
  rw [← integral_sub (i t) (i s), Profile.mass, ← integral_const_mul]
  refine integral_mono ((i t).sub (i s)) ((f.restrict (highMask s)).integrable.const_mul _) ?_
  intro z
  rw [Profile.coe_restrict]
  exact h _ _ (f.nonneg _)

private lemma col_end :
    ∀ᶠ t in atTop, col f c r t = f.moment + c*r := by
  have ct : Continuous (fun z : K.Z => Real.exp z.1.toAdd) := by fun_prop
  obtain ⟨b,hb⟩ := f.hasCompactSupport.bddAbove_image ct.continuousOn
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop b] with t ht h
  rw [col, min_eq_right ht]
  refine congrArg (· + _) (integral_congr_ae (.of_forall fun z => ?_))
  dsimp only
  by_cases k : f z = 0
  · rw [k, mul_zero, mul_zero]
  exact congrArg (· * f z) (min_eq_right ((hb ⟨z, subset_tsupport _ k,rfl⟩).trans h))

private lemma col_zero (hc : 0 ≤ c) : col f c r 0 = 0 := by
  simp only [col, min_eq_left hc, min_eq_left (Real.exp_pos _).le, zero_mul, integral_zero,
    add_zero]

/-- Growth bound on window increments, in terms of a scale `p`. -/
structure Funds (p : ℝ) (cost : ℝ → ℝ → ℝ) : Prop where
  zero (b) : 0 ≤ cost b b
  step {a x b t} (i : a < x) (j : x ≤ b) (ht : 0 < t) (e : b-a ≤ p*t) :
    (x-a)*tailFee f c r t ≤ cost a b - cost x b

variable {f c r}

private lemma Funds.long {p : ℝ} {cost} (h : Funds f c r p cost)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hp : 0 < p) :
    ∃ d, ∀ a b, d ≤ b-a → p * (f.moment+c*r) ≤ cost a b := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 0).and (col_end f c r))
  refine ⟨p*m, ?_⟩
  intro a b len
  let fee (t : ℝ) := p * col f c r t - cost (b-p*t) b
  have step (s t) (hs : 0 ≤ s) (lt : s < t) : fee t - fee s ≤
      (t-s)*(p*tailFee f c r s - p*tailFee f c r t) := by
    have g := mul_le_mul_of_nonneg_left (col_step f c r hr lt) hp.le
    have i : b-p*t < b-p*s := by gcongr
    have j := sub_le_self b (mul_nonneg hp.le hs)
    unfold fee
    linear_combination g + h.step i j (hs.trans_lt lt) (by simp)
  obtain ⟨ht, e⟩ := hm _ ((le_div_iff₀' hp).mpr len)
  have z := chop fee (fun t => p*tailFee f c r t) step _ ht
  unfold fee at z
  rw [e, mul_div_cancel₀ _ hp.ne', sub_sub_cancel, mul_zero, sub_zero,
    col_zero f c r hc, mul_zero] at z
  exact sub_nonpos.mp (z.trans (sub_nonpos.mpr (h.zero b)))

theorem rich_of_funds {v d : ℝ} {cost : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : ∀ᶠ w in atTop, Funds f c r (w-v-d) (cost v w)) :
    Rich v (f.moment+c*r) cost := by
  intro k hk
  filter_upwards [h, eventually_gt_atTop (v+d),
    eventually_ge_atTop (d*(f.moment+c*r)/((f.moment+c*r)-k)+v)] with w hw hp gt
  obtain ⟨b,hb⟩ := hw.long hc hr (by linarith only [hp])
  refine ⟨b, fun x y len => le_trans ?_ (hb x y len)⟩
  linear_combination (div_le_iff₀ (sub_pos.mpr hk)).mp (le_sub_iff_add_le.mpr gt)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Lens
