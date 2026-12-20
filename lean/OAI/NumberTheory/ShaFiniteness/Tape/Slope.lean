module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic slope and increments

Scalar lemmas for growth of section lengths (Fekete's lemma).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology

/-- Having a given asymptotic slope. -/
def Slope (f : ℝ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun x => f x / x) atTop (𝓝 r)

namespace Slope
variable {f g : ℝ → ℝ} {r s : ℝ}

theorem tendsto (h : Slope f r) : Tendsto (fun x => f x / x) atTop (𝓝 r) := h

theorem le (hf : Slope f r) (hg : Slope g s) (h : ∀ᶠ x in atTop, f x ≤ g x) : r ≤ s :=
  le_of_tendsto_of_tendsto hf.tendsto hg.tendsto (by
    filter_upwards [eventually_ge_atTop 0,h] with x hx k
    exact div_le_div_of_nonneg_right k hx)

theorem neg (h : Slope f r) : Slope (fun x => -f x) (-r) := by
  simpa [Slope,neg_div] using h.tendsto.neg

theorem linear (r) : Slope (fun x => x * r) r := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [mul_div_cancel_left₀ _ hx.ne']

theorem affine (r c) : Slope (fun x => x * r - c) r := by
  have k : Slope (fun _ => c) 0 := tendsto_const_nhds.div_atTop tendsto_id
  simpa [Slope,sub_div] using (linear r).tendsto.sub k.tendsto

theorem shift (h : Slope f r) (c) : Slope (fun x => f (x-c)) r := by
  have a : Tendsto (fun x => x - c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) tendsto_id
  have e : Slope (fun x => x-c) 1 := by simpa using affine 1 c
  conv_rhs => rw [← mul_one r]
  refine ((h.tendsto.comp a).mul e.tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop c] with x hx
  rw [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')]

variable {d b : ℝ}

private theorem iter {x : ℝ} (hd : 0 ≤ d) (H : ∀ y, x ≤ y → f y + b ≤ f (y + d)) (n : ℕ) :
    f x + n*b ≤ f (x + n*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, ← add_assoc, ← add_assoc x]
    exact (add_le_add_left ih b).trans (H _ (by simpa using mul_nonneg n.cast_nonneg hd))

theorem lower (h : Slope f r) (hd : 0 ≤ d)
    (H : ∀ᶠ y in atTop, f y + b ≤ f (y + d)) : b ≤ d*r := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp H
  rcases hd.eq_or_lt with e|hd
  · subst d; simpa using hx x le_rfl
  rw [mul_comm,← div_le_iff₀ hd]
  have k : Tendsto (fun n : ℕ => x + n*d) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  refine le_of_tendsto_of_tendsto ((affine (b/d) (x*(b/d)-f x)).tendsto.comp k)
    (h.tendsto.comp k) ?_
  filter_upwards [k.eventually (eventually_ge_atTop 0)] with n hn
  simp only [Function.comp_apply]
  refine div_le_div_of_nonneg_right (le_trans ?_ (iter hd.le hx n)) hn
  rw [add_mul, mul_assoc (n : ℝ), mul_div_cancel₀ _ hd.ne']
  linarith

theorem upper (h : Slope f r) (hd : 0 ≤ d)
    (H : ∀ᶠ y in atTop, f (y + d) ≤ f y + b) : d*r ≤ b := by
  rw [← neg_le_neg_iff,← mul_neg]
  refine h.neg.lower hd ?_
  filter_upwards [H] with y hy
  linarith

/-- Convergence for a superadditive function. -/
theorem exists_superadditive (hn : 0 ≤ f 0) (hm : Monotone f)
    (hs : ∀ x y, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x+y))
    (hu : ∀ x, 0 ≤ x → f x ≤ x) : ∃ r, Slope f r := by
  let t := (fun x => f x / x) '' Set.Ioi 0
  have hb : BddAbove t := by
    use 1
    rintro _ ⟨x,(hx : 0 < x),rfl⟩
    simpa using (div_le_iff₀ hx).mpr (show f x ≤ 1*x by simpa using hu x hx.le)
  refine ⟨sSup t,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨_,⟨d,(hd : 0 < d),rfl⟩,hda⟩ :=
      (lt_csSup_iff hb (Set.nonempty_Ioi.image _)).mp ha
    have hn' : 0 ≤ f d := hn.trans (hm hd.le)
    filter_upwards [(affine (f d/d) (f d)).tendsto.eventually (lt_mem_nhds hda),
      eventually_ge_atTop 0] with x hx hx'
    refine hx.trans_le (div_le_div_of_nonneg_right ?_ hx')
    let n := ⌊x/d⌋₊
    have it : f 0 + n*f d ≤ f (0+n*d) := iter hd.le (fun y hy => hs y d hy hd.le) n
    rw [zero_add] at it
    refine le_trans ?_ (it.trans (hm ((le_div_iff₀ hd).mp (Nat.floor_le
      (div_nonneg hx' hd.le)))))
    have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (x/d)).le hn'
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    dsimp [n]
    linarith
  · intro b hb'
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (le_csSup hb ⟨x,hx,rfl⟩).trans_lt hb'

end Slope
end OAI.NumberTheory.ShaFiniteness.Tape
