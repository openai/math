module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Scalar optimization for sharp crossing tests
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Filter Topology

variable {L : ℝ}
variable {s : Set Nat.Primes} {X : Box L} {x y c : ℝ}

/-- A test sends a quantity `y` into the cost of an upper-box object at
a crossing, bounding a scaled `x`. Arbitrarily small errors allowed on
wide windows. Only small output thicknesses are needed. -/
def CrossFrame (s : Set Nat.Primes) (X : Box L) (c x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ s, ∀ Y d z δ, Cross p 1 X Y 0 d →
    Y.band.len = X.band.len → Y.age ≤ c → Y.age = δ * X.age →
    C ≤ d → 0 ≤ z → d - 0 ≤ Y.lowerDepth p z →
    d * (δ * x) ≤ z * X.band.upper * y + d * ε

local notation "lo" => FBand.lower X.band

lemma CrossFrame.approx (test : CrossFrame s X c x y) (inf : s.Infinite)
    {δ : ℝ} (hh : 0 < δ) (h₁ : δ < 1) (hy : δ * X.age ≤ c) :
    (1-δ) * lo * (x - δ) ≤ (1+δ) * X.band.upper * y := by
  obtain ⟨C,g⟩ := test _ (pow_pos hh 2)
  have dh := sub_pos.mpr h₁
  have lh := X.band.lower_pos
  have hl₁ := (tendsto_logPrime.const_mul_atTop
    (mul_pos (mul_pos dh lh) X.pos)).eventually (eventually_ge_atTop C)
  have hl₂ := ((Real.tendsto_exp_atTop.comp tendsto_logPrime).const_mul_atTop
    (pow_pos hh 2)).eventually (eventually_ge_atTop (1-δ))
  obtain ⟨p,ps,hc',hp⟩ := (inf.frequently_cofinite.and_eventually (hl₁.and hl₂)).exists

  have lp := logPrime_pos p
  let Y : Box L := ⟨X.band.shift (logPrime p),_,mul_pos hh X.pos⟩
  let d := (1-δ) * lo * X.age * logPrime p
  let z := δ * (1+δ) * X.age * logPrime p
  have hd : 0 ≤ d := (mul_pos (mul_pos (mul_pos dh lh) X.pos) lp).le
  have hzl : δ^2 * X.age * logPrime p = z - Y.age * logPrime p := by
    change _ = z - δ * X.age * _
    unfold z
    ring
  have lower : Y.band.lower = lo * Real.exp (logPrime p) := Real.exp_add ..
  have cr : Cross p 1 X Y 0 d := by
    refine ⟨by norm_num; rfl, (mul_lt_of_lt_one_left X.pos h₁), hd, ?_⟩
    rw [crossDepth, sub_zero, lower, min_eq_left (le_mul_of_one_le_right lh.le
      (Real.one_le_exp lp.le))]
    change d ≤ (X.age - δ * X.age) * _ * _
    exact le_of_eq (by unfold d; ring)
  have zb : d - 0 ≤ Y.lowerDepth p z := by
    rw [sub_zero, Box.lowerDepth, lower, ← hzl,
      max_eq_left (mul_pos (mul_pos (pow_pos hh 2) X.pos) lp).le]
    change 1-δ ≤ δ^2 * Real.exp (logPrime p) at hp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp lh.le) X.pos.le) lp.le).trans_eq ?_
    ring
  have hz : 0 ≤ z := (mul_pos (mul_pos (mul_pos hh (by positivity)) X.pos) lp).le

  have k := sub_le_iff_le_add.mpr (g p ps Y d z δ cr (X.band.shift_len _) hy rfl hc' hz zb)
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hh X.pos) lp)
  refine le_trans (le_of_eq ?_) (k.trans_eq ?_)
  · unfold d
    ring
  · unfold z
    ring


lemma CrossFrame.sharp (test : CrossFrame s X c x y) (inf : s.Infinite) (hc : 0 < c)
    (nn : 0 ≤ y) {τ : ℝ} (ht : X.band.len ≤ τ) :
    x ≤ Real.exp τ * y := by
  have f : Continuous (fun δ => (1-δ) * lo * (x - δ)) :=
    by fun_prop
  have g : Continuous (fun δ => (1+δ) * X.band.upper * y) := by fun_prop
  have h := le_of_tendsto_of_tendsto (f.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    g.continuousWithinAt ?_
  · dsimp only at h
    rw [sub_zero,add_zero,one_mul,one_mul,sub_zero] at h
    refine le_of_mul_le_mul_left (h.trans ?_) X.band.lower_pos
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ nn
    rw [FBand.lower, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (sub_le_iff_le_add'.mp ht)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
      Ioo_mem_nhdsGT (div_pos hc X.pos)] with δ h k
    exact test.approx inf h.1 h.2 ((lt_div_iff₀ X.pos).mp k.2).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
