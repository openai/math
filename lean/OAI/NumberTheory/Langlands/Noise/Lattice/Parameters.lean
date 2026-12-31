module

public import OAI.NumberTheory.Langlands.Noise.Round
public import OAI.NumberTheory.Langlands.Noise.Cloud
public import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.Noise.Mass
import OAI.Tactic.Langlands.Rapid.Gen.Rapid

/-!
# Numeric scales in the lattice construction

All radii are exponential.

* `B`: basic large parameter; errors ≪ 1/B.
* `R U`: active and inactive chart step sizes; much larger than noise width,
  but even after expansion by powers of B the small box injects into words.
* `T`: bounds isotropic size of errors and of typical noise at left endpoint;
  the number of such lifts is negligible on log scale.
* `m`: steps for peeling (a power of B).
* `g`: side length of active grid for many low-energy terms at right endpoint.
* `v`: list bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open ArithmeticGeometry.Langlands

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Real (exp)
open Cloud

structure Scale where
  B : ℝ
  R : ℝ
  U : ℝ
  T : ℝ
  m : ℕ
  g : ℕ
  v : ℕ

variable (E K)

-- Split into parts to spread elaboration work.

@[mk_iff basic_iff]
structure Basic (k n : ℕ) (s : Scale) : Prop where
  b : 64 ≤ s.B
  dim : (n : ℝ) ≤ s.B
  coeff : bound k ≤ s.B
  reach_le : reach k ≤ s.B
  haze_le : s.B⁻¹ ≤ haze k
  r : s.B ≤ s.R
  u : s.B ≤ s.U
  t : s.B^30 * s.U ≤ s.T
  v_one : 1 ≤ (s.v : ℝ)
  lists : (s.v : ℝ)^4 ≤ (listSize k : ℝ)
  cost : exp 1 * (s.v : ℝ)^n ≤ exp (budget k)
  ml : s.B^6 ≤ s.m
  mh : 2 * (s.m : ℝ) ≤ s.B^10

@[mk_iff sizes_iff]
structure Sizes (k : ℕ) (s : Scale) : Prop where
  inj : s.B ^ finrank ℚ E *
      ((s.B^30 * s.R)^2 * (s.B^30 * s.U)^finrank ℚ E) < Nat.card (Word K k)
  cell : (2 * s.B^2 * s.T + 1)^finrank ℚ E ≤ (s.v : ℝ)
  grid : (Nat.card (Word K k) : ℝ) ≤ s.v * (s.g : ℝ)^2
  step : s.B + 6 * s.B * s.g ≤ s.R
  grid_low : (s.B + 6 * s.B * s.g) * s.B^40 ≤ exp (right K k - stretch k)

@[mk_iff widths_iff]
structure Widths (k n : ℕ) (s : Scale) : Prop where
  left_min : s.B^100 ≤ exp (left k - stretch k)
  left_max : s.B^40 * exp (left k + stretch k) ≤ s.T
  max_act : s.B^40 * exp (right K k) ≤ s.R
  mass_lt : mass K k < s.B
  tail₁ : (Nat.card (Word K k) : ℝ)^n * exp (-((k:ℝ)^2)) ≤ (s.B^6)⁻¹
  tail₂ : (k:ℝ)^2 ≤ s.B

structure Numeric (k n : ℕ) (s : Scale) : Prop
    extends Basic k n s, Sizes E K k s, Widths K k n s

variable {E K}

/-- All numeric assumptions at fixed k. -/
structure Params (S : Setup E K) (k D n : ℕ) extends Scale where
  h : Numeric E K k n toScale
  den : Den k D
  rnd : Rounder S B
  d : ℕ
  d_pos : 0 < d
  d_le : (d : ℝ) ≤ B
  dvd {i} : Level k i → D ^ i ∣ d
  width_le {i} : Level k i → B^40 * (B^40)^(i+1) ≤ U

open Filter

variable (K)

private def scale (k : ℕ) : Scale where
  B := exp ((k : ℝ) ^ (0.875 : ℝ))
  R := exp (mass K k / 2 - (k : ℝ) ^ (0.899 : ℝ))
  U := exp ((k : ℝ) ^ (0.89 : ℝ))
  T := exp ((k : ℝ) ^ (0.91 : ℝ))
  m := ⌊exp (8 * (k : ℝ) ^ (0.875 : ℝ))⌋₊
  g := ⌊exp (mass K k / 2 - (k : ℝ) ^ (0.91 : ℝ))⌋₊
  v := ⌊exp ((k : ℝ) ^ (0.915 : ℝ))⌋₊

private lemma card_exp (k : ℕ) : (Nat.card (Word K k) : ℝ) = exp (mass K k) :=
  (Real.exp_log (by exact_mod_cast Nat.card_pos)).symm

private lemma basic (n) : ∀ᶠ k in atTop, Basic k n (scale K k) := by
  have := massUnit_pos K
  simp only [mass_linear, basic_iff, scale, bound, reach, stretch, haze, listSize,
    budget, eventually_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> eventual_growth

variable (E) in
private lemma sizes : ∀ᶠ k in atTop, Sizes E K k (scale K k) := by
  have := massUnit_pos K
  simp only [sizes_iff, scale, card_exp, right, stretch, left, mass_linear, eventually_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> eventual_growth

private lemma widths (n) : ∀ᶠ k in atTop, Widths K k n (scale K k) := by
  have := massUnit_pos K
  simp only [widths_iff, scale, card_exp, right, stretch, left, mass_linear, eventually_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> eventual_growth

variable {K}

lemma parameters (S : Setup E K) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ D, Den k D → Nonempty (Params S k D n) := by
  obtain ⟨C, hC⟩ := rounders S
  have rnd : ∀ᶠ k in atTop, max 1 C ≤ (scale K k).B := by
    have : 0 < max 1 C := by positivity
    simp only [scale]
    eventual_growth
  have d : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ (0.001 : ℝ) * (k : ℝ) ^ (0.87 : ℝ) ≤ (k : ℝ) ^ (0.875 : ℝ) := by
    eventual_growth
  have w : ∀ᶠ k : ℕ in atTop,
      40 * (k : ℝ) ^ (0.875 : ℝ) + ((k : ℝ) ^ (0.001 : ℝ) + 1) *
        (40 * (k : ℝ) ^ (0.875 : ℝ)) ≤ (k : ℝ) ^ (0.89 : ℝ) := by
    eventual_growth
  filter_upwards [basic K n, sizes E K, widths K n, rnd, d, w] with k hb hs hw hr hd hw' D hD
  let l := ⌊(k : ℝ) ^ (0.001 : ℝ)⌋₊
  obtain ⟨r⟩ := hC _ ((le_max_right ..).trans hr)
  refine ⟨⟨_, ⟨hb, hs, hw⟩, hD, r, D ^ l, pow_pos hD.pos _, ?_,
    fun hi ↦ pow_dvd_pow _ (Nat.le_floor hi), ?_⟩⟩
  · rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hD.le l).trans ?_
    rw [bound, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
      (Nat.floor_le (by positivity)) (by positivity)).trans hd)
  · intro i hi
    simp only [scale, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    exact le_trans (by gcongr; exact hi) hw'

namespace Params

variable {S : Setup E K} {k D n : ℕ} (p : Params S k D n)

lemma bp : 0 < p.B := lt_of_lt_of_le (by norm_num) p.h.b

lemma b1 : 1 ≤ p.B := (by norm_num : (1 : ℝ) ≤ 64).trans p.h.b

lemma rp : 0 < p.R := p.bp.trans_le p.h.r

lemma up : 0 < p.U := p.bp.trans_le p.h.u

lemma tp : 0 < p.T := (mul_pos (pow_pos p.bp _) p.up).trans_le p.h.t

lemma vp : 0 < p.v := by exact_mod_cast p.h.v_one

lemma gp : 0 < p.g := by
  by_contra! h
  have := p.h.grid
  rw [h.antisymm (Nat.zero_le _)] at this
  simp at this

/-- Inactive noise width. -/
def width (i : ℕ) := (p.B ^ 40) ^ (i+1)

lemma width_lo (i) : p.B^40 ≤ p.width i :=
  le_self_pow₀ (one_le_pow₀ p.b1) (by omega)

lemma width_hi {i} (hi : Level k i) : p.B^40 * p.width i ≤ p.U := p.width_le hi

lemma width_pos (i) : 0 < p.width i := pow_pos (pow_pos p.bp _) _

lemma width_step {i j : ℕ} (h : i < j) : p.B^40 * p.width i ≤ p.width j := by
  unfold width
  rw [← pow_succ']
  exact pow_le_pow_right₀ (one_le_pow₀ p.b1) (by omega)

lemma lists : p.v ^ 4 ≤ listSize k := by exact_mod_cast p.h.lists

lemma growth_margin :
    (Nat.card (Word K k) : ℝ) < (1 + (p.B^4)⁻¹) ^ p.m := by
  rw [card_exp]
  have h : exp ((p.B^4)⁻¹/2) ≤ 1 + (p.B^4)⁻¹ := by
    have lo : 0 < (p.B^4)⁻¹ := inv_pos.mpr (pow_pos p.bp _)
    have hi : (p.B^4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.b1)
    apply (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (Real.exp_pos _).le h p.m)
  rw [← Real.exp_nat_mul, Real.exp_lt_exp]
  refine p.h.mass_lt.trans_le ?_
  growth [p.h.b, p.h.ml]

lemma tail : (Nat.card (Word K k) : ℝ)^n * exp (-p.B) ≤ (p.B^6)⁻¹ :=
  le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg p.h.tail₂))
    (by positivity)) p.h.tail₁

end Params

end OAI.NumberTheory.Langlands.Noise.Lattice
