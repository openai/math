module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Pace estimates

Some asymptotics as `L` increases, and as the integer parameters vary in
the fast filter with fixed L. Includes estimates on the seed dimensions,
degree allowances, etc. where divisibility removes rounding errors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Topology Asymptotics

namespace Pace

/-! ## Outer limits and design parameters -/

theorem tendsto_m : Tendsto m atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))

theorem tendsto_H : Tendsto H atTop atTop :=
  (tendsto_m.atTop_pow (by decide : 0 < 2)).atTop_mul_atTop₀ (tendsto_pow_atTop (by decide))

theorem tendsto_r : Tendsto r atTop atTop :=
  tendsto_pow_atTop (by decide)

theorem tendsto_R : Tendsto R atTop atTop :=
  tendsto_pow_atTop (by decide)

theorem tendsto_depth : Tendsto depth atTop atTop :=
  tendsto_pow_atTop (by decide)

theorem pow_little_m (k : ℕ) :
    (fun L : ℕ => (L : ℝ)^k) =o[atTop] fun L => (m L : ℝ) := by
  simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (by norm_num : 1 < (2:ℝ)))

theorem pow_le_m (k : ℕ) (c : ℝ) :
    ∀ᶠ L : ℕ in atTop, c * (L : ℝ)^k ≤ (m L : ℝ) := by
  filter_upwards [((pow_little_m k).const_mul_left c).eventuallyLE] with L h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h

theorem pow_le_m_nat (k c : ℕ) :
    ∀ᶠ L : ℕ in atTop, c * L^k ≤ m L := by
  filter_upwards [pow_le_m k c] with L h
  exact_mod_cast h

theorem lam_pos (L : ℕ) : 0 < lam L := by
  unfold lam; positivity

theorem lam_le_one (L : ℕ) : lam L ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem lam_small (k : ℕ) :
    Tendsto (fun L => lam L * (m L : ℝ)^k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_m).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (k+1)] with L h
  change lam L * (m L : ℝ)^k ≤ (m L : ℝ)⁻¹
  simp only [lam, m, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← pow_succ, ← pow_mul, sq L]
  apply pow_le_pow_right₀ (by norm_num)
  gcongr

theorem tendsto_lam : Tendsto lam atTop (𝓝 0) := by
  simpa using lam_small 0

theorem lam_poly (k : ℕ) :
    Tendsto (fun L => lam L * (L : ℝ)^k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    (lam_small 1)
  filter_upwards [pow_le_m k 1] with L h
  rw [one_mul] at h
  simpa only [pow_one] using mul_le_mul_of_nonneg_left h (lam_pos L).le

theorem R_pos {L : ℕ} (h : 0 < L) : 0 < R L := pow_pos h _

theorem H_pos {L : ℕ} (h : 0 < L) : 0 < H L := mul_pos (pow_pos (m_pos _) _) (pow_pos h _)

theorem r_pos {L : ℕ} (h : 0 < L) : 0 < r L := pow_pos h _

theorem bend_nonneg (L : ℕ) : 0 ≤ bend L := by
  unfold bend; positivity

theorem bend_mul_H (L : ℕ) : bend L * H L = (R L : ℝ) := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L; simp [H, R]
  · have := H_pos h
    exact div_mul_cancel₀ _ (by positivity)

theorem bend_rule (L : ℕ) :
    bend L * (m L : ℝ)^2 = (L : ℝ)^18 := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L; simp [bend, R]
  · unfold bend R H
    have := m_pos L
    push_cast
    field_simp

theorem bend_small (k : ℕ) :
    Tendsto (fun L => bend L * (L : ℝ)^k * (m L : ℝ)) atTop (𝓝 0) := by
  apply (pow_little_m (18+k)).tendsto_div_nhds_zero.congr
  intro L
  rw [pow_add, ← bend_rule]
  have := m_pos L
  field_simp

theorem tendsto_bend : Tendsto bend atTop (𝓝 0) := by
  apply squeeze_zero bend_nonneg _ (bend_small 0)
  intro L
  simp only [pow_zero, mul_one]
  exact le_mul_of_one_le_right (bend_nonneg _) (by exact_mod_cast m_pos L)

theorem K_pos (L s : ℕ) : 0 < K L s := pow_pos (by decide) _

theorem K_mono (L : ℕ) : Monotone (K L) := by
  intro a b h
  unfold K
  apply Nat.pow_le_pow_right (by decide)
  gcongr

theorem K_succ (L s : ℕ) : K L (s+1) = K L s * 2 ^ (L * R L) := by
  rw [K, K, ← pow_add, add_assoc _ (_ * _) _, add_mul, one_mul]

theorem K_lower {L : ℕ} (h : 0 < L) (s : ℕ) :
    2 ^ (3 * m L * L^2) ≤ K L s ^ r L := by
  rw [K, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.lt_div_mul_add (r_pos h)).le (by
    rw [add_mul, add_mul, one_mul]
    exact Nat.le_add_right ..)

/-- Integral exponent in K. -/
def Kbits (L s : ℕ) := 3 * m L * L^2 / r L + 1 + s * (L * R L)

theorem K_eq (L s : ℕ) : K L s = 2 ^ Kbits L s := rfl

theorem Kbits_upper : ∀ᶠ L in atTop, ∀ s ≤ depth L,
    Kbits L s * r L ≤ 4 * m L * L^2 := by
  filter_upwards [pow_le_m_nat 5 2, pow_le_m_nat 34 2, eventually_ge_atTop 1] with L h₁ h₂ h s hs
  have hb : (1 + s * (L * R L)) * r L ≤ m L := by
    calc
      _ ≤ (1 + depth L * (L * R L)) * r L := by gcongr
      _ = L^5 + L^34 := by unfold depth R r; ring
      _ ≤ _ := by omega
  rw [Kbits, add_assoc, add_mul]
  calc
    _ ≤ 3 * m L * L^2 + m L := Nat.add_le_add (Nat.div_mul_le_self ..) hb
    _ ≤ 3 * m L * L^2 + m L * L^2 := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos h _)) _
    _ = _ := by ring

/-! ## Inner scales -/

variable {L : ℕ} (p : Pace L)

theorem T_le_w (i : Samples L) : p.T ≤ p.w i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.w_lb i)

theorem T_le_D (i : Samples L) : p.T ≤ p.D i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.D_lb i)

theorem D_le_N (i : Samples L) : p.D i ≤ p.N := by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_left _ (p.w_pos _)

theorem w_le_N (i : Samples L) : p.w i ≤ p.N := by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_right _ (p.D_pos _)

theorem D_sep {i j : Samples L} (h : i < j) : p.T * p.D j ≤ p.D i := by
  apply Nat.le_of_mul_le_mul_left _ (p.w_pos i)
  rw [p.N_eq, ← p.N_eq j, ← mul_assoc, mul_comm (p.w _)]
  exact Nat.mul_le_mul_right _ (p.sep h)

theorem D_antitone : Antitone p.D :=
  antitone_iff_forall_lt.mpr fun _ _ h =>
    (Nat.le_mul_of_pos_left _ p.T_pos).trans (p.D_sep h)

theorem w_monotone : Monotone p.w :=
  monotone_iff_forall_lt.mpr fun _ _ h =>
    (Nat.le_mul_of_pos_left _ p.T_pos).trans (p.sep h)

theorem D_le (i : Samples L) : p.D i ≤ p.D 0 := p.D_antitone (Fin.zero_le i)

theorem wD (i : Samples L) : (p.w i : ℝ) * p.D i = p.N := by
  exact_mod_cast p.N_eq i

theorem light_mul : p.light * p.T = p.N :=
  div_mul_cancel₀ _ (by have := p.T_pos; positivity)

theorem light_pos : 0 < p.light := div_pos (by exact_mod_cast p.N_pos) (by exact_mod_cast p.T_pos)

theorem light_le : p.light ≤ p.N :=
  p.light_mul ▸ le_mul_of_one_le_right p.light_pos.le (by exact_mod_cast p.T_pos)

theorem D_light (i : Samples L) : (p.T : ℝ) * p.D i ≤ p.light := by
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast p.T_pos : 0 < (p.T:ℝ))).mp
  rw [p.light_mul]
  rw [mul_right_comm, ← p.wD i]
  have h : p.T * p.T ≤ p.w i :=
    le_trans (by rw [← sq]; exact Nat.pow_le_pow_right p.T_pos (by decide)) (p.w_lb i)
  exact_mod_cast Nat.mul_le_mul_right (p.D i) h

theorem D_le_light (i : Samples L) : (p.D i : ℝ) ≤ p.light :=
  le_trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.T_pos)) (p.D_light i)

theorem T_le_light : (p.T : ℝ) ≤ p.light :=
  (Nat.cast_le.mpr (p.T_le_D 0)).trans (p.D_le_light _)

theorem light_ge_one : 1 ≤ p.light := le_trans (by exact_mod_cast p.T_pos) p.T_le_light

theorem tendsto_w (i : Samples L) : Tendsto (fun p => p.w i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_w _) (tendsto_T _)

theorem tendsto_D (i : Samples L) : Tendsto (fun p => p.D i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_D _) (tendsto_T _)

theorem tendsto_N (L : ℕ) : Tendsto N (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.D_le_N _) (tendsto_D 0)

theorem tendsto_light (L : ℕ) : Tendsto light (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_light) (tendsto_natCast_atTop_atTop.comp (tendsto_T _))

theorem eventually_dvd (L : ℕ) {d : ℕ} (h : 0 < d) :
    ∀ᶠ p in fast L, ∀ i, d ∣ p.D i := by
  filter_upwards [(tendsto_T L).eventually_ge_atTop d] with p hp
  exact p.div h.ne' hp

theorem little_fast {f g : Pace L → ℝ} (hn : ∀ p, 0 ≤ f p)
    (h : ∀ p, (p.T : ℝ) * f p ≤ g p) : f =o[fast L] g := by
  rw [isLittleO_iff_nat_mul_le]
  intro n
  filter_upwards [(tendsto_T L).eventually_ge_atTop n] with p hp
  rw [Real.norm_of_nonneg (hn p)]
  exact le_trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hn p)) (h p))
    (le_abs_self _)

theorem D_little {i j : Samples L} (h : i < j) :
    (fun p => (p.D j : ℝ)) =o[fast L] fun p => (p.D i : ℝ) :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => by exact_mod_cast p.D_sep h)

theorem w_little {i j : Samples L} (h : i < j) :
    (fun p => (p.w i : ℝ)) =o[fast L] fun p => (p.w j : ℝ) :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => by exact_mod_cast p.sep h)

theorem D_little_light (i : Samples L) :
    (fun p => (p.D i : ℝ)) =o[fast L] light :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => p.D_light i)

theorem light_little (L : ℕ) : light =o[fast L] fun p => (p.N : ℝ) :=
  little_fast (fun p => p.light_pos.le) (fun p => by rw [mul_comm, light_mul])

theorem const_little_light (L : ℕ) (c : ℝ) : (fun _ => c) =o[fast L] light :=
  isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono (fun _ => le_abs_self _) (tendsto_light L)))

theorem log_N_little (L : ℕ) : (fun p => Real.log p.N) =o[fast L] light := by
  apply IsBigO.trans_isLittleO _
    ((Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_light L)).const_mul_left 2)
  apply isBigO_of_le
  intro p
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast p.N_pos))]
  apply le_trans _ (le_abs_self _)
  change Real.log p.N ≤ 2 * Real.log p.light
  rw [two_mul, ← Real.log_mul p.light_pos.ne' p.light_pos.ne']
  exact Real.log_le_log (by exact_mod_cast p.N_pos) (by
    rw [← light_mul]
    exact mul_le_mul_of_nonneg_left p.T_le_light p.light_pos.le)

theorem little_light_bound {f : Pace L → ℝ} (h : f =o[fast L] light)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ p in fast L, f p ≤ c * p.light := by
  filter_upwards [h.bound hc] with p hp
  rw [Real.norm_of_nonneg p.light_pos.le] at hp
  exact (le_abs_self _).trans hp

theorem D_tail_little (i : Samples L) :
    (fun p => ∑ j ∈ Finset.Ioi i, (p.D j : ℝ)) =o[fast L] fun p => (p.D i : ℝ) :=
  by
    have h : (∑ j ∈ Finset.Ioi i, fun p : Pace L => (p.D j : ℝ)) =
        (fun p => ∑ j ∈ Finset.Ioi i, (p.D j : ℝ)) := by
      funext p
      exact Finset.sum_apply _ _ _
    rw [← h]
    exact IsLittleO.sum (A := fun j (p : Pace L) => (p.D j : ℝ))
      (s := Finset.Ioi i) (fun _ hj => D_little (Finset.mem_Ioi.mp hj))

theorem D_tail_le (L : ℕ) (c : ℝ) :
    ∀ᶠ p in fast L, ∀ i, c * ∑ j ∈ Finset.Ioi i, (p.D j : ℝ) ≤ (p.D i : ℝ) := by
  rw [eventually_all]
  intro i
  filter_upwards [((D_tail_little i).const_mul_left c).eventuallyLE] with p hp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hp
  exact (le_abs_self _).trans hp

/-! ## Sub-light costs

A convenient way to compose dimension and height estimates of the
form exp(o(light)).
-/

def Sublight (f : Pace L → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in fast L, |f p| ≤ Real.exp (ε * p.light)

namespace Sublight

variable {f g : Pace L → ℝ}

theorem bound (hf : Sublight f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in fast L, f p ≤ Real.exp (ε * p.light) := by
  filter_upwards [hf ε hε] with p hp
  exact (le_abs_self _).trans hp

theorem bound_one (hf : Sublight f) :
    ∀ᶠ p in fast L, f p ≤ Real.exp p.light := by
  simpa only [one_mul] using hf.bound zero_lt_one

theorem mono' (hf : Sublight f) (h : ∀ᶠ p in fast L, |g p| ≤ f p) : Sublight g := by
  intro ε hε
  filter_upwards [hf.bound hε, h] with p hf hg
  exact hg.trans hf

theorem mono (hf : Sublight f) (hn : ∀ p, 0 ≤ g p) (h : ∀ p, g p ≤ f p) : Sublight g :=
  hf.mono' (Eventually.of_forall fun p => (abs_of_nonneg (hn p)).trans_le (h p))

theorem congr (hf : Sublight f) (h : ∀ p, f p = g p) : Sublight g :=
  (funext h) ▸ hf

theorem exp (h : f =o[fast L] light) : Sublight (fun p => Real.exp (f p)) := by
  intro ε hε
  filter_upwards [little_light_bound h hε] with p hp
  simpa only [Real.abs_exp] using Real.exp_le_exp.mpr hp

theorem const (c : ℝ) : Sublight (fun _ : Pace L => c) :=
  (exp (const_little_light L |c|)).mono'
    (Eventually.of_forall fun _ => le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

theorem mul (hf : Sublight f) (hg : Sublight g) : Sublight (fun p => f p * g p) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with p hp hq
  rw [abs_mul]
  apply le_trans (mul_le_mul hp hq (abs_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← add_mul, add_halves]

theorem abs_max (hf : Sublight f) (hg : Sublight g) :
    Sublight (fun p => max |f p| |g p|) := by
  intro ε hε
  filter_upwards [hf _ hε, hg _ hε] with p hp hq
  rw [abs_of_nonneg (by positivity : 0 ≤ max |f p| |g p|)]
  exact max_le hp hq

theorem add (hf : Sublight f) (hg : Sublight g) : Sublight (fun p => f p + g p) := by
  apply ((const 2).mul (hf.abs_max hg)).mono'
  exact Eventually.of_forall fun p => le_trans (abs_add_le ..) (by
    rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))

theorem pow (hf : Sublight f) (k : ℕ) : Sublight (fun p => f p ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const (L := L) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

theorem prod {ι : Type*} {f : Pace L → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Sublight (fun p => f p i)) : Sublight (fun p => ∏ i ∈ s, f p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (L := L) 1
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)

theorem sum {ι : Type*} {f : Pace L → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Sublight (fun p => f p i)) : Sublight (fun p => ∑ i ∈ s, f p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (L := L) 0
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

theorem const_pow {n : Pace L → ℕ} (h : (fun p => (n p : ℝ)) =o[fast L] light) (c : ℝ) :
    Sublight (fun p => c ^ n p) := by
  apply (exp (h.const_mul_left |c|)).mono'
  refine Eventually.of_forall fun p => ?_
  rw [abs_pow, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)) _

theorem nat_mono {n : Pace L → ℕ} {g : Pace L → ℕ} (h : Sublight (fun p => (n p : ℝ)))
    (b : ∀ p, g p ≤ n p) : Sublight (fun p => (g p : ℝ)) :=
  h.mono (fun _ => Nat.cast_nonneg _) (fun p => Nat.cast_le.mpr (b p))

end Sublight

theorem N_sublight (L : ℕ) : Sublight (fun p : Pace L => (p.N : ℝ)) :=
  (Sublight.exp (log_N_little L)).congr fun p => Real.exp_log (by exact_mod_cast p.N_pos)

theorem D_sublight (i : Samples L) : Sublight (fun p => (p.D i : ℝ)) :=
  (N_sublight L).nat_mono (fun p => p.D_le_N i)

end Pace

/-! ## Rounding and growth -/

namespace Seed

open Pace
variable {L : ℕ} (p : Pace L)

structure Rounded : Prop where
  extra_eq (i) : (extra p i : ℝ) = lam L * p.D i
  growth_eq (s i) : (growth p s i : ℝ) = (lam L + s * (lam L)^2) * p.D i
  slowGrowth_eq (i) : (slowGrowth p i : ℝ) = (lam L)^5 * slowLen p i

theorem rounded (L : ℕ) : ∀ᶠ p in fast L, Rounded p := by
  have h : 0 < (2 : ℕ) ^ (L^2) := by positivity
  filter_upwards [eventually_dvd L h, eventually_dvd L (pow_pos h 2),
    eventually_dvd L (pow_pos h 5)] with p h1 h2 h5
  have he (i) : (extra p i : ℝ) = lam L * p.D i := by
    rw [extra, Nat.cast_div_charZero (h1 i), lam]
    push_cast
    ring
  constructor
  · exact he
  · intro s i
    rw [growth, Nat.cast_add, he, Nat.cast_mul, Nat.cast_div_charZero (h2 i), lam]
    push_cast
    rw [inv_pow]
    ring
  · intro i
    have dv : ((2 ^ (L^2))^5) ∣ slowLen p i := dvd_mul_of_dvd_right (h5 i) _
    rw [slowGrowth, Nat.cast_div_charZero dv, lam]
    push_cast
    rw [inv_pow]
    ring

theorem Rounded.Dplus_eq {p : Pace L} (h : Rounded p) (i) :
    (Dplus p i : ℝ) = (1 + lam L) * p.D i := by
  rw [Dplus, Nat.cast_add, h.extra_eq]
  ring

theorem extra_le (i) : extra p i ≤ p.D i := Nat.div_le_self ..

theorem Dplus_le (i) : Dplus p i ≤ 2 * p.D i := by
  rw [Dplus, two_mul]
  exact Nat.add_le_add_left (extra_le ..) _

theorem D_le_Dplus (i) : p.D i ≤ Dplus p i := Nat.le_add_right ..

theorem Dplus_pos (i) : 0 < Dplus p i := (p.D_pos i).trans_le (D_le_Dplus ..)

theorem slowLen_pos (i) : 0 < slowLen p i := mul_pos (pow_pos (m_pos _) _) (p.D_pos i)

theorem slowGrowth_le (i) : slowGrowth p i ≤ slowLen p i := Nat.div_le_self ..

theorem growth_mono {s t : ℕ} (h : s ≤ t) (i) : growth p s i ≤ growth p t i := by
  unfold growth; gcongr

theorem extra_le_growth (s i) : extra p i ≤ growth p s i := Nat.le_add_right ..

theorem growth_le (s i) : growth p s i ≤ (1+s) * p.D i := by
  rw [growth, add_mul, one_mul]
  exact Nat.add_le_add (extra_le ..) (Nat.mul_le_mul_left _ (Nat.div_le_self ..))

theorem eventually_growth :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s ≤ depth L, ∀ i,
      growth p s i ≤ 2 * extra p i := by
  filter_upwards [(lam_poly 8).eventually (ge_mem_nhds zero_lt_one)] with L h
  filter_upwards [rounded L] with p hp s hs i
  apply le_trans (growth_mono p hs i)
  rw [← Nat.cast_le (α := ℝ), hp.growth_eq, Nat.cast_mul,
    hp.extra_eq, ← mul_assoc (↑(2:ℕ) : ℝ), depth]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (lam_pos L).le]

theorem tendsto_slowLen (i : Samples L) :
    Tendsto (fun p => slowLen p i) (fast L) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (pow_pos (m_pos L) _)) (tendsto_D i)

theorem tendsto_extra (i : Samples L) :
    Tendsto (fun p => extra p i) (fast L) atTop :=
  Tendsto.comp (map_div_atTop_eq_nat (2 ^ (L^2)) (by positivity)).le (tendsto_D i)

theorem tendsto_slowGrowth (i : Samples L) :
    Tendsto (fun p => slowGrowth p i) (fast L) atTop :=
  Tendsto.comp (map_div_atTop_eq_nat ((2 ^ (L^2)) ^ 5) (by positivity)).le (tendsto_slowLen i)

/-! ## Seed dimensions -/

theorem slowLen_little_light (i : Samples L) :
    (fun p => (slowLen p i : ℝ)) =o[fast L] light := by
  simpa only [slowLen, Nat.cast_mul] using (D_little_light i).const_mul_left (↑(m L ^ 100) : ℝ)

theorem slowLen_sublight (i : Samples L) : Sublight (fun p => (slowLen p i : ℝ)) := by
  simp only [slowLen, Nat.cast_mul]
  exact (Sublight.const _).mul (D_sublight i)

theorem slowGrowth_sublight (i : Samples L) : Sublight (fun p => (slowGrowth p i : ℝ)) :=
  (slowLen_sublight i).nat_mono (fun p => slowGrowth_le p i)

theorem extra_sublight (i : Samples L) : Sublight (fun p => (extra p i : ℝ)) :=
  (D_sublight i).nat_mono (fun p => extra_le p i)

theorem Dplus_sublight (i : Samples L) : Sublight (fun p => (Dplus p i : ℝ)) := by
  simp only [Dplus, Nat.cast_add]
  exact (D_sublight i).add (extra_sublight i)

theorem growth_sublight (s) (i : Samples L) : Sublight (fun p => (growth p s i : ℝ)) := by
  refine Sublight.nat_mono ?_ (fun p => growth_le p s i)
  simp only [Nat.cast_mul]
  exact (Sublight.const _).mul (D_sublight i)

theorem orders_sublight {g e : Pace L → ℕ}
    (hg : Sublight (fun p => (g p : ℝ))) (he : Sublight (fun p => (e p : ℝ))) :
    Sublight (fun p => (Fintype.card (Orders (g p) (e p)) : ℝ)) := by
  refine Sublight.nat_mono ?_ (fun p => Fintype.card_le_of_embedding Orders.bound)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (hg.add (Sublight.const 1)).mul ((hg.add he).add (Sublight.const 1))

theorem cellOps_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (CellOps p s) : ℝ)) := by
  simp only [CellOps, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod]
  refine (Sublight.const _).mul ?_
  apply Sublight.prod
  exact fun i _ => orders_sublight (growth_sublight s i) (extra_sublight i)

theorem scalar_A_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).A : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => D_sublight i)

theorem scalar_B_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).B : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Nat.cast_prod]
  exact Sublight.prod (fun _ _ => cellOps_sublight L s)

theorem scalar_C_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).C : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => Dplus_sublight i)

theorem scalar_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).Idx : ℝ)) := by
  simp only [Shape.Idx, Fintype.card_prod, Nat.cast_mul]
  exact (Sublight.const _).mul ((scalar_A_sublight L s).mul
    ((scalar_B_sublight L s).mul (scalar_C_sublight L s)))

variable (d : Type) [Fintype d]

theorem simplex_sublight {n : Pace L → ℕ} (hn : Sublight (fun p => (n p : ℝ))) :
    Sublight (fun p => (Fintype.card (Simplex d (n p)) : ℝ)) := by
  simp only [Simplex.card]
  refine Sublight.nat_mono ?_ (fun p => Nat.choose_le_pow _ _)
  simp only [Nat.cast_pow, Nat.cast_add]
  exact (hn.add (Sublight.const _)).pow _

theorem slowMono_sublight (L : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (SlowMono p d) : ℝ)) := by
  simp only [SlowMono, Fintype.card_pi, Nat.cast_prod]
  exact Sublight.prod (fun i _ => simplex_sublight d (slowLen_sublight i))

theorem slowOps_sublight (L : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (SlowOps p d) : ℝ)) := by
  simp only [SlowOps, Fintype.card_pi, Fintype.card_prod, Nat.cast_prod, Nat.cast_mul]
  apply Sublight.prod
  intro i _
  have h := simplex_sublight d (slowGrowth_sublight i)
  exact h.mul h

theorem eventually_bundle_card (L : ℕ) :
    ∀ᶠ p in fast L, ∀ b : Bundle, b.Small p →
      (Fintype.card (b.shape p d).Idx : ℝ) ≤ Real.exp (0.05 * p.light) := by
  have h := ((slowMono_sublight d L).pow 2).mul (slowOps_sublight d L)
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 0.01)] with p hp b hb
  simp only [Bundle.shape, Shape.Idx, Fintype.card_prod, Nat.cast_mul]
  have hw : 1 ≤ (Fintype.card b.W : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := b.W)
  calc
    _ = ((Fintype.card (SlowMono p d) : ℝ)^2 * Fintype.card (SlowOps p d)) *
          ((Fintype.card b.A : ℝ)^4 * (Fintype.card b.W : ℝ)^2) := by ring
    _ ≤ Real.exp (0.01 * p.light) *
          ((Fintype.card b.A : ℝ)^4 * (Fintype.card b.W : ℝ)^4) := by gcongr; decide
    _ ≤ Real.exp (0.01 * p.light) * Real.exp (p.light / 100) ^ 4 := by
      rw [← mul_pow]
      gcongr
      exact hb
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-! ## Heights -/

variable {S : Type} [SeminormedCommRing S] [NormOneClass S]

theorem norm_pascal {x : S} {c : ℝ} (hc : 1 ≤ c) (hx : ‖x‖ ≤ c) (k i : ℕ) :
    ‖pascal x k i‖ ≤ (2*c)^i := by
  rw [pascal, ← nsmul_eq_mul, mul_pow]
  apply le_trans norm_nsmul_le
  apply mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow i k) _ (norm_nonneg _) (by positivity)
  exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg x) hx _).trans
    (pow_le_pow_right₀ hc (Nat.sub_le ..)))

theorem norm_op {x : S} {c : ℝ} (hc : 1 ≤ c) (hx : ‖x‖ ≤ c) (a b k i : ℕ) :
    ‖op x a b k i‖ ≤ (4*c)^i := by
  rw [op]
  split
  · by_cases h : k-b+a ≤ i
    · rw [← nsmul_eq_mul, show 4*c = 2 * (2*c) by ring, mul_pow]
      apply le_trans norm_nsmul_le
      exact mul_le_mul
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) h))
        (norm_pascal hc hx _ _) (norm_nonneg _) (by positivity)
    rw [pascal, Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero, norm_zero]
    positivity
  · rw [norm_zero]; positivity

omit [NormOneClass S] in
theorem norm_step {s : ℕ} {x : Vars L → S} {c : ℝ} (hx : ∀ v, ‖x v‖ ≤ c)
    (z : Offset L s) (i : Samples L) :
    ‖step x z i‖ ≤ r L * (K L s * c) := by
  unfold step
  calc
    _ ≤ ∑ _l : Lane L, (K L s * c : ℝ) := by
      apply norm_sum_le_of_le
      intro l _
      rw [← zsmul_eq_mul]
      have hz : ‖(z l).val‖ ≤ (K L s : ℝ) := by
        rw [Int.norm_eq_abs, abs_le]
        exact_mod_cast (show -(K L s : ℤ) ≤ (z l).val ∧ (z l).val ≤ (K L s : ℤ) from (z l).property)
      exact (norm_zsmul_le ..).trans (mul_le_mul hz (hx _) (norm_nonneg _) (by positivity))
    _ = _ := by simp [Lane]

theorem prod_norm_bound {ι : Type*} {f : ι → S} {b : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, ‖f i‖ ≤ b i) :
    ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (norm_mul_le ..).trans
      (mul_le_mul h.1 (ih h.2) (norm_nonneg _) ((norm_nonneg _).trans h.1))

def scalarHeight (s : ℕ) (c : ℝ) : ℝ :=
  ∏ _j : Cells L, ∏ i, (4 * max 1 (r L * (K L s * c))) ^ p.D i

theorem scalarHeight_sublight (L s : ℕ) (c : ℝ) :
    Sublight (fun p : Pace L => scalarHeight p s c) := by
  apply Sublight.prod
  intro _ _
  exact Sublight.prod (fun i _ => Sublight.const_pow (D_little_light i) _)

theorem norm_scalarAt {x : Vars L → S} {c : ℝ} (hx : ∀ v, ‖x v‖ ≤ c)
    (s : ℕ) (z : (scalarShape p s).Idx) :
    ‖scalarAt p s x z‖ ≤ scalarHeight p s c := by
  unfold scalarAt scalarHeight
  dsimp only
  apply prod_norm_bound
  intro j _
  apply prod_norm_bound
  intro i _
  exact le_trans
    (norm_op (le_max_left 1 _) ((norm_step hx ..).trans (le_max_right ..)) _ _ _ _)
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
      (z.2.1 j i).isLt.le)

def slowHeight : ℝ :=
  ∏ i, ∏ _j : d, (4 : ℝ) ^ slowLen p i

theorem slowHeight_sublight (L : ℕ) : Sublight (fun p : Pace L => slowHeight p d) := by
  apply Sublight.prod
  intro i _
  exact Sublight.prod (fun _ _ => Sublight.const_pow (slowLen_little_light i) _)

theorem norm_slow (b : SlowOps p d) (k i : SlowMono p d) :
    ‖(slow b k i : S)‖ ≤ slowHeight p d := by
  apply prod_norm_bound
  intro a _
  apply prod_norm_bound
  intro j _
  apply le_trans (norm_op (le_refl 1) (by simp) _ _ _ _)
  rw [mul_one]
  exact pow_le_pow_right₀ (by norm_num) ((i a).le j)

theorem norm_bundle (b : Bundle) (z) :
    ‖b.tensorOver p d S z‖ ≤ slowHeight p d := by
  unfold Bundle.tensorOver
  dsimp only
  split
  · apply norm_slow
  · rw [norm_zero]
    unfold slowHeight
    positivity

end Seed
end OAI.NumberTheory.Transcendence.CurvePeriods
