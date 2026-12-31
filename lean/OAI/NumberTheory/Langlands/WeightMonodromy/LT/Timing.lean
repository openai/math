module

public import OAI.NumberTheory.Langlands.SampleSet
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Remainder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Detector timing

The finite detector rule and the choice of clocks to use with it.
`Startup`: windows for small powers, available at appropriate
early radii. `Returns`: windows testing large powers, available on
return to a late range. Their combination yields the double
recognition necessary to tighten recurrence relations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open _root_.Filter Real Polynomial Word

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (c : Codec E K) (f : FinPlace F → K)

/-- A budget in a log window, allows total missing mass `miss`. -/
def Season (t w den num miss : ℝ) : Prop :=
  ∃ U, missingMass U t w ≤ miss ∧
    ∀ v ∈ U, v.q = v.p.val → |log v.q - t| ≤ w → Cheap c (f v) den num

/-- Early seasons: tiny center and budgets compared with an
arbitrary large clock. -/
def Startup : Prop :=
  ∀ ε, 0 < ε → ∀ A, 1 ≤ A → ∀ B : ℝ,
    ∀ᶠ t : ℝ in atTop, ∃ y, B * log t ^ 8 ≤ y ∧ y ≤ ε*t ∧ Season c f y A (ε*t) (ε*t) ε

/-- Late seasons: polynomial numerator budget and tiny denominator
budget. Optional archimedean rate control (constraints `S`). -/
def Returns (δ : ℝ) (S : Set ℝ) : Prop :=
  ∃ (p : ℕ) (M : ℝ), 1 ≤ p ∧ 0 ≤ M ∧ (∀ s ∈ S, s ≤ M) ∧
    ∀ ε, 0 < ε → ∀ A, ∃ t w D, A ≤ w ∧ 3*w ≤ t ∧ 0 ≤ D ∧ D ≤ t^p ∧
      (∀ s ∈ S, ∀ x, |x-t| ≤ w → D ≤ s*x + ε*t) ∧ Season c f t w (ε*t) D (δ * (2*w))

variable (μ : K[X]) (q δ C : ℝ)

/-- Common settings for the detector tests. -/
structure Warm (n b : ℕ) (y L : ℝ) : Prop where
  depth : b ≤ n
  large : C + log n ^ 2 ≤ b
  low : log n ^ 8 ≤ y
  high : y + C ≤ n
  pos : 0 ≤ L
  cheap : C * L ≤ b
  start : Season c f y C L L (1/C)

/-- Collisions for the entire tail. -/
def Seen (n k : ℕ) (d e : ℝ) : Prop :=
  ∀ i, Collision c (red n (tailCoeff μ k i)) d e

/-- Finite detector `Rule`. `q` the log stride (log residue cardinal).
Warmup detects fixed shifts of small degree. In a later season
one detects a shift to that season. -/
structure Rule : Prop where
  safe : 1 ≤ C
  fixed {n b y L} (warm : Warm c f C n b y L) :
    L + C*b < n * log c.base →
    ∀ k ≤ μ.natDegree, Seen c μ n k (C*b) (L + C*b)

  moving {n b y L} (warm : Warm c f C n b y L)
      {t w D : ℝ} (season : Season c f t w L D (δ * (2*w))) :
    C ≤ w → y + w ≤ t → t + w ≤ n → 0 ≤ D → D + C*b < n * log c.base →
    ∃ k : ℕ, |(y+k*q) - t| ≤ w ∧ Seen c μ n k (C*b) (D + C*b)

variable {c f μ q δ C} {S : Set ℝ}

private theorem tiny (C ε : ℝ) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1/C ∧ a ≤ ε ∧ C*a ≤ b ∧ 2*b ≤ 1 ∧ 2*C*b ≤ ε := by
  let b := min (1/2) (ε/(2*C))
  refine ⟨min (1/C) (min ε (b/C)), b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · exact min_le_left ..
  · simp
  · rw [← le_div_iff₀' (by positivity)]; simp
  · linarith [show b ≤ 1/2 from min_le_left ..]
  · rw [← le_div_iff₀' (by positivity)]
    exact min_le_right ..

open Asymptotics in
theorem slow_log (p : ℕ) (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, A * log t ^ p ≤ b*t := by
  have slow := (isLittleO_log_rpow_rpow_atTop p (show (0:ℝ)<1 from zero_lt_one)).const_mul_left A
  filter_upwards [slow.bound hb, eventually_ge_atTop 0] with t ht tp
  apply le_trans (le_abs_self _)
  simpa [abs_of_nonneg tp] using ht

/-- A warmup at any polynomial clock. -/
private theorem warmup (h : Startup c f) (hc : 1 ≤ C) (p : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ε ∧ ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, t ≤ n → ↑n ≤ t^p →
      ∃ b y, Warm c f C n b y (a*t) ∧ y ≤ ε*t ∧ C*b ≤ ε*t := by
  obtain ⟨a, z, ha, ac, ae, az, hz, ze⟩ := tiny C ε hc he
  have az' : a ≤ z := (le_mul_of_one_le_left ha.le hc).trans az
  have zp := ha.trans_le az'
  refine ⟨a, ha, ae, ?_⟩
  filter_upwards [h a ha C hc ((p:ℝ)^8), eventually_ge_atTop 1,
    slow_log 2 ((p:ℝ)^2) (half_pos zp), slow_log 0 C (half_pos zp)]
    with t hs tp hs₂ hs₀ n tl nu
  simp only [pow_zero, mul_one] at hs₀
  have cp := zero_lt_one.trans_le hc
  have tn := zero_lt_one.trans_le tp
  have logs (r : ℕ) : log n ^ r ≤ (p:ℝ)^r * log t ^ r := by
    rw [← mul_pow, ← log_pow]
    exact pow_le_pow_left₀ (log_nonneg (tp.trans tl))
      (log_le_log (tn.trans_le tl) nu) _
  obtain ⟨y, yl, yu, U, um, ug⟩ := hs
  let b := ⌈z*t⌉₊
  have bl : z*t ≤ b := Nat.le_ceil _
  have bu : (b:ℝ) ≤ 2*z*t := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have ut := (mul_le_of_le_one_left tn.le hz).trans tl
  refine ⟨b, y, ⟨by exact_mod_cast bu.trans ut, ?_, (logs 8).trans yl, ?_, by positivity,
    ?_, U, um.trans ac, ug⟩, yu.trans (by gcongr), ?_⟩
  · linarith [logs 2]
  · linarith [mul_le_mul_of_nonneg_right az' tn.le]
  · rw [← mul_assoc]
    exact le_trans (by gcongr) bl
  · linear_combination C*bu + t*ze

private theorem fixed_shift (r : Rule c f μ q δ C) (early : Startup c f)
    (k) (hk : k ≤ μ.natDegree) :
    ∀ᶠ n : ℕ in atTop,
      Seen c μ (n+n) k (n * log c.base / 2) (n * log c.base / 2) := by
  have pos := log_pos c.one_lt_base
  obtain ⟨a, _, ae, h⟩ := warmup early r.safe 2 (log c.base / 4) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 2] with n hs hn
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b, y, w, _, cb⟩ := hs (n+n) (by push_cast; linarith) (by push_cast; nlinarith)
  have ub : a*n + C*b ≤ n * log c.base / 2 := by
    linear_combination (n:ℝ)*ae + cb
  have vp : 0 < n * log c.base := by positivity
  intro i
  exact (r.fixed w (by push_cast;linarith) k hk i).mono (by linarith) ub

private theorem horizon {p : ℕ} (hp : 1 ≤ p) (K : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, 2*t ≤ n ∧ ↑n ≤ t^(p+2) ∧
      K*t + t^p < n * B := by
  filter_upwards [eventually_ge_atTop 2, eventually_gt_atTop ((|K|+1)/B)]
    with t tp tg
  have tl : t ≤ t^p := by simpa using pow_le_pow_right₀ (by linarith) hp (a := t)
  refine ⟨⌈t^p * t⌉₊, le_trans (by gcongr; linarith) (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (by positivity)).le.trans ?_, ?_⟩
  · rw [pow_succ, pow_succ]
    have : 1 ≤ t^p * t := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr this)]
  · have kt : K*t ≤ |K| * t^p := by gcongr; exact le_abs_self _
    rw [div_lt_iff₀ hB] at tg
    linear_combination kt + (t^p)*tg + B*(Nat.le_ceil (t^p*t))

/-- Timing the detector twice gives the pattern for exactification. -/
theorem Rule.double (r : Rule c f μ q δ C) (early : Startup c f)
    (late : Returns c f δ S) (hq : 0 < q)
    (monic : μ.Monic) (norm : ∀ k i, ‖tailCoeff μ k i‖ ≤ 1) :
    Double c μ ((fun s => s*q) '' S) := by
  refine ⟨monic, norm, fun k hk i => (fixed_shift r early k hk).mono (fun _ h => h i), ?_⟩
  obtain ⟨p, M, hp, hM, hS, ret⟩ := late
  intro J hJ ε he N
  obtain ⟨z, hz, zs, ze⟩ : ∃ z : ℝ, 0 < z ∧ z ≤ 1/6 ∧ 2*q*((M+2)*z) ≤ ε := by
    refine ⟨min (1/6) (ε/(2*q*(M+2))), by positivity, min_le_left .., ?_⟩
    rw [← mul_assoc, ← le_div_iff₀' (by positivity)]
    exact min_le_right ..
  obtain ⟨a, ha, az, warm⟩ := warmup early r.safe (p+2) z hz
  let K := 1 + J * (2/q+1) + z
  obtain ⟨A, hA⟩ := eventually_atTop.1 <|
    warm.and <| (horizon hp K (log_pos c.one_lt_base)).and <|
    (eventually_ge_atTop 1).and (eventually_ge_atTop (N*(2*q)))
  obtain ⟨t, w, D, wa, wt, dpos, du, arch, season⟩ := ret a ha (max C (A/3))
  obtain ⟨steps, ⟨n, nl, nu, depth⟩, tp, tn⟩ := hA t
    (by linarith [(max_le_iff.mp wa).2])
  obtain ⟨b, y, setup, yu, cb⟩ := steps n (by linarith) nu
  have ts : y + w ≤ t/2 := by
    linarith [mul_le_mul_of_nonneg_right zs (show 0 ≤ t by linarith)]
  have space : D + C*b < n * log c.base := by
    refine lt_of_le_of_lt ?_ depth
    have : z ≤ K := le_add_of_nonneg_left (by positivity)
    linear_combination du + cb + t * this
  obtain ⟨k, cell, seen⟩ := r.moving setup season (max_le_iff.mp wa).1
    (by linarith) (by linarith) dpos space
  have yp : 0 ≤ y := le_trans (by positivity) setup.low
  have kl : t ≤ k * (2*q) := by linarith [(abs_le.mp cell).1]
  have kn := le_of_mul_le_mul_right (tn.trans kl) (by positivity)
  have ku : (k:ℝ) + 1 ≤ (2/q+1) * t := by
    rw [add_mul, one_mul]
    refine add_le_add ?_ tp
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith [(abs_le.mp cell).2]
  have ek : (M+2)*z*t ≤ ε*k := by
    linear_combination ((M+2)*z) * kl + (k:ℝ) * ze
  refine ⟨k, n, _, _, by exact_mod_cast kn, ?_, ?_, ?_, seen⟩
  · rw [max_eq_right (by linarith)]
    unfold K at depth
    linear_combination depth.le + du + cb + J*ku + tp
  · have : z ≤ (M+2)*z := le_mul_of_one_le_left hz.le (by linarith)
    exact cb.trans (le_trans (by gcongr) ek)
  · rintro _ ⟨s, hs, rfl⟩
    linear_combination arch s hs _ cell + cb + y * hS s hs +
      M * yu + t * az + ek

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
