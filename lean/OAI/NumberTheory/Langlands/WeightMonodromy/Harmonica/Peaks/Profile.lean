module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Grain

/-!
# Cascading box averages for stable interpolation

For P7, independent translates step.
The construction `profile` gives plateau profiles at which the weak
fixed-frequency estimate still holds. Its regularity feature is key:
at each index in the cascade, the filtered signal inherits local
Lipschitz control from *size* bounds at the next index.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Peaks

open Analysis.Langlands

open Real

/-!
## Box averages

A box average mixes translates by bounded amounts. We record the property
of such mixtures we need: transfer of bounds on finite probes (linear
combinations of evaluations). This avoids further integration when
iterating boxes.

The other key property of one box is its elementary local continuity
bound using only the size of the input.
-/

section Box

open scoped NNReal

variable {f g h : ℝ → ℂ} {a b d M : ℝ}

/-- Mixture of translates, as tested by finite linear probes. -/
private def Mix (a : ℝ) (f g : ℝ → ℂ) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (w : ι → ℂ) (y : ι → ℝ) (c : ℂ) (M : ℝ),
    (∀ u : ℝ, |u| ≤ a → ‖(∑ i ∈ s, w i * f (y i + u)) - c‖ ≤ M) →
    ‖(∑ i ∈ s, w i * g (y i)) - c‖ ≤ M

private lemma Mix.refl (f : ℝ → ℂ) (ha : 0 ≤ a) : Mix a f f := by
  intro ι s w y c M hp
  simpa only [add_zero] using hp 0 (by simpa)

private lemma Mix.trans (h₁ : Mix a f g) (h₂ : Mix b g h)
    {A : ℝ} (hA : a + b ≤ A) : Mix A f h := by
  intro ι s w y c M hp
  apply h₂
  intro u hu
  apply h₁ s w (fun i => y i + u)
  intro v hv
  simp_rw [add_assoc]
  exact hp _ ((abs_add_le ..).trans (by linarith))

private lemma Mix.single (m : Mix a f g) (x : ℝ) (c : ℂ)
    (hb : ∀ u, |u| ≤ a → ‖f (x + u) - c‖ ≤ M) : ‖g x - c‖ ≤ M := by
  simpa only [Finset.sum_singleton, one_mul] using
    m {()} (fun _ => 1) (fun _ => x) c M (by simpa)

private lemma Mix.eq (m : Mix a f g) (x : ℝ) (c : ℂ)
    (hb : ∀ u, |u| ≤ a → f (x + u) = c) : g x = c := by
  have := m.single (M := 0) x c fun u hu => by rw [hb u hu]; simp
  simpa [sub_eq_zero] using this

private lemma Mix.lip (m : Mix a f g) {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K g := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x z
  have h := m ({0, 1} : Finset ℕ) (fun i => if i = 0 then 1 else -1)
    (fun i => if i = 0 then x else z) 0 (K * dist x z)
  simp [← sub_eq_add_neg, ← dist_eq_norm] at h
  exact h fun u _ => (dist_add_right x z u) ▸ hf.dist_le_mul (x + u) (z + u)

/-- Average of translates by amounts in `[-d,d]`, when `d > 0`. -/
@[expose] public def box (d : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * d)⁻¹ • ∫ u in -d..d, f (x + u)

private lemma box_const (hd : 0 < d) (c : ℂ) (x : ℝ) : box d (fun _ => c) x = c := by
  rw [box, intervalIntegral.integral_const, show d - -d = 2 * d by ring]
  exact inv_smul_smul₀ (by positivity) _

private lemma box_sub_le (hd : 0 < d) (hf : Continuous f) (hg : Continuous g) (x : ℝ)
    (hb : ∀ u, |u| ≤ d → ‖f (x + u) - g (x + u)‖ ≤ M) :
    ‖box d f x - box d g x‖ ≤ M := by
  unfold box
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    ← intervalIntegral.integral_sub]
  · rw [inv_mul_le_iff₀ (by positivity), mul_comm (2 * d)]
    have e (u : ℝ) (hu : u ∈ Set.uIoc (-d) d) : ‖f (x + u) - g (x + u)‖ ≤ M := by
      rw [Set.uIoc_of_le (by linarith)] at hu
      exact hb u (abs_le.mpr ⟨hu.1.le, hu.2⟩)
    have := intervalIntegral.norm_integral_le_of_norm_le_const e
    rwa [show d - -d = 2 * d by ring, abs_of_pos (by positivity)] at this
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

set_option backward.isDefEq.respectTransparency.types false in
private lemma sum_box (d : ℝ) (hf : Continuous f) {ι : Type}
    (s : Finset ι) (w : ι → ℂ) (y : ι → ℝ) :
    ∑ i ∈ s, w i * box d f (y i) =
      box d (fun u => ∑ i ∈ s, w i * f (y i + u)) 0 := by
  simp only [box, zero_add]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, Finset.smul_sum, mul_smul_comm]
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

private lemma box_mix (hd : 0 < d) (hf : Continuous f) : Mix d f (box d f) := by
  intro ι s w y c M hp
  rw [sum_box d hf, ← box_const hd c 0]
  exact box_sub_le hd (by fun_prop) continuous_const _ (by simpa)

private lemma between {x y c u : ℝ} (hc : |c| ≤ d)
    (hu : u ∈ Set.uIoc (x + c) (y + c)) :
    |u - y| ≤ |x - y| + d := by
  apply (abs_sub_le u (y + c) y).trans
  rw [add_sub_cancel_left]
  apply add_le_add _ hc
  simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using
    Real.dist_right_le_of_mem_uIcc (Set.uIoc_subset_uIcc hu)

/-- Local Lipschitz bound from shifting the interval of integration. -/
private lemma box_move (hd : 0 < d) (hf : Continuous f) (x y : ℝ)
    (hb : ∀ u, |u - y| ≤ |x - y| + d → ‖f u‖ ≤ M) :
    ‖box d f x - box d f y‖ ≤ d⁻¹ * M * |x - y| := by
  have edge (c : ℝ) (hc : |c| ≤ d) :
      ‖∫ u in x + c..y + c, f u‖ ≤ M * |x - y| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hb u (between (x := x) hc hu))
    simpa only [add_sub_add_right_eq_sub, abs_sub_comm y x] using this
  unfold box
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_interval_sub_interval_comm (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  calc
    _ ≤ (2 * d)⁻¹ * (M * |x - y| + M * |x - y|) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
        (add_le_add (edge _ (by simp [abs_of_pos hd])) (edge _ (by simp [abs_of_pos hd]))))
        (by positivity)
    _ = _ := by rw [mul_inv_rev]; ring

end Box

/-!
## A cascade of boxes

Starting with a Lipschitz function, we can simultaneously form all tails
of its smoothing by a summable sequence of boxes.
-/

section Cascade

open Filter
open scoped NNReal Topology

private def radius (r : ℕ) : ℝ := 1 / ((r : ℝ) + 1)

/-- Box half-width at step `r`; tail sum `1 / (r + 1)`. -/
@[expose] public def width (r : ℕ) : ℝ :=
  (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹

private lemma width_pos (r : ℕ) : 0 < width r := by unfold width; positivity

private lemma width_le (r : ℕ) : width r ≤ 1 := by
  apply inv_le_one_of_one_le₀
  have := Nat.cast_nonneg (α := ℝ) r
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

private lemma radius_step (r : ℕ) :
    radius (r + 1) + width r = radius r := by
  unfold radius width
  push_cast
  rw [add_assoc (r : ℝ), one_add_one_eq_two]
  field_simp
  ring

private def approx (f : ℝ → ℂ) : ℕ → ℕ → ℝ → ℂ
  | 0, _ => f
  | n + 1, r => box (width r) (approx f n (r + 1))

variable {f : ℝ → ℂ} {K : ℝ≥0}

private lemma mix (hf : LipschitzWith K f) (n r : ℕ) :
    Mix (radius r) f (approx f n r) := by
  induction n generalizing r with
  | zero => exact Mix.refl _ (by unfold radius; positivity)
  | succ n ih =>
    have c := ((ih (r + 1)).lip hf).continuous
    exact (ih (r + 1)).trans (box_mix (width_pos r) c) (radius_step r).le

/-- Doing more steps moves the values by at most Lipschitz constant ×
tail radius. This gives a uniform Cauchy bound. -/
private lemma close (hf : LipschitzWith K f) {n m : ℕ} (h : n ≤ m)
    (r : ℕ) (x : ℝ) :
    ‖approx f m r x - approx f n r x‖ ≤ K * radius (n + r) := by
  induction n generalizing m r x with
  | zero =>
    rw [approx, zero_add]
    apply (mix hf m r).single
    intro u hu
    rw [← dist_eq_norm]
    refine (hf.dist_le_mul ..).trans ?_
    gcongr
    simpa [Real.dist_eq] using hu
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [approx, approx, show n + 1 + r = n + (r + 1) by omega]
    exact box_sub_le (width_pos _) ((mix hf _ _).lip hf).continuous
      ((mix hf _ _).lip hf).continuous _ (fun _ _ => ih (Nat.le_of_succ_le_succ h) _ _)

private theorem cascade (hf : LipschitzWith K f) :
    ∃ g : ℕ → ℝ → ℂ, (∀ r, Mix 1 f (g r)) ∧
      ∀ r, g r = box (width r) (g (r + 1)) := by
  have loss (r : ℕ) : Tendsto (fun n => (K : ℝ) * radius (n + r)) atTop (𝓝 0) := by
    have base : Tendsto radius atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero, Function.comp_apply] using
      (base.comp (tendsto_add_atTop_nat r)).const_mul (K : ℝ)
  have cauchy (r x) : CauchySeq (fun n => approx f n r x) := by
    refine cauchySeq_of_le_tendsto_0' _ ?_ (loss r)
    intro n m h
    rw [dist_comm, dist_eq_norm]
    exact close hf h r x
  choose g hg using fun r x => cauchySeq_tendsto_of_complete (cauchy r x)
  -- The probe bounds pass to pointwise limits.
  have gm (r : ℕ) : Mix 1 f (g r) := by
    intro ι s w y c M hp
    have rad : radius r ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact le_of_tendsto
      (((tendsto_finsetSum s fun i _ => (hg r (y i)).const_mul (w i)).sub_const c).norm)
      (Eventually.of_forall fun n => mix hf n r s w y c M fun u hu => hp u (hu.trans rad))
  refine ⟨g, gm, fun r => ?_⟩
  funext x
  -- Identify the limit at r as the average of the limit at r+1,
  -- by estimating the averaging error from the same Cauchy bound.
  have err (n : ℕ) :
      ‖box (width r) (g (r + 1)) x - approx f (n + 1) r x‖ ≤ K * radius (n + (r + 1)) := by
    rw [approx]
    apply box_sub_le (width_pos _) ((gm _).lip hf).continuous ((mix hf _ _).lip hf).continuous
    intro u _
    exact le_of_tendsto ((hg _ _).sub_const _).norm
      ((eventually_ge_atTop n).mono fun m hm => close hf hm _ _)
  have fin := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub ((hg r x).comp (tendsto_add_atTop_nat 1))).norm
    (loss (r + 1)) err
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp fin)).symm

end Cascade

/-!
## Signal with fixed prime phases

Convenience lemmas for the manuscript sign convention. Our `pulse` is
the rotated-back `Frequency.signal`, hence has the same norm.
-/

section Pulse

open Frequency Filter
open scoped Topology

/-- Test signal in the manuscript's convention, including frequency. -/
@[expose] public def pulse (a : FinPlace ℚ → ℂ) (f : ℝ → ℂ) (t x : ℝ) :=
  osc (t * x) * signal a f t x

public lemma norm_pulse (a : FinPlace ℚ → ℂ) (f : ℝ → ℂ) (t x : ℝ) :
    ‖pulse a f t x‖ = ‖signal a f t x‖ := by
  rw [pulse, norm_mul, osc_norm, one_mul]

/-- The fixed weight at each prime; independent of the center. -/
@[expose] public def weight (a : FinPlace ℚ → ℂ) (t : ℝ) (p : FinPlace ℚ) : ℂ :=
  ((log p.q / p.q : ℝ) : ℂ) * a p * osc (t * log p.q)

/-- Primes up to `exp b`. -/
@[expose] public def primes (b : ℝ) := (PNT.ideals ℚ).through (exp b)

public lemma mem_primes {p : FinPlace ℚ} {b : ℝ} :
    p ∈ primes b ↔ log p.q ≤ b := by
  rw [primes, PNT.Size.mem_through, ← log_le_iff_le_exp ((PNT.ideals ℚ).pos p),
    PNT.ideals_q]

/-- Support in `[-R,R]`. -/
@[expose] public def Supported (f : ℝ → ℂ) (R : ℝ) : Prop :=
  ∀ x, f x ≠ 0 → |x| ≤ R

variable {a : FinPlace ℚ → ℂ} {f : ℝ → ℂ} {R b x : ℝ}

public lemma Supported.compact (h : Supported f R) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (show Function.support f ⊆ Set.Icc (-R) R from fun x hx => abs_le.mp (h x hx))

public lemma pulse_sum (t : ℝ) (hf : Supported f R) (hb : x + R ≤ b) :
    pulse a f t x =
      ∑ p ∈ primes b, weight a t p * f (log p.q - x) := by
  have h (u) (hu : f u ≠ 0) : u ≤ b - x :=
    ((abs_le.mp (hf u hu)).2).trans (le_sub_iff_add_le'.mpr hb)
  rw [pulse, signal_sum h, add_sub_cancel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [row, hits, weight]
  rw [show t * log p.q = t * x + t * (log p.q - x) by ring, osc_add]
  ring

public lemma pulse_cont (t : ℝ) (hf : Supported f R) (hc : Continuous f) :
    Continuous (pulse a f t) := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := (x + 1) + R
  have cont : Continuous (fun y => ∑ p ∈ primes b, weight a t p * f (log p.q - y)) := by
    fun_prop
  apply cont.continuousAt.congr
  filter_upwards [gt_mem_nhds (lt_add_one x)] with y hy
  exact (pulse_sum _ hf (by unfold b; gcongr)).symm

private lemma pulse_left (t : ℝ) (hf : Supported f R) (hx : x < -R) :
    pulse a f t x = 0 := by
  rw [pulse_sum _ hf le_rfl]
  apply Finset.sum_eq_zero
  intro p hp
  have hq : 1 < (p.q : ℝ) := (PNT.ideals ℚ).one_lt p
  linarith [mem_primes.mp hp, log_pos hq]

/-- Fixed-frequency estimate with subexponential loss. -/
@[expose] public def Soft (a : FinPlace ℚ → ℂ) (β : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ (t s : ℝ), β < s → ∃ B, ∀ x, ‖pulse a f t x‖ ≤ exp (B + s * x)

public lemma soft {β : ℝ} (hf : Supported f R) (hc : Continuous f)
    (hp : ∀ (t ε : ℝ), 0 < ε → ∀ᶠ x in atTop,
      ‖signal a f t x‖ ≤ exp ((β + ε) * x)) :
    Soft a β f := by
  intro t s hs
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hp t (s - β) (sub_pos.mpr hs))
  let g := fun x => ‖pulse a f t x‖ / exp (s * x)
  have cont : Continuous g :=
    (pulse_cont _ hf hc).norm.div (by fun_prop) (fun _ => (exp_pos _).ne')
  obtain ⟨C, hC⟩ := (isCompact_Icc.image cont :
    IsCompact (g '' Set.Icc (-R) X)).bddAbove
  refine ⟨|C|, fun x => ?_⟩
  rcases le_or_gt X x with hx | hx
  · rw [norm_pulse]
    refine (hX x hx).trans (exp_le_exp.mpr ?_)
    rw [add_sub_cancel]
    exact le_add_of_nonneg_left (abs_nonneg C)
  rcases lt_or_ge x (-R) with h | h
  · rw [pulse_left t hf h, norm_zero]
    exact (exp_pos _).le
  rw [exp_add, ← div_le_iff₀ (exp_pos _)]
  have : g x ≤ C := hC ⟨x, ⟨h, hx.le⟩, rfl⟩
  exact this.trans (by linarith [le_abs_self C, add_one_le_exp |C|])

private lemma Soft.modulate {β : ℝ} (hp : Soft a β f) (c : ℂ) (u : ℝ) :
    Soft a β (fun y => c * (Complex.exp ((Complex.I * u) * y) * f y)) := by
  intro t s hs
  obtain ⟨B, hB⟩ := hp (t + u) s hs
  refine ⟨‖c‖ + B, fun x => ?_⟩
  have phase : signal a (fun y => c * (Complex.exp ((Complex.I * u) * y) * f y)) t x =
      c * signal a f (t + u) x := by
    simp only [signal, Complex.ofReal_add,
      mul_add, add_mul, Complex.exp_add, ← tsum_mul_left]
    apply tsum_congr
    intro p
    ring
  rw [norm_pulse, phase, norm_mul, ← norm_pulse, add_assoc, exp_add]
  exact mul_le_mul (by linarith [add_one_le_exp ‖c‖]) (hB x)
    (norm_nonneg _) (exp_pos _).le

end Pulse

/-!
## Filtered plateau profiles

Start from a single fixed nonzero test satisfying the fixed-frequency
estimate. Modulate and average it to get a plateau. The cascade gives
profiles with controlled support, preserving the plateau on the desired
range. Each filtered signal still has the weak estimate with constants
uniform in the filter index, because the filtering just mixes bounded
translates of one signal.
-/

section Profile

open Frequency MeasureTheory
open scoped NNReal

/-- A chain of profiles all equal to one on `[-R,R]`. -/
public structure Profile (a : FinPlace ℚ → ℂ) (β R : ℝ) where
  ψ : ℕ → ℝ → ℂ
  radius : ℝ
  K : ℝ≥0
  support (r) : Supported (ψ r) radius
  lip (r) : LipschitzWith K (ψ r)
  bound (r y) : ‖ψ r y‖ ≤ K
  plateau (r) (y) (hy : |y| ≤ R) : ψ r y = 1
  chain (r) : ψ r = box (width r) (ψ (r + 1))
  weak (t) (s : ℝ) (hs : β < s) :
    ∃ B : ℝ, ∀ r x, ‖pulse a (ψ r) t x‖ ≤ exp (B + s * x)

variable {a : FinPlace ℚ → ℂ} {β R d : ℝ}
variable {f g : ℝ → ℂ}

private lemma Mix.support (m : Mix d f g) (hf : Supported f R) :
    Supported g (R + d) := by
  intro y
  contrapose!
  intro hy
  apply m.eq
  intro u hu
  by_contra h
  apply hy.not_ge
  simpa using (abs_sub (y + u) u).trans (add_le_add (hf _ h) hu)

private lemma shifted (hf : Supported f R) {u : ℝ} (hu : -d ≤ u) (t x : ℝ) :
    ∑ p ∈ primes (x + (R + d)), weight a t p * f (log p.q - x + u) =
    pulse a f t (x - u) := by
  rw [pulse_sum _ hf (b := x + (R + d)) (by linarith)]
  simp_rw [sub_sub_eq_add_sub, add_sub_right_comm _ u x]

/-- Apply a mixture bound at the finite set of relevant primes. -/
private lemma Mix.weak (m : Mix d f g) (hf : Supported f R) {t s B : ℝ}
    (hb : ∀ x, ‖pulse a f t x‖ ≤ exp (B + s * x)) (x : ℝ) :
    ‖pulse a g t x‖ ≤ exp (B + |s| * d + s * x) := by
  rw [pulse_sum t (m.support hf) le_rfl]
  rw [← sub_zero (∑ p ∈ _, _)]
  apply m
  intro u hu
  rw [sub_zero, shifted hf (abs_le.mp hu).1]
  refine (hb _).trans (exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left hu (abs_nonneg s)
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).1]

private lemma from_normalized {W : ℝ} (hW : 1 ≤ W) (hWR : 2 * R + 1 < W)
    (hf : Supported f R) (hc : Continuous f) (hp : Soft a β f)
    (hn : (∫ y, f y) = ((2 * W : ℝ) : ℂ)) : Nonempty (Profile a β R) := by
  have hw : 0 < W := by linarith
  obtain ⟨K, hK⟩ := hf.compact.exists_bound_of_continuous hc
  have h₀ := (norm_nonneg _).trans (hK 0)
  have lip : LipschitzWith ⟨K, h₀⟩ (box W f) := by
    erw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, Real.dist_eq]
    exact (box_move hw hc x y (fun _ _ => hK _)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left h₀ (inv_le_one_of_one_le₀ hW)) (abs_nonneg _))
  obtain ⟨ψ, m, chain⟩ := cascade lip
  have mix r : Mix (W + 1) f (ψ r) :=
    (box_mix hw hc).trans (m r) le_rfl
  refine ⟨⟨ψ, R + (W + 1), ⟨K, h₀⟩, fun r => (mix r).support hf,
    fun r => (m r).lip lip, ?_, ?_, chain, ?_⟩⟩
  · intro r y
    change ‖ψ r y‖ ≤ K
    rw [← sub_zero (ψ r y)]
    exact (mix r).single y 0 (fun u _ => by rw [sub_zero]; exact hK _)
  · intro r y hy
    -- Plateau: each such translate lies where the broad initial box
    -- covers the full input support.
    apply (m r).eq
    intro u hu
    rw [box, intervalIntegral.integral_comp_add_left,
      intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero, hn]
    · rw [Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
        Complex.ofReal_one]
    · intro z hz
      by_contra h
      have := abs_le.mp (hf z h)
      rw [abs_le] at hy hu
      exact hz ⟨by linarith, by linarith⟩
  · intro t s hs
    obtain ⟨B, hB⟩ := hp t s hs
    exact ⟨_, fun r => (mix r).weak hf hB⟩

/-- Make a profile by modulating, normalizing, and smoothing (starting
with one broad box). -/
public lemma profile (hR : 0 ≤ R)
    (hf : Supported f R) (hc : Continuous f) (hp : Soft a β f)
    (u : ℝ) (hu : angFT f u ≠ 0) : Nonempty (Profile a β R) := by
  let W := 2 * R + 2
  let c := ((2 * W : ℝ) : ℂ) / angFT f u
  refine from_normalized (W := W) (by unfold W; linarith) (by unfold W; linarith)
    ?_ ?_ (hp.modulate c u) ?_
  · intro y hy
    exact hf y (by intro h; apply hy; simp [h])
  · fun_prop
  · rw [integral_const_mul]
    change c * angFT f u = _
    exact div_mul_cancel₀ _ hu

/-- Smoothing the test by a box smooths the signal by the same box. -/
private lemma pulse_box (hd : 0 < d) (hf : Supported f R) (hc : Continuous f)
    (t x : ℝ) :
    pulse a (box d f) t x = box d (pulse a f t) x := by
  rw [pulse_sum t ((box_mix hd hc).support hf) le_rfl]
  rw [sum_box d hc _ (weight a t) (fun p => log p.q - x)]
  simp only [box, zero_add]
  congr 1
  calc
    _ = ∫ u in -d..d, pulse a f t (x - u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact shifted hf hu.1 t x
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_left]
      rw [sub_neg_eq_add, sub_eq_add_neg]

/-- Regularity inherited from size at the next index, at a cost
quadratic in the index. -/
public lemma Profile.regular (g : Profile a β R)
    (t : ℝ) (r : ℕ) (x y : ℝ) (hxy : |y - x| ≤ 1) (M : ℝ)
    (hn : ∀ z, |z - x| ≤ 2 → ‖pulse a (g.ψ (r + 1)) t z‖ ≤ M) :
    ‖pulse a (g.ψ r) t y - pulse a (g.ψ r) t x‖ ≤
      ((r : ℝ) + 2) ^ 2 * M * |y - x| := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hn x (by simp))
  have hd := width_pos r
  have hc := (g.lip (r + 1)).continuous
  rw [g.chain r, pulse_box hd (g.support _) hc, pulse_box hd (g.support _) hc]
  refine (box_move hd (pulse_cont _ (g.support _) hc) y x (M := M)
    (fun z hz => hn z (hz.trans (by linarith [width_le r])))).trans ?_
  rw [width, inv_inv, sq]
  gcongr
  linarith

end Profile

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Peaks
