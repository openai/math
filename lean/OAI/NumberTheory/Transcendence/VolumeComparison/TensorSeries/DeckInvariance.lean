module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.HigherTerms
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.CoefficientBound

/-!
# Windfall from deck invariance

Payment for mean deficits when there is deck invariance, via the
`Breeze` input (analytic seam: interpolation and Poisson).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

open MeasureTheory
open scoped OAI.Analysis.Harmonic

variable {t : ℝ}

def step (e d : J → ℕ+) (j : J) : ℝ :=
  ((e j : ℕ) : ℝ) / (d j : ℕ)

def chorus (z : Slip F none t) (h : ℝ) (W : J → ℝ) : ℝ :=
  ∫ θ, T.air z h W θ ∂hue J

structure Lifted (z : Slip F none t) (h : ℝ) (W : J → ℝ) (L : ℝ) : Prop where
  signal : T.Signal h z W L
  lower (b : J → ℕ+) (deck : T.Shell z h W b)
      (u : J → ℝ) (hu : ∀ j, 0 < u j) (θ : J → Circle) :
    L - T.chorus z h W ≤
      tone u * (L - T.air z h (W + step e b * u) θ + t * s.pit (step e b * u))

class Breeze : Prop where
  lifted
    {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
    {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
    {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
    (T : TensorSeries M X i d S s C)
    {t : ℝ} (z : Slip F none t) (h : ℝ) {W : J → ℝ}
    (hw : ∀ j, s.h none (z.1.comp i) j < W j)
    {L} (upper : ∀ θ, T.air z h W θ ≤ L) : T.Lifted z h W L

omit [Fintype J] in
theorem step_pos (e b : J → ℕ+) (j) : 0 < step e b j := by
  unfold step; positivity

omit [Fintype J] in
theorem step_self (e : J → ℕ+) (j) : step e e j = 1 :=
  div_self (by positivity)

variable {n A h : ℝ} {b : J → ℕ+}
variable {z : Slip F none t}

theorem slosh_step (ha : 0 < A) (hn : 1 ≤ n) (hb : ∀ j, step e b j ≤ n) :
    Slosh S A (matched S A + step e b * T.riff z.1) (n * A * T.tax none z.1) := by
  refine ⟨mul_nonneg (by positivity) T.tax_nonneg, fun j => ?_⟩
  rw [Pi.add_apply, matched, mul_add, mul_div_cancel₀ _ ha.ne',
    add_sub_cancel_left, Pi.mul_apply, abs_of_pos (mul_pos ha (mul_pos (step_pos ..) (T.riff_pos ..)))]
  unfold riff
  have := T.tax_nonneg (v := none) (σ := z.1)
  have := T.dep j
  linear_combination (A*S j*T.tax none z.1)*hb j

include T in
theorem matched_air_safe (ha : 0 < A) (good : s.Good S A none (z.1.comp i)) :
    ∀ j, s.h none (z.1.comp i) j < matched S A j :=
  (T.matched_margin ha good).safe T.dep ha

omit [Fintype J] in
theorem slosh_matched (ha : 0 < A) :
    Slosh S A (matched S A) 0 :=
  ⟨le_rfl, fun j => by simp [matched, mul_div_cancel₀ _ ha.ne']⟩

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} {r : Roof F V}
variable {T} {c : ℝ}

theorem Receipt.air_upper (ha : 0 < A) (ht : t = A*d.lam)
    (good : s.Good S A none (z.1.comp i))
    (rc : T.Receipt r.bench A h z c) (θ) :
    T.air z h (matched S A) θ ≤ T.target r.bench + c := by
  simpa only [air,mul_zero,add_zero] using
    rc.upper ha ht good (slosh_matched ha) (by norm_num) Dock.air
      ⟨fun _ => (norm_tint ..).le, fun _ _ => norm_tint ..⟩
      (T.live _ _ (T.matched_air_safe ha good) θ)

theorem Receipt.chorus_upper (ha : 0 < A) (ht : t = A*d.lam)
    (good : s.Good S A none (z.1.comp i)) (rc : T.Receipt r.bench A h z c) :
    T.chorus z h (matched S A) ≤ T.target r.bench + c := by
  simpa [chorus] using integral_mono (T.integrable_air z h (T.matched_air_safe ha good))
    (integrable_const _) (rc.air_upper ha ht good)

theorem Receipt.chorus_lower [Breeze] (ha : 0 < A) (ht : t = A*d.lam)
    (good : s.Good S A none (z.1.comp i)) (rc : T.Receipt r.bench A h z c)
    (hn : 1 ≤ n) (hb : ∀ j, step e b j ≤ n)
    (deck : T.Shell z h (matched S A) b) :
    T.target r.bench ≤ T.chorus z h (matched S A) + 4*lilt*n*c := by
  let W := matched S A
  let q := n*A*T.tax none z.1
  let u := T.riff z.1
  have up : ∀ j, 0 < u j := T.riff_pos z.1
  have w : Slosh S A (W + step e b * u) q := T.slosh_step ha hn hb
  have hw := T.matched_air_safe ha good
  have outer := Breeze.lifted T z h hw (rc.air_upper ha ht good)
  have hw' (j) : s.h none (z.1.comp i) j < (W + step e b * u) j :=
    (hw j).trans (lt_add_of_pos_right _ (mul_pos (step_pos ..) (up j)))
  have maxθ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (T.continuous_air z h hw').continuousOn
  obtain ⟨θ,_,hθ⟩ := maxθ
  have inner := Breeze.lifted T z h hw' (fun _ => hθ (Set.mem_univ _))
  have pit : t * s.pit (step e b * u) ≤ C*q := by
    simpa [W,← ht] using T.pit_slosh ha w
  have qc : 5*C*q ≤ n*c := by
    unfold q
    linear_combination n*rc.chip + n*(T.bit_pos ha).le
  have qc0 := mul_nonneg T.pos.le w.nonneg
  have bd : T.target r.bench + c - T.air z h (W + step e b * u) θ + t*s.pit (step e b * u) ≤
      4*n*c := by
    have nc : c ≤ n*c := le_mul_of_one_le_left (rc.nonneg ha) hn
    linear_combination rc.low w inner.signal + pit + 2*qc + 4*qc0 + 2*nc
  obtain ⟨nn,vol⟩ : 0 ≤ tone u ∧ tone u ≤ lilt := T.tone_riff z.1
  have := rc.nonneg ha
  linear_combination outer.lower b deck u up θ + tone u * bd + (4*n*c)*vol + this

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
