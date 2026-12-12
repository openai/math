module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.FixedTarget
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth

/-!
# Through the inserted variables

Upper bound at any place (PriceBounds); compare tag scores via curl,
paying an arbitrarily small extra error in case
exact tag radii are not available. Take disks, towards
the pointwise arc upper bound.

Curl on Cp via Curves.DiskEstimates as LocalUltralimit and Station.
Need a cost tolerance interval; we don't need Station's algebraic
strengthening, so use directly the value-density lemma.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

open Filter Topology ExactCosts Arith Real
attribute [local instance] primes_fact

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
  [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K]
  {T : Test M Y Q C J K}
  {d : Level} {N : ℝ} {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}
  (i : K →+* F) (hr : T.TestBound d N S s)

local notation "Pₛ" => Pins J C
local notation "G" => gust i hr

variable {A t b ε h : ℝ}

omit [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K] in
theorem curl_cp {p : ℕ} [Fact p.Prime] (ha : 0 < A) (hb : 0 < b) :
    ∃ y, Curl T d N A b y ∧ ∃ z : Option C → ℂ_[p], Edge y z := by
  let g := matched (slack T d N) A
  let u := A*d.lam
  have hu : 0 < u := mul_pos ha d.lam_pos
  choose z lo hi using fun c =>
    Curves.DiskEstimates.lt_norm_lt ℂ_[p] (exp_pos (-(g c + b/u))).le
      (exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_right _ (div_pos hb hu))))
  have hz c := (exp_pos _).trans (lo c)
  refine ⟨fun c => -log ‖z c‖, ⟨fun c => ?_,fun c => ?_⟩,
    z,fun c => by rw [neg_neg,exp_log (hz c)]⟩
  · exact le_neg.mpr ((log_lt_iff_lt_exp (hz c)).mpr (hi c)).le
  · apply (le_div_iff₀' hu).mp
    rw [sub_le_iff_le_add', neg_le]
    exact ((lt_log_iff_exp_lt (hz c)).mpr (lo c)).le

variable {v : RPlace} {f : ValuationType}
    (o : Dock v f) (σ : F →+* completedAt v) (P : Warm v t)
    {w : C → ℂ}

omit [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K] in
include o in
theorem curl_place (ha : 0 < A) (hb : 0 < b) :
    ∃ y, Curl T d N A b y ∧ ∃ z : Option C → f.Top, Edge y z := by
  obtain ⟨y,hy,z,hz⟩ :
      ∃ y, Curl T d N A b y ∧ ∃ z : Option C → completedAt v, Edge y z := by
    cases v with
    | some => exact curl_cp ha hb
    | none =>
      refine ⟨matched (slack T d N) A, ⟨?_,?_⟩,fun c =>
        (exp (-matched (slack T d N) A c) : ℂ), ?_⟩
      · simp [matched]
      · simp [matched,hb.le]
      · intro c; change ‖(↑(exp _) : ℂ)‖ = _
        rw [Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
  exact ⟨y,hy,o.ι ∘ z,fun c => (o.norm _).trans (hz c)⟩

theorem fee_gap [Nonempty Q] (ha : 0 < A) (ht : t = A*d.lam)
    (hw : T.Scored f t ε w)
    {y : Option C → ℝ} (hy : Curl T d N A b y)
    {x : Pₛ → f.Top} (hz : Edge y (x ∘ Sum.inr)) :
    |T.fee (o.port (σ.comp i) (x ∘ Sum.inl)) w (o.price P) h -
      (G).pulse o σ P x h| ≤ ε+b := by
  subst t
  unfold TensorSeries.pulse
  rw [show (G).board = board T i from rfl]
  rw [play T i _ hz.ne]
  exact T.fee_recolor (o.port (σ.comp i) (x ∘ Sum.inl)) _ hw (hz.scored ha hy) h

omit [NumberField K] in
theorem fee_zero [IsEmpty Q] (p : Port J K f) (P : f.Price t) : T.fee p w P h = 0 := by
  simp [Test.fee,water]

omit [NumberField K] in
theorem vol_zero [IsEmpty Q] (p : Port J K f) (P : f.Price t) : T.vol p w P = 0 := by
  simp [Test.vol,fee_zero]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {V : Set RPlace} (r : Roof F V)

variable [CompleteSpace f.Top] {W : J → ℝ} {u : ℝ}

include hr
theorem height (hh : d.R ≤ h) (ha : 0 < A) (ht : t = A*d.lam)
    (mar : Margin S A W (s.h v (σ.comp i)) u)
    {x : J → f.Top} (hx : Inside e s.m W x)
    (hw : T.Scored f t ε w) (good : PriceBounds r.bench v σ P) :
    T.fee (o.port (σ.comp i) x) w (o.price P) h ≤
      T.tide r.bench i e d.lam S h +
      4 * cash d N * u +
      t*(s.b v (σ.comp i) + (if v = none then 2*N else 0) + s.pit (W - matched S A)⁺) + ε := by
  have ht0 : 0 ≤ t := ht ▸ (mul_pos ha d.lam_pos).le
  cases isEmpty_or_nonempty Q with
  | inl he =>
    rw [fee_zero,T.tide_empty]
    have hu := mar.nonneg
    have ce := d.R_pos.trans_le (cash_high (N := N))
    have ep := (abs_nonneg _).trans (hw.bound (Classical.ofNonempty (α := C)))
    have seam0 := (net (C := C) s N).b_nonneg v (σ.comp i)
    rw [← seam hr]
    have : 0 ≤ s.pit (W - matched S A)⁺ := depth_nonneg e (posPart_nonneg _) s.m_nonneg
    positivity
  | inr =>
    refine le_of_forall_pos_le_add fun a ha' => ?_
    obtain ⟨y,hy,z,hz⟩ := curl_place (T := T) (d := d) (N := N) o ha (half_pos ha')
    have upper := (G).pulse_upper r o σ hh ha ht (hy.margin hr ha mar)
      (hz.combine hx) (lit i _ hz) good
    rw [tide,tall,seam hr] at upper
    have gap := (abs_le.mp (fee_gap i hr o σ P (h := h) ha ht hw hy
      (x := Sum.elim x z) hz)).2
    change T.fee (o.port (σ.comp i) x) _ _ _ - _ ≤ _ at gap
    have pit : s.pit (W - matched S A) ≤ s.pit (W - matched S A)⁺ :=
      depth_mono_left e (le_posPart _) s.m_nonneg
    change _ ≤ _ + t * (_ + (s.pit (W - matched S A) +
      (y none - slack T d N none / A))) at upper
    have b := hy.up none
    rw [← ht] at b
    linear_combination upper + gap + t * pit + b

theorem height_final (ha : 0 < A) (ht : t = A*d.lam)
    (mar : Margin S A W (s.h v (σ.comp i)) u)
    {x : J → f.Top} (hx : Inside e s.m W x)
    (hw : T.Scored f t ε w) (good : PriceBounds r.bench v σ P) :
    T.vol (o.port (σ.comp i) x) w (o.price P) ≤
      T.target r.bench i e d.lam S +
      4 * cash d N * u +
      t*(s.b v (σ.comp i) + (if v = none then 2*N else 0) + s.pit (W - matched S A)⁺) + ε :=
  le_of_tendsto_of_tendsto (T.tends _ _ _ hw.nonzero)
    ((((floats i hr r).limit.add_const _).add_const _).add_const _)
    ((eventually_ge_atTop d.R).mono fun _ hh => height i hr o σ P r hh ha ht mar hx hw good)

theorem special : T.SpecialEstimate i d N S s r := by
  intro _ _ p box L A ha z good W u m x hx ε w hw
  let o := Dock.ice p box L
  have h := height_final i hr o z.1 z.2 r ha rfl m hx hw good
  rw [ite_eq_right (by simp), add_zero,cash,← mul_assoc 4] at h
  have := m.nonneg
  have := d.R_pos
  exact h.trans (by gcongr; exact allowance_le_invoice _)

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables
