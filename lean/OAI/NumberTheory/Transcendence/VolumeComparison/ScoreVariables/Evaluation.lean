module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Allowance
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Basic

/-!
# ScoreVariables

`gust`: the test produces a wave.
The low pivot bound meets the required floor
even with the flag log costs.
`Curl`: use any arguments with sufficiently close norms
in the new variables (inner side).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

open Real

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
  (T : Test M Y Q C J K)
  (i : K →+* F) (d : Level) (N A b : ℝ)
local notation "Pₛ" => Pins J C
local notation "M'" => bands M Y C
local notation "Xₛ" => Q × M.port

structure Curl (y : Option C → ℝ) : Prop where
  low (c) : slack T d N c/A ≤ y c
  up (c) : A*d.lam * (y c - slack T d N c/A) ≤ b

def Edge {W : Type} [NormedField W] (y : Option C → ℝ) (z : Option C → W) : Prop :=
  ∀ c, ‖z c‖ = exp (-y c)

variable {T d N A b} {f : ValuationType} {z : Option C → f.Top} {y : Option C → ℝ}

theorem Edge.ne {W : Type} [NormedField W] {z : Option C → W} (hz : Edge y z) (c) :
    z c ≠ 0 :=
  norm_pos_iff.mp ((exp_pos _).trans_eq (hz c).symm)

theorem Edge.tags_ne (hz : Edge y z) (c) : tags f z c ≠ 0 := by
  rw [tags,Ne,map_eq_zero]
  exact div_ne_zero (hz.ne _) (hz.ne _)

theorem Edge.scored (hz : Edge y z) (ha : 0 < A) (hy : Curl T d N A b y) :
    T.Scored f (A*d.lam) b (tags f z) := by
  refine ⟨hz.tags_ne,fun c => ?_⟩
  rw [tags, ValuationType.v_down,norm_div,hz,hz, ← exp_sub,log_exp]
  have eq (q) :
      A*d.lam*(slack T d N q/A) = 4*d.R*N - q.elim 0 T.score := by
    rw [mul_comm A, mul_assoc, mul_div_cancel₀ _ ha.ne', paid_slack]
  have h0 := eq none
  have h1 := eq (some c)
  simp only [Option.elim] at h0 h1
  have := d.lam_pos
  rw [abs_le]
  constructor
  · linear_combination hy.up (some c) + (A*d.lam) * hy.low none - h0 + h1
  · linear_combination hy.up none + (A*d.lam) * hy.low (some c) + h0 - h1

theorem curl_exact :
    Curl T d N A 0 (matched (slack T d N) A) := by
  constructor <;> simp [matched]

variable {e : J → ℕ+}

theorem air_edge (U : Pₛ → ℝ) (θ : Pₛ → Circle) :
    Edge (U ∘ Sum.inr) (tint (teeth e) U θ ∘ Sum.inr) :=
  fun c => by simp [norm_tint,rad,teeth]

variable [NumberField K] {s : GrowthBudget K e}

theorem Edge.combine {L : Type} [NormedField L]
    {z : Option C → L} (hz : Edge y z)
    {W : J → ℝ} {x : J → L} (hx : Inside e s.m W x) :
    Inside (teeth e) (net s N).m (Sum.elim W y) (Sum.elim x z) := by
  have eq (c) : ‖z c‖ = rad (teeth e) (Sum.elim W y) (.inr c) := by
    simp [hz c,rad,teeth]
  constructor
  · rintro (j|c)
    · exact hx.1 j
    · exact (eq c).le
  · rintro (j|c) hn
    · rw [old_m] at hn
      exact hx.2 j hn
    · exact eq c

variable [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]
  {S : J → ℝ} (hr : T.TestBound d N S s)

omit [Fintype Q] [Nonempty C] in
include hr in
theorem Curl.margin (hy : Curl T d N A b y) (ha : 0 < A)
    {W : J → ℝ} {u v σ} (m : Margin S A W (s.h v σ) u) :
    Margin (span T d N S) A (Sum.elim W y) ((net s N).h v σ) u := by
  refine ⟨m.nonneg,m.lt,?_⟩
  rintro (j|c)
  · rw [old_slope]
    exact m.bound j
  · rw [new_slope,sub_zero]
    exact (mul_le_of_le_one_left (div_nonneg (deep hr _).le ha.le)
      (sub_le_self _ m.nonneg)).trans (hy.low c)

variable [Nonempty Q]

omit [NumberField K] in
theorem lit (p : Port Pₛ F f) (h : Edge y (p.z ∘ Sum.inr)) :
    vec (p.evalM (board T i)) ≠ 0 := by
  rw [play T i p h.ne]
  exact T.run_ne _ _ h.tags_ne

include hr

theorem floor (ha : 0 < A) (p : Port Pₛ F .arch)
    (hz : Edge (matched (slack T d N) A) (p.z ∘ Sum.inr))
    (P : Thermal (A*d.lam)) (h : ℝ) :
    -cash d N ≤ water .arch P M' (p.evalM (board T i)) h := by
  rw [play T i p hz.ne]
  refine le_trans ?_ (T.fee_floor (orig i p) d.R_pos P h _ hz.tags_ne
    (D := d.R*N) (fun c => ?_))
  · linarith only [funded hr]
  · change _ ≤ _ * log (ValuationType.arch.v _)
    linarith only [(abs_le.mp ((hz.scored ha curl_exact).bound c)).1,
      (abs_le.mp (hr.scores c)).1]

theorem stretch_cap :
    swell M' d.R * breadth (M').port - d.R * breadth Xₛ ≤ cash d N :=
  (le_add_of_nonneg_right (mul_nonneg d.R_pos.le (zero_le_one.trans hr.one))).trans (funded hr)

def gust : TensorSeries M' Xₛ i d (span T d N S) (net s N) (cash d N) where
  board := board T i
  R_le := cash_high
  dep := deep hr
  card := Fintype.card_le_of_embedding T.harbor
  gap := by
    rw [mul_sub]
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (div_nonneg (sq_nonneg _) d.R_pos.le)) (breadth_nonneg _)) le_rfl) (stretch_cap hr)
  stretch := stretch_cap hr
  dim := funded_dim hr
  pit := (tall_span hr).trans (by
    rw [cash,mul_comm _ d.R]
    exact mul_le_mul_of_nonneg_left (by linarith [trunk hr.one,hr.one]) d.R_pos.le)
  high := board_quote hr i
  live _ _ _ _ := lit i _ (air_edge _ _)
  low _ ha _ _ θ := floor i hr ha _ (air_edge _ θ)

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables
