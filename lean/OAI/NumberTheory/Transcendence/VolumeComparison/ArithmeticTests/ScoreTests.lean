module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CostRounding

/-!
# Scoring and reading tests

*p-adic Schanuel* §8; *Arithmetic estimates* §§H9,13.

For arithmetic reduction we can work with an arbitrary
rounding rule (function to choose each score factor, within
tolerance 1 on log scale). Charged error ≤ t, thus below
any target positive tolerance at fixed parameters for large
cloud index, simultaneously for all scores. In particular
one can reach the $R_* e^{-k^2}$ tolerance in *p-adic Schanuel*.
At infinity simply use real exponential (exact).
Adapts `PeriodBounds.FlagTests.CostRounding`.

Also a bundling convenience for outputting a finite list of tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds Real

def Rounds (f : ValuationType) (ρ : ℝ → ℂ) : Prop :=
  ∀ x, ρ x ∈ f.K ∧ exp x ≤ f.v (ρ x) ∧ f.v (ρ x) ≤ exp (x + 1)

variable {f : ValuationType} {ρ : ℝ → ℂ} {t : ℝ}

lemma rounds_blot (f : ValuationType) : Rounds f f.blot := f.blot_spec

lemma rounds_exp : Rounds .arch (fun x => exp x) := rounds_blot _

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice in
lemma Rounds.enlarge [PadicSchanuel.LocalWeights.HasFullValueGroup] {b c : DenseValueField} (h : Rounds (.frost b) ρ) (k : b.K ≤ c.K) :
    Rounds (.frost c) ρ :=
  fun x => ⟨k (h x).1, (h x).2⟩

lemma Rounds.pos (h : Rounds f ρ) (x) : 0 < f.v (ρ x) :=
  (exp_pos x).trans_le (h x).2.1

lemma Rounds.ne (h : Rounds f ρ) (x) : ρ x ≠ 0 :=
  fun hx => (h.pos x).ne' (by rw [hx, map_zero])

lemma Rounds.error (h : Rounds f ρ) (ht : 0 < t) (s : ℝ) :
    |t * log (f.v (ρ (s / t))) - s| ≤ t := by
  have a := (le_log_iff_exp_le (h.pos _)).mpr (h (s / t)).2.1
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' ht).mp a)), sub_le_iff_le_add']
  have b := (log_le_iff_le_exp (h.pos _)).mpr (h (s / t)).2.2
  exact (mul_le_mul_of_nonneg_left b ht.le).trans
    (by rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_one])

open Topology Filter in
lemma Rounds.tendsto {ι : Type} {m : ValuedScale ι} (h : Rounds m.fire ρ)
    {s : ι → ℝ} {x : ℝ} (hx : Tendsto s m.U (𝓝 x)) :
    Tendsto (fun i => m.t i * log (m.v (ρ (s i / m.t i)))) m.U (𝓝 x) := by
  have := (squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact h.error (m.t_pos i) (s i))
    m.t_zero).add hx
  simpa only [sub_add_cancel, zero_add] using this

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]

namespace Test

variable (T : Test M Y Q C J K)

def wave (ρ : ℝ → ℂ) (t : ℝ) (c : C) : ℂ := ρ (T.score c / t)

lemma scored_wave (h : Rounds f ρ) (ht : 0 < t) {ε : ℝ} (he : t ≤ ε) :
    T.Scored f t ε (T.wave ρ t) :=
  ⟨fun _ => h.ne _, fun _ => (h.error ht _).trans he⟩

lemma scored_exp (ht : 0 < t) {ε : ℝ} (he : 0 ≤ ε) :
    T.Scored .arch t ε (T.wave (fun x => exp x) t) := by
  refine ⟨fun _ => rounds_exp.ne _, fun c => ?_⟩
  change |t * log ‖(exp (T.score c / t) : ℂ)‖ - _| ≤ _
  rwa [Complex.norm_of_nonneg (exp_pos _).le, log_exp, mul_div_cancel₀ _ ht.ne',
    sub_self, abs_zero]

def reading [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]
    (ρ : ℝ → ℂ) (p : Port J K f) (P : f.Price t) :=
  T.vol p (T.wave ρ t) P

end Test

/-- A test with nonempty row set, bundling the finite index sets as well.
For the arithmetic comparison one wants a bounded number of these tests
and bounds on their dimensions etc., not necessarily a particular choice
of index sets across a family of tests. -/
structure Regatta (J K : Type) [Field K] where
  M : PortLayout
  Y : Finset ℝ
  Q : Type
  C : Type
  [fq : Fintype Q]
  [fc : Fintype C]
  [nq : Nonempty Q]
  [nc : Nonempty C]
  T : Test M Y Q C J K

namespace Regatta

attribute [instance] fq fc nq nc

variable (r : Regatta J K)

abbrev rowCount := Fintype.card r.Q

lemma rowCount_le_cols : r.rowCount ≤ Fintype.card r.C :=
  Fintype.card_le_of_injective _ r.T.pivot.injective

variable [Fintype J]

abbrev Format (d : Level) (N : ℝ) := r.T.Format d N

abbrev Ready [NumberField K] (d : Level) (N : ℝ)
    {e : J → ℕ+} (S : J → ℝ) (s : Puiseux.GrowthBudget K e) :=
  r.T.Ready d N S s

abbrev reading (ρ : ℝ → ℂ) (p : Port J K f) (P : f.Price t) :=
  r.T.reading ρ p P

lemma rowCount_le {d : Level} {N : ℝ} (h : r.Format d N) : r.rowCount ≤ N :=
  (Nat.cast_le.mpr r.rowCount_le_cols).trans h.cols

end Regatta

abbrev Test.regatta [Fintype Q] [Fintype C] [Nonempty Q] [Nonempty C]
    (T : Test M Y Q C J K) : Regatta J K :=
  ⟨_, _, _, _, T⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
