module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Upper
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic

/-!
# The archimedean pulse is continuous on tori

The needed larger domain as well.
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

def air (z : Slip F none t) (h : ℝ) (W : J → ℝ) (θ : J → Circle) :=
  T.pulse .air z.1 z.2 (tint e W θ) h

/-- Deck-invariance at depths W with deck orders b. -/
def Shell (z : Slip F none t) (h : ℝ) (W : J → ℝ) (b : J → ℕ+) : Prop :=
  ∀ θ ψ : J → Circle, (∀ j, θ j ^ (b j : ℕ) = ψ j ^ (b j : ℕ)) →
    T.air z h W θ = T.air z h W ψ

theorem shell_one (z : Slip F none t) (h : ℝ) (W : J → ℝ) :
    T.Shell z h W 1 :=
  fun _ _ e => congrArg _ (funext fun j => by simpa using e j)

variable {W : J → ℝ}

theorem air_room (σ : F →+* ℂ) (hw : ∀ j, s.h none (σ.comp i) j < W j) :
    ∃ z : J → ℂ, (∀ j, rad e W j < ‖z j‖) ∧ AbsoluteM σ z T.board := by
  choose U ha hb using fun j => exists_between (hw j)
  refine ⟨tint e U 1,fun j => ?_,T.abs_air ha 1⟩
  rw [norm_tint]
  unfold rad; gcongr
  exact hb j

section
-- Clearing, from PriceSelection.PrismCut. Also joint continuity, as PriceSelection.Fragrance.
open Real

variable (σ : F →+* ℂ)

def airChart (w : J → ℂ) (p : X × M.port) :=
  Puiseux.eval σ w (HahnSeries.single s.m 1 * T.board p.1 p.2)

theorem airChart_diff (hw : ∀ j, s.h none (σ.comp i) j < W j) :
    DifferentiableOn ℂ (T.airChart σ) {w | ∀ j, ‖w j‖ ≤ rad e W j} := by
  obtain ⟨v, hv, a⟩ := T.air_room σ hw
  refine differentiableOn_pi.mpr (fun (x, y) w hw' => DifferentiableAt.differentiableWithinAt
    (((absolute_single 1 ?_).mul (a x y)).holomorphic (fun j => (hw' j).trans_lt (hv j)) ?_))
  · exact fun j hj => False.elim (norm_pos_iff.mp ((rad_pos ..).trans (hv j)) hj)
  · intro n hn j _
    change HahnSeries.coeff _ n ≠ 0 at hn
    rw [HahnSeries.coeff_single_mul, one_mul] at hn
    have := pole_iff.mp (T.high none σ).pole x y _ hn
    rw [sub_add_cancel] at this
    exact this j

theorem airChart_fee (z : Slip F none t) (h : ℝ) (hw : ∀ j, s.h none (z.1.comp i) j < W j)
    (θ : J → Circle) :
    Thermal.ρ z.2 (VolumeComparison.berth M X h) (T.airChart z.1 (tint e W θ)) =
      exp (-(s.pit W) * t + (T.air z h W θ + (h + splash .arch t) * breadth X)) := by
  let w := tint e W θ
  have eclear : T.airChart z.1 w = mon w s.m • vec ((Port.tinted z.1 e W θ).evalM T.board) := by
    funext p
    have step₁ := Puiseux.eval_mul (absolute_single (i := s.m) 1 (fun j hj => False.elim
      (norm_pos_iff.mp ((rad_pos ..).trans_eq (norm_tint ..).symm) hj)))
      (T.abs_air (σ := z.1) hw θ p.1 p.2)
    rw [eval_single, map_one (z.1 : F →+* ℂ), one_mul] at step₁
    exact step₁
  rw [eclear, Thermal.smul, norm_mon e (norm_tint e W θ),
    rpow_def_of_pos (exp_pos _), log_exp]
  rw [air, pulse, water_eq, sub_add_cancel, exp_add,
    ← Thermal.exp_log _ _ (T.live z.1 W hw θ)]
  rfl

theorem continuous_air_joint (h : ℝ) (hw : ∀ j, s.h none (σ.comp i) j < W j) :
    Continuous (fun z : Thermal t × (J → Circle) => T.air (σ,z.1) h W z.2) := by
  have cm : Continuous (fun z : Thermal t × (J → Circle) =>
      T.airChart σ (tint e W z.2)) :=
    (T.airChart_diff σ hw).continuousOn.comp_continuous
      (continuous_pi fun j => continuous_const.mul (by fun_prop))
      (fun z j => (norm_tint ..).le)
  let b := -(s.pit W) * t + (h + splash .arch t) * breadth X
  have eq (P : Thermal t) θ := T.airChart_fee (σ,P) h hw θ
  dsimp only at eq
  refine (((Thermal.continuous_ρ continuous_fst (VolumeComparison.berth M X h) cm).log (fun z => ?_)).sub
    (continuous_const (y := b))).congr ?_
  · rw [eq]; positivity
  · intro z
    simp only [Pi.sub_apply]
    rw [eq, log_exp]
    unfold b
    ring

end

theorem continuous_air (z : Slip F none t) (h)
    (hw : ∀ j, s.h none (z.1.comp i) j < W j) :
    Continuous (T.air z h W) := by
  exact (T.continuous_air_joint z.1 h hw).comp
    ((continuous_const (y := z.2)).prodMk continuous_id)

theorem integrable_air (z : Slip F none t) (h)
    (hw : ∀ j, s.h none (z.1.comp i) j < W j) :
    Integrable (T.air z h W) (hue J) :=
  (T.continuous_air z h hw).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
