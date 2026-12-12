module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.DeckInvariance
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.TorusDeficit

/-!
# Applying the deficit propagation to Waves

Poisson half of the Breeze seam. Non-TR.

Clear by the mesh pole allowance, giving a holomorphic family with
exact fee on the tori obtained by adding a depth correction. Proceed
by `FlagTests.outer`.
Common face form (includes use in Fragrance).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox TensorSeries
open MeasureTheory Real
open scoped OAI.Analysis.Harmonic

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)
variable {t : ℝ} (z : Slip F none t) (h : ℝ) {W : J → ℝ}

/-- Fill selected coordinates, `none` with default. -/
@[expose] public def plug {A J' B : Type} (f : J' → Option A) (x : B) (w : A → B) (j : J') :=
  (f j).elim x w

public theorem plug_circle {A J' : Type} (f : J' → Option A) :
    Continuous (plug f (1 : Circle)) := by
  refine continuous_pi fun j => ?_
  dsimp [plug]
  cases f j <;> simp only [Option.elim] <;> fun_prop

/-- Poisson deficit lower estimate, freezing coordinates (for tag use).
Use any selector of disk variables respecting assigned radii exponents. -/
public theorem prismFace (hw : ∀ j, s.h none (z.1.comp i) j < W j)
    {A : Type} [Fintype A] (e' b : A → ℕ+) (f : J → Option A)
    (he : ∀ j a, f j = some a → e j = e' a)
    {L : ℝ} (upper : ∀ θ, T.air z h W (plug f 1 θ) ≤ L)
    (deck : ∀ θ ψ : A → Circle, (∀ a, θ a ^ (b a : ℕ) = ψ a ^ (b a : ℕ)) →
      T.air z h W (plug f 1 θ) = T.air z h W (plug f 1 ψ))
    (u : A → ℝ) (hu : ∀ a, 0 < u a) (θ : A → Circle) :
    let D := plug f 0 (step e' b * u)
    (∫ v, L - T.air z h W (plug f 1 v) ∂hue A) / tone u ≤
      L - T.air z h (W + D) (plug f 1 θ) + t * s.pit D := by
  let k (w : A → ℂ) j := (rad e W j : ℂ) * plug f 1 w j
  have diff : DifferentiableOn ℂ (T.airChart z.1 ∘ k) {w | ∀ j, ‖w j‖ ≤ 1} := by
    refine (T.airChart_diff z.1 hw).comp ?_ fun w hw' j => ?_
    · refine differentiableOn_pi.mpr fun j => ?_
      dsimp [k, plug]
      cases f j <;> simp only [Option.elim] <;> fun_prop
    · unfold k plug
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rad_pos ..).le]
      refine mul_le_of_le_one_right (rad_pos ..).le ?_
      cases f j
      · exact norm_one.le
      · exact hw' _
  let g v := -(L - T.air z h W (plug f 1 v))
  have gc : Continuous g := (continuous_const.sub ((T.continuous_air z h hw).comp
    (plug_circle f))).neg
  let c := -(s.pit W) * t + (L + (h + splash .arch t) * breadth X)
  have price (v : A → Circle) : Thermal.ρ z.2 (VolumeComparison.berth M X h)
      (T.airChart z.1 (k (fun j => v j))) ≤ exp (c + g v) := by
    have v' : k (fun j => v j) = tint e W (plug f 1 v) := by
      funext j
      unfold k tint plug
      cases f j <;> rfl
    rw [v', T.airChart_fee z h hw, exp_le_exp]
    unfold c g
    exact le_of_eq (by ring)
  intro D
  let E := step e' b * u
  have Ep a : 0 < E a := mul_pos (step_pos ..) (hu a)
  have inRoom (j) : s.h none (z.1.comp i) j < (W+D) j := by
    refine (hw j).trans_le (le_add_of_nonneg_right ?_)
    unfold D plug
    cases f j
    · exact le_rfl
    · exact (Ep _).le
  let w := tint e' E θ
  have kw : k w = tint e (W+D) (plug f 1 θ) := by
    funext j
    unfold k tint rad
    rw [Pi.add_apply]
    unfold D plug
    cases hfj : f j with
    | none => simp
    | some a =>
      rw [he _ _ hfj, add_div, neg_add, exp_add, Complex.ofReal_mul, mul_assoc]
      rfl
  have hw0 (j) : ‖w j‖ ≤ 1 := (norm_tint ..).trans_le (rad_lt_one _ (Ep j)).le
  have hw1 (j) : ‖w j ^ (b j : ℕ)‖ ≤ exp (-u j) := by
    rw [norm_pow, norm_tint, rad, ← exp_nat_mul, exp_le_exp]
    unfold E
    rw [Pi.mul_apply, step]
    apply le_of_eq
    field_simp
  have hr (j) : exp (-u j) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (hu j))
  have h := FlagTests.outer z.2 _ diff b gc (fun v => neg_nonpos.mpr (sub_nonneg.mpr (upper v)))
    (fun a b d => congrArg (fun x => -(L - x)) (deck a b d)) price hr hw0 hw1
  rw [Function.comp_apply, kw, T.airChart_fee z _ inRoom, exp_le_exp] at h
  unfold g c GrowthBudget.pit FlagTests.loss at h
  rw [depth_add_left, integral_neg, neg_div] at h
  unfold GrowthBudget.pit tone
  linear_combination h

public theorem prismCut (hw : ∀ j, s.h none (z.1.comp i) j < W j) {L : ℝ}
    (upper : ∀ θ, T.air z h W θ ≤ L)
    (b : J → ℕ+) (deck : T.Shell z h W b)
    (u : J → ℝ) (hu : ∀ j, 0 < u j) (θ : J → Circle) :
    L - T.chorus z h W ≤
      (∏ j, (1 + exp (-u j)) / (1 - exp (-u j))) *
        (L - T.air z h (W + step e b * u) θ + t * s.pit (step e b * u)) := by
  have lp : 0 < tone u := Finset.prod_pos fun j _ =>
    FlagTests.loss_pos (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos (hu j)))
  apply (div_le_iff₀' lp).mp
  have avg : ∫ v, L - T.air z h W v ∂hue J = L - T.chorus z h W := by
    rw [integral_sub (integrable_const _) (T.integrable_air z h hw)]
    simp [chorus]
  rw [← avg]
  exact prismFace T z h hw e b some (by simp) upper deck u hu θ

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
