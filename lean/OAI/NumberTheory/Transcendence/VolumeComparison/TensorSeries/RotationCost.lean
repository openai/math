module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Combination
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Twist
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Paying for rotations

Take tensor product over the full deck group when available.
Solid-state cost unchanged: per-factor expenditure is the same,
mean fee is scaled by the group order.

Root algebra here is short using Mathlib (related uses and embeddings
also in CompositeHeights/HodgeBounds, Facet, PadicSchanuel.FourierFrames etc.).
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

abbrev Roll (F : Type) [Field F] (e : J → ℕ+) :=
  ∀ j, rootsOfUnity (e j : ℕ) F

abbrev rootUnit (r : Roll F e) (j) := (r j).val

/- As in PeriodRelations P6 Bus or Tensor Dual Packet -/
omit [Fintype J] in
theorem rootUnit_norm (r : Roll F e) {v : RPlace} (σ : F →+* completedAt v) (j) :
    ‖σ (rootUnit r j)‖ = 1 :=
  (σ.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, (e j).pos, (mem_rootsOfUnity' ..).mp (r j).property⟩)).norm_eq_one

def spin (σ : F →+* ℂ) (r : Roll F e) (j : J) : Circle :=
  rootsOfUnitytoCircle _ (restrictRootsOfUnity σ _ (r j))

omit [Fintype J] in
theorem spin_mul (σ : F →+* ℂ) (r q : Roll F e) :
    spin σ (r * q) = spin σ r * spin σ q := by
  funext j
  simp only [spin,Pi.mul_apply,map_mul]

omit [Fintype J] in
theorem spin_covers (σ : F →+* ℂ)
    (roots : ∀ j, ∃ ζ : F, IsPrimitiveRoot ζ (e j : ℕ))
    (θ ψ : J → Circle) (eθ : ∀ j, θ j ^ (e j : ℕ) = ψ j ^ (e j : ℕ)) :
    ∃ r : Roll F e, θ = spin σ r * ψ := by
  have h (j) :
      Circle.toUnits (θ j / ψ j) ∈
        (rootsOfUnity (e j : ℕ) F).map (Units.map σ.toMonoidHom) := by
    erw [(roots j).choose_spec.map_rootsOfUnity σ.injective,
      mem_rootsOfUnity, ← map_pow, div_pow, eθ, div_self', map_one]
  choose x hx hxe using fun j => Subgroup.mem_map.mp (h j)
  refine ⟨fun j => ⟨x j,hx j⟩, (div_eq_iff_eq_mul).mp ?_⟩
  funext j
  exact Circle.ext (congrArg Units.val (hxe j)).symm

private theorem spin_eval (r : Roll F e) (σ : F →+* ℂ) (W : J → ℝ) (θ : J → Circle) :
    (Port.tinted σ e W θ).evalM (T.board.map (twist (rootUnit r))) =
      (Port.tinted σ e W (spin σ r * θ)).evalM T.board := by
  have eq : tint e W (spin σ r * θ) = fun j => σ (rootUnit r j) * tint e W θ j := by
    funext j
    rw [tint, Pi.mul_apply, Circle.coe_mul, mul_left_comm]
    rfl
  simpa only [← eq] using! evalM_twist (rootUnit r) σ (tint e W θ) T.board

def turn (r : Roll F e) : TensorSeries M X i d S s C :=
  { T with
    board := T.board.map (twist (rootUnit r))
    high v σ := ⟨(T.high v σ).pole.twist _,(T.high v σ).bulk.twist _ (rootUnit_norm r σ)⟩
    live σ W hw θ := by rw [spin_eval]; exact T.live _ _ hw _
    low A ha σ hg θ P h := by rw [spin_eval]; exact T.low _ ha _ hg _ _ _ }

theorem air_turn (r : Roll F e) (z : Slip F none t) (h W θ) :
    (T.turn r).air z h W θ = T.air z h W (spin z.1 r * θ) :=
  congrArg (fun A => water .arch z.2 M A h) (T.spin_eval ..)

variable [Fintype (Roll F e)] [DecidableEq (Roll F e)]

abbrev rolled := cradle T.turn

theorem rolled_delta : T.rolled.delta = T.delta := cradle_delta ..

theorem rolled_spend (A) : T.rolled.spend A = Fintype.card (Roll F e) * T.spend A :=
  cradle_spend ..

theorem rolled_integral (z : Slip F none t) (h) {W}
    (hw : ∀ j, s.h none (z.1.comp i) j < W j) :
    ∫ θ, T.rolled.air z h W θ ∂hue J =
      Fintype.card (Roll F e) * ∫ θ, T.air z h W θ ∂hue J := by
  simp_rw [rolled,cradle_air T.turn z h hw]
  rw [integral_finsetSum _ (fun r _ => (T.turn r).integrable_air z h hw)]
  simp_rw [air_turn, integral_mul_left_eq_self]
  simp

theorem rolled_shell (roots : ∀ j, ∃ ζ : F, IsPrimitiveRoot ζ (e j : ℕ))
    (z : Slip F none t) (h) {W} (hw : ∀ j, s.h none (z.1.comp i) j < W j) :
    T.rolled.Shell z h W e := by
  intro θ ψ heq
  obtain ⟨q,rfl⟩ := spin_covers z.1 roots θ ψ heq
  simp_rw [rolled,cradle_air T.turn z h hw, air_turn]
  refine Fintype.sum_equiv (Equiv.mulRight q) _ _ fun r => ?_
  rw [Equiv.coe_mulRight,spin_mul,mul_assoc]

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
