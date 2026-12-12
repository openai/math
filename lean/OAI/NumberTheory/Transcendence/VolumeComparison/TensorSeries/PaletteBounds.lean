module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.AuxiliaryBound
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Integration
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Direct

/-!
# Windfall on the palette

From sing to joint Fund; as Direct for measurability.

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
open scoped EmbeddingLaw OAI.Analysis.Harmonic

variable {t : ℝ}

theorem measurable_air (h : ℝ) (W : J → ℝ) :
    Measurable (fun z : Palette F t J => T.air z.1 h W z.2) := by
  refine measurable_water measurable_fst.snd (Measurable.of_eval fun x => ?_) h
  refine Puiseux.measurable_eval (T.board x.1 x.2) (σ := fun z : Palette F t J => z.1.1)
    (z := fun z => tint e W z.2) ?_ ?_
  · intro k
    exact (show Measurable fun σ : F →+* ℂ => σ k from
      fun s _ => EmbeddingLaw.meas_path k s).comp measurable_fst.fst
  · unfold tint
    fun_prop

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} (r : Roof F V)

attribute [local instance] archProb

theorem melody [Breeze] {m : Set (Slip F none d.lam)} (hm : MeasurableSet m)
    (good : ∀ z ∈ m, s.Good S 1 none (z.1.comp i))
    (deck : (∀ j, ∃ ζ : F, IsPrimitiveRoot ζ (e j : ℕ)) ∨
      ∀ z ∈ m, ∀ h, T.Shell z h S e) :
    ∀ᶠ h in atTop, Fund ((AirSheet (r.sheet _ d.lam_pos)).prod (hue J))
      ((Prod.fst ⁻¹' m).indicator fun z => |T.air z.1 h S z.2 - T.target r.bench|)
      (252*lilt*T.spend 1) := by
  filter_upwards [T.sing (r.bridge _ d.lam_pos) zero_lt_one (one_mul _).symm] with h data
  obtain ⟨g,p,hg⟩ := data
  rw [matched_one] at hg
  refine p.fiber (Set.indicator_nonneg (fun _ _ => abs_nonneg _))
    (((T.measurable_air h S).sub_const _).norm.indicator (measurable_fst hm)) ?_
  filter_upwards [p.clean,hg] with z nn hz
  by_cases k : z ∈ m
  · simpa [k] using hz (good z k) (deck.imp_right (fun d => d z k h))
  · simpa [k] using (Fund.const (μ := hue J) le_rfl).raise nn

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
