module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace.Marble
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
import OAI.NumberTheory.Langlands.Plaques.TraceMeanWeight
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Widened plaque means on donors are integrals

Dictionary interpreting the mark-on-plaque formula, also on
arbitrary clopen restrictions, in actual field labels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.FieldSetup.Scope

open MGL _root_.MeasureTheory Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I] [HaveLocale]

local notation "D" => (I → AutoSpace S.n F)
local notation "μ" => Plaque.Geo.μ (l.geometry.pi I)
local notation "d₀" => l.ballot I
local notation "X" => Setting.Stone (l.setting I)
local notation "P" => Setting.plaques (l.setting I)

lemma measurable_ballot_preimage {A : Set X} (hA : IsClopen A) :
    MeasurableSet (d₀ ⁻¹' A) := by
  let := l.action
  let := (l.setting I).action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  exact (((l.geometry_OK.pi I).matches.large _).mp
    ((P).diagram_preimage_mem hA)).measurableSet

private lemma trace_ind {A : Set X} (hA : IsClopen A) :
    l.trace I ((1 : LocallyConstant X ℝ).indicator hA) = (μ).real (d₀ ⁻¹' A) := by
  rw [trace_apply]
  change (∫ d : D, A.indicator (fun _ => (1 : ℝ)) (d₀ d) ∂μ) = _
  simp_rw [show (fun d => A.indicator (fun _ => (1 : ℝ)) (d₀ d)) =
      (d₀ ⁻¹' A).indicator (fun _ => 1) from rfl]
  simp [integral_indicator (l.measurable_ballot_preimage I hA)]

variable (C : Canvas (l.setting I))
  (hb : (l.setting I).Balanced (l.trace I)) {A : Set (l.setting I).Stone}

theorem trace_wide_integral (hA : IsClopen A) (w : C.space) :
    C.wider ((l.trace I).mean hb A) w =
      ∫ d : D in d₀ ⁻¹' A, w.val d ∂μ := by
  let := l.action
  let := (l.setting I).action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  have ok := l.geometry_OK.pi I
  have := ok.prob
  refine (Plaques.integral_eq_of_ind ((μ).restrict _) ((P).simple_le_weights.trans C.min)
    (fun _ h => ((ok.matches.small _).mp h).measurableSet) _ ?_ w (C.max w.prop)).symm
  intro s hs
  change C.wider _ (C.inc ((P).chip hs)) = _
  obtain ⟨V,hV,e⟩ := (P).exists_lift ((P).sub hs)
  change d₀ ⁻¹' V = s at e
  rw [C.wider_inc,Setting.Trace.mean_chip _ _ _ hA hV e,trace_ind,←e]
  simp only [Set.preimage_inter, Measure.real,
    Measure.restrict_apply (l.measurable_ballot_preimage I hV)]
  rw [Set.inter_comm]

theorem trace_mean_integral (hA : IsClopen A) :
    letI := (l.setting I).action
    ∀ w : (P).weights, (l.trace I).mean hb A w =
      ∫ d : D in d₀ ⁻¹' A, w.val d ∂μ :=
  letI := (l.setting I).action
  let C := Canvas.smooth (l.setting I)
  fun w => (C.wider_inc _ w).symm.trans (l.trace_wide_integral I C hb hA _)

lemma measurable_wide (w : C.space) :
    Measurable (fun d : D => w.val d) := by
  let := l.action
  let := (l.setting I).action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  have ok := l.geometry_OK.pi I
  have m : (P).Meas := fun _ h => ((ok.matches.small _).mp h).measurableSet
  refine C.dense.induction_on w ?_ (fun y => m.weight y)
    (p := fun y => Measurable (fun d : D => y.val d))
  apply IsSeqClosed.isClosed
  intro z z' hz e
  exact measurable_of_tendsto_metrizable hz (tendsto_pi_nhds.mpr fun d =>
    ((Plaques.evalCLM d).continuous.tendsto _).comp (tendsto_subtype_rng.mp e))

lemma integrable_wide (w : C.space) :
    Integrable (fun d : D => w.val d) μ := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  have := (l.geometry_OK.pi I).prob
  exact Integrable.of_bound (l.measurable_wide I C w).aestronglyMeasurable ‖w‖
    (Filter.Eventually.of_forall (Plaques.norm_apply_le w.val))

end LatticeModifications.FieldSetup.Scope

end OAI.NumberTheory.Langlands
