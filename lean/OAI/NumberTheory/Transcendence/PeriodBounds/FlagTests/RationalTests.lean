module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PriceTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ExpectedVolume

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open Trial OAI.NumberTheory.Transcendence.Schanuel Presentation Tensor.Flat ExactCosts Arith
open SectorLimits (FiniteEdge)

section

variable (L : ℕ) [Fact L.Prime] (v : Profile) (step : ℝ)

lemma trial_gleam {f : ValuationType} (ha : f.Allows L) (r : Rate) (b u : ℝ) :
    Gleam f (tile L r step b u) := by
  apply gleam_pane
  rw [card_labels]
  exact ha.pow _

lemma trial_rat (r : Rate) (b u : ℝ) :
    InMat ⊥ (tile L r step b u).gen.mat :=
  (trial_gleam L step (f := .arch) (Nat.Prime.pos Fact.out) r b u).rat

variable [FiniteEdge] {p : RPlace} (m : Mount p)

lemma discrepancy_eq (c : Code) (o : Wheel) {Q : Warm p o.t} (h : Matches o.fire o.price Q) :
    discrepancy L v step o c = fine L v step o.side c m Q := by
  simp only [fine,discrepancy]
  rw [bid_heat _ _ (trial_rat _ _ _ _ _) (trial_rat _ _ _ _ _) o h,
      bid_heat _ _ (trial_rat _ _ _ _ _) (trial_rat _ _ _ _ _) _ (m.agrees Q)]

lemma fine_measurable (d : Side) (c : Code) (t : ℝ) :
    Measurable (fine L v step d c m : Warm p t → ℝ) := by
  unfold fine
  simp only [discrepancy]
  exact measurable_const.sub (ask_measurable _ d _ _ (trial_rat _ _ _ _ _) (trial_rat _ _ _ _ _))

end

theorem TrialRegistration.of_prerequisites [FiniteEdge] : TrialRegistration where
  agrees L _ v step c _ m := discrepancy_eq L v step m c

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
