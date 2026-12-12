module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.UnitaryControls
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterUnits
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TranslationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LowerMeterBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.HolomorphicLaw
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LowerControls
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PathsStep
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteDrift
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.PhaseShiftProof

/-!
# Meter realization
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology CuspComparison
open scoped Alphabet unitInterval

attribute [local instance low] Fintype.ofFinite
open Classical

private lemma chargeLower [OldUnits]
    [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {X Q : Type} [Alphabet X] [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]
    {a : F.A X} {l d : ℝ} {w : Q → ℂ}
    (ha : Arena.Lower l a) (sw : EvenList w) {z : X → ℂ}
    (hp : ∀ x q, ‖tone z w x q‖ ≤ d) :
    charge F l a (tone z w) ≤ 4*d := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun x => ‖z x‖)
  obtain ⟨j,hj⟩ := Finite.exists_max (fun q => ‖w q‖)
  rw [charge_zero_stage]
  refine (Iris.quarter (z := fun _ => z) (w := fun _ => w) (Stripes.of_prerequisites F 0 Q)
    l _ (Paths.of_prerequisites.prices F) JointTest.of_prerequisites ⟨a,rfl,ha⟩
    ⟨norm_nonneg _,fun _ => hj⟩ (fun _ => sw) ⟨norm_nonneg _,fun _ => hi⟩).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [tone] using hp i j) (by norm_num)

private lemma laws [OldUnits] [PreservesMeans] [Crossing.Claims]
    (r C : ℝ → ℝ) (c : ∀ d, Coefficients d (r d) (C d))
    [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] :
    (glass F).Laws F.k (fun d => C d * Real.exp (-r d*1)) := by
  constructor
  all_goals dsimp only [glass]
  case nonneg =>
    intro _ _ _ u a
    exact letI := F.A.alphabet a; charge_nonneg F u a
  case zero =>
    intro Q _ _ u a
    exact letI := F.A.alphabet a; charge_zero (Q := Q) F u a
  case neg =>
    intro _ _ _ u a
    exact letI := F.A.alphabet a; charge_neg F u a
  case add_le =>
    intro _ _ _ u a
    exact letI := F.A.alphabet a; charge_add F u a
  case periodic =>
    intro _ _ _ u a _ _
    exact letI := F.A.alphabet a; charge_periodic F u a _ _
  case lip =>
    intro _ _ _ u a
    exact letI := F.A.alphabet a; charge_lip F u a
  case chord_le =>
    intro _ _ _ u v a
    exact letI := F.A.alphabet a; charge_chord F u v a
  case center_le =>
    intro _ _ _ u a
    exact letI := F.A.alphabet (a 1); charge_center F u a
  case fee_run =>
    intro _ _ _ _ u e a
    exact letI := F.A.alphabet a; letI := F.A.alphabet (run e a); charge_run F u e a
  case perm =>
    intro _ _ _ _ _ u a
    exact letI := F.A.alphabet a; charge_perm F u a
  case pack =>
    intro _ _ _ _ _ _ u a b
    exact letI := F.A.alphabet a; letI := F.A.alphabet b; charge_pack F u a b
  case pack_left =>
    intro _ _ _ _ u a b
    exact letI := F.A.alphabet a; letI := F.A.alphabet b; charge_left F u a b
  case larger =>
    intro R _ _ _ _ u a
    exact letI := F.A.alphabet a; charge_larger (R := R) F u a
  case fee_refold =>
    intro _ _ _ u i a
    exact letI := F.A.alphabet (Arena.refold i a); charge_refold F u i a
  case read_hot =>
    intro _ _ _ _ _ _ _ h f p hp
    exact charge_hot F h f p hp
  case read_ghost =>
    intro _ _ _ _ _ _ u _ _ h f g p hp
    exact charge_ghost F u h f g p hp
  case tiny =>
    intro _ _ _ _ _ _ _ _ _ h hl hu f _ _ s hw hz
    exact (c _).decay F h hl hu le_rfl f s hw (by simpa using hz)
  case tame =>
    intro _ _ h d _ he
    exact charge_tame F h d he
  case hol =>
    intro _ _ h _ _ _ _ _ a ha p hp w _
    exact charge_hol F h a ha (fun z => tone (p z) w)
        (fun x _ => (hp x).mul analyticOnNhd_const)
  case lower =>
    intro _ _ _ l a ha _ hd _ _ s hp
    exact letI := F.A.alphabet a; chargeLower ha s hp
  case transfer =>
    intro _ _ h _ _ _ a ha j
    exact letI := F.A.alphabet a
      (transfer F h ha j).trans (le_mul_of_one_le_left (charge_nonneg ..) (by norm_num))

theorem PhaseCostControl.of_prerequisites [OldUnits] [Crossing.Claims] : PhaseCostControl where
  ready := by
    have := drip
    choose r C c using coefficients
    exact ⟨_,fun d => mul_nonneg (zero_le_one.trans (c d).const)
      (Real.exp_pos _).le,laws r C c⟩

theorem unitaryGateLaws : UnitaryGateLaws :=
  letI := drip
  unitaryGateLawsOfBounds

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
