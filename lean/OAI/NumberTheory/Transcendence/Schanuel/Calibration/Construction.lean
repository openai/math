module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Existence
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile
public import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Deviation
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Embeddings
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.TailBounds
import OAI.NumberTheory.Transcendence.Schanuel.Shear.Estimate

/-!
# Proof of the CalibrationExists Calibration Theorem

We have the following ingredients.

* Thermal baths at each coordinate, with fixed global profile.
* GHZ-selection test: condition on a single sample, passing with
  high probability; if samples pass then templates exist on their cloud.
* Draw: refined-ultrafilter selection on the baths to pass a mandatory
  test uniformly (if within budget), and to additionally realize height
  focus + volume matching.
* Thermal motor and universal calibration for the selected systems.

For the mandatory test just use template-selection.
This yields foams as needed, and we're left with compiling the
thermal ingredients and equipping engines.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists

open Filter Topology Places Tensor Tensor.Flat GHZ Draw

/-! ## Selecting with templates -/

section

variable {p : Plan} {v : Profile} (S : Selection v)

noncomputable def penalty : Cost p v :=
  fun n b x => 1 - (S.good (p.t n b)).indicator (fun _ => 1) x

lemma test_penalty (h : ∀ n, Source v (p.μ n)) (B : Pool p v) :
    Test B (penalty S) := by
  constructor
  · refine .of_forall fun n => .of_forall fun b => ⟨?_, ?_⟩
    · exact (SampleLogBounded.const 1).sub ((SampleLogBounded.const 1).indicator _)
    · intro x
      by_cases hx : x ∈ S.good (p.t n b)
      · rw [penalty, Set.indicator_of_mem hx, sub_self]
      · rw [penalty, Set.indicator_of_notMem hx, sub_zero]
        exact zero_le_one
  · refine ⟨1, .of_forall fun n => ?_⟩
    have hδ := div_pos (mul_pos zero_lt_one (pow_pos (p.h_pos n) 3)) (p.K_pos n)
    have ht : Tendsto (p.t n) cloud (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨p.t_small n, .of_forall (p.t_pos n)⟩
    filter_upwards [ht.eventually (S.mass (h n) hδ)] with b hb
    unfold penalty
    rw [mean_sub, JointMean.const]
    exact sub_le_comm.mp (hb _)

lemma passed_penalty {n} (xs : Collection p v n) (pass : Pass (penalty S) xs) (s : p.P) :
    ∀ᶠ b in cloud, (xs s b : Sample _ _) ∈ S.good (p.t n b) := by
  filter_upwards [pass s] with b hb
  by_contra h
  rw [penalty, Set.indicator_of_notMem h, sub_zero] at hb
  exact hb.not_ge (div_le_self zero_le_one (one_le_pow₀ (p.one_lt_h n).le))

lemma select [VolumeComparison.DeviationBound] (ht : v.Tight) (hc : PeriodRelations.Score.Conic v)
    (hsel : Select) (h : ∀ n, Source v (p.μ n)) :
    ∃ f : SelectedScales p, f.Focus ∧ ModeTests.Matched f ∧ ∀ i s, Ready (f.env i s) := by
  obtain ⟨S⟩ := hsel v ht hc
  let B : Pool p v := fun n b => (h n _ (p.t_pos _ _)).some
  obtain ⟨W, hW⟩ := winners (test_penalty S h B)
  exact ⟨W.foam, W.focus, W.matched ht hc, fun i s =>
    S.ready _ rfl (fun b => (W.xs i s b).val) (fun _ => rfl) (passed_penalty _ _ (hW i) s)⟩

end

/-! ## Equipping motors -/

open Presentation Circuit

section

variable [Presentation.Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem]
variable {ι : Type} {W : Env ι} [Disk.AtHeat W]

lemma tight_fix (T : System W) : Leakage.TightFix T.motor where
  run_tight g hf _ := T.rigidity g hf

lemma equipped [Presentation.HasInterchange] (mp : ExteriorCost.MidpointBound) (T : System W) :
    Nonempty T.motor.Kit := by
  let : T.motor.Buffered := T.buffered
  obtain ⟨P, hP⟩ := T.exists_rowMaps
  exact ⟨{
    gauge := T.motor_gauge
    tightFix := tight_fix T
    unitCtrl := T.motor_unitCtrl
    dialLaw := T.motor_dialLaw
    flame := T.motor_flame mp
    pal := P
    tailed := hP
  }⟩

end

/-! ## Assembling -/

open Pairing

public theorem of_estimates :
    Presentation.Sound → Presentation.HasInterchange → HasCellAction → Stabilize.{1,1} → Disk.HasSystem →
    ExteriorCost.MidpointBound → VolumeComparison.DeviationBound → Select → Places.HasConicProfile → ClosedPairs.Universal →
    CalibrationExists := by
  intro _ _ _ _ _ mp _ hsel heat hu
  obtain ⟨v, ht, hc, adj⟩ := heat
  refine ⟨Source v, adj, ?_⟩
  intro p h
  obtain ⟨f, hf, hm, r⟩ := select ht hc hsel h
  let T : ∀ i s, System (f.env i s) := fun i s =>
    Classical.choice (show Nonempty _ from r i s)
  exact ⟨f, canonical f T, hf, fun i s => equipped mp (T i s), hu p f hf hm T⟩

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists
