module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements
public import OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Existence
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.SiteStates
public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Sampling
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Simultaneous

/-!
# Existence of a measurement system

Calibration and active filtrations give simultaneous measurements at a common exponent. Path
calibration gives the boundary relation for each admissible initial profile. Inverting the
block permutations returns the measurements to the reference coordinates. See §§M4 and K of
the Schanuel manuscript.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Pairing MovingFlags

section
variable [StateSpace.Facts] {p : Plan} {f : SelectedScales p} {E : StateFamily f}
variable {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}

omit [StateSpace.Facts] in
private lemma relay [TransmissionLaw] (E : StateFamily f) :
    ∃ B A, Nonempty (Calibration.Relay f E B A) := by
  choose B A h using fun i v => TransmissionLaw.exists_tr (E i v) (p.pattern (f.n i))
  exact ⟨B, A, ⟨fun i v => (h i v).some⟩⟩

variable [∀ i v, (E i v).Kit]

private lemma signals (grid : GridData.FiltrationExists) (T : Calibration.Relay f E B A)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (v : p.P) :
    Nonempty (ActiveFiltration (mantle f A v) β ((1 - β)/3)) :=
  grid _ (mantle_shallow f A v)
    (fun i => ⟨⟨ℕ, p.sky _, rfl, E i v, inferInstance, p.pattern _, rfl, B i v, T i v⟩⟩)
    β hβ.1 hβ.2

open PathTransport Circuit Holonomy DiskDiagram
variable [Recenter.Laws]
variable {T : Calibration.Relay f E B A}
variable {w : Waist p} {H : ClosedPairs f w E}
variable (M : Medium f w E H B A T)
variable {N R : ℕ} {δ : ℝ}
variable (F : ∀ v, Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ)

private abbrev prepared : MeasurementSystem p N δ :=
  ⟨f, A, R, w, F, M.toSampleRelation⟩

private lemma prime [Swap.RecoveryCriterion] [PathCalibration.Calibration] [PathProfiles.Synchronization] :
    (prepared M F).Prime := by
  intro P I _ _ X d hd U hU
  obtain ⟨x, hx, L, tall⟩ := PathProfiles.Synchronization.synchronize (P := P) d T F hd
  have admissiblePair :=
    (PathCalibration.Calibration.calibrate (fun i v => (E i v).tailed) tall w (fitsBand p R) hU).admissiblePair H
  -- Return the geometric album entries.

  let Xlab (n : ℕ) := ComplexDigits (band p R n) (Ix d I)
  let W := (prepared M F).wire (Ix d I)
  let e (v : p.P) (i : f.I) : Xlab (f.n i) ≃+ Xlab (f.n i) :=
    returning _ (U v i)
  let y : W.Family Phase := fun v i q =>
    run (e v i).toEquiv (x i v (X.nominal w (f.n i) q) X.site)
  refine M.hear_band W y _ ?_ ?_ ?_
  · -- Positive caps
    exact ⟨1, fun v i q => (hx.cap _ _ _ _).run (e v i)⟩
  · -- Hatching of recordings; action lifted to the blocks.
    refine H.of_eventually admissiblePair (Filter.Eventually.of_forall fun i v θ => ?_)
    exact (T i v).readout_record_run Xlab (hx.cap _ _ _ _) (e v i)
  · -- Showing displayed profiles
    exact fun v q => (hx.represents v (X.tendsto_nominal f w q)).run (e v)

end

public theorem exists_measurementSystem
    (cal : Calibration.CalibrationExists) [TransmissionLaw] [Recenter.Laws]
    (grid : GridData.FiltrationExists) [MeasurementExistence] [Correspondence]
    [PathProfiles.Synchronization] [PathCalibration.Calibration] [Swap.RecoveryCriterion] :
    SystemExistence := by
  intro _
  obtain ⟨good, adj, sup⟩ := cal
  refine ⟨good, adj, fun β hβ => ⟨(1 - β)/3, by linarith only [hβ.2], ?_⟩⟩
  intro p lo hg N
  obtain ⟨f, E, -, kit, detect⟩ := sup p hg

  let : ∀ i v, (E i v).Kit := fun i v => (kit i v).some
  obtain ⟨B, A, ⟨T⟩⟩ := relay E
  obtain ⟨w, R, ⟨F⟩⟩ := simultaneous f A lo hβ.2 (signals grid T hβ) N
  obtain ⟨H, h⟩ := detect w
  obtain ⟨M⟩ := Correspondence.supplies h T
  exact ⟨_, prime M F⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
