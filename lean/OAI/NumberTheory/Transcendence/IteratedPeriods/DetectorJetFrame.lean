module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiltrationArcDetection
public import OAI.NumberTheory.Transcendence.IteratedPeriods.LocalHodgeFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MovingFrameTransversality
import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLinePaths

/-!
# Frames for Hodge filtration detectors

A detector seed supplies a filtration near the origin. A transverse
analytic frame represents that filtration, and its dual filtration
carries the row detection and surjectivity conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter Schanuel.Flags Schanuel.Specialization
open scoped Topology

variable {e : Type} [Fintype e] [DecidableEq e]

lemma dualFiltration_eq_dotPerp {F : Frame e ℂ} {H} (f : FrameRealizesFiltration F H)
    (p : ℕ) (q : ℤ) (eq : q = 1 - p) :
    dualFiltration F p = dotPerp (H q) := by
  ext v
  rw [mem_dotPerp]
  constructor
  · intro h
    have le : H q ≤ LinearMap.ker (dotProductBilin ℂ ℂ v) :=
      f.span (fun i hi => h i (by omega))
    exact fun _ hv => le hv
  · exact fun h i hi => h _ (f.anti (by omega) (f.col i))

lemma arcFiltrationDetector_of_detectsRows {A : Arc e} {H} {n : Type} {i : Matrix e n ℂ}
    {κ m : ℕ} {D}
    (hol : A.Hol) (r : ∀ᶠ z in 𝓝 0, FrameRealizesFiltration (A.atPt z) (H z))
    (h : DetectsRows H m i κ D) :
    ArcFiltrationDetector A D κ m ∧ ∀ v, ∃ w ∈ dualFiltration (A.atPt 0) (κ + (m + 1)), w ᵥ* i = v := by
  refine ⟨⟨hol, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [r, h.sandwich] with z hz z'
    rw [dualFiltration_eq_dotPerp hz _ (-κ - m) (by omega), dualFiltration_eq_dotPerp hz _ _ rfl]
    exact z'
  · intro v hv
    apply h.sep
    filter_upwards [r, hv] with z hz hz'
    rw [dualFiltration_eq_dotPerp hz _ (-κ) (by omega)] at hz'
    exact hz'
  · intro M hm
    apply h.detect
    filter_upwards [r, hm] with z hz hz'
    rw [dualFiltration_eq_dotPerp hz _ (-κ - m) (by omega), dualFiltration_eq_dotPerp hz _ (-κ) (by omega)] at hz'
    exact hz'
  · rw [dualFiltration_eq_dotPerp r.self_of_nhds _ (-κ - m) (by omega)]
    exact h.surj

variable {ι : Type} [Fintype ι] {x : ι → ℂ}
variable {n : Type} [Fintype n] [DecidableEq n] {U : Set (ι → ℂ)} {P : ComparisonFamily U n}
  {et : (ι → ℂ) → GalC → GL n ℤ_[2]} {m : ℕ}
  (s : DetectorSeed x P et m)

local notation "iC" => Int.castRingHom ℂ

lemma DetectorSeed.isWeightAdapted : IsWeightAdapted (s.S.hod x 0) s.S.wt :=
  s.S.adapted _ _ ⟨rfl, fun _ => PuncturedLineFamily.AvoidsPole.zero s.B.center⟩

/-- A transverse analytic frame whose high filtration detects rows of the given seed. -/
structure DetectorJetFrame where
  chart : FilteredFrameFamily (Option ι → ℂ) s.e
  localFrame : chart.IsLocalHodgeFrame s.E (withLineCoordinate x 0)
  transverse : chart.Transverse (withLineCoordinate x 0)
  cutoff : ℕ
  rowSpace : Submodule ℂ (s.e → ℂ)
  detector : ArcFiltrationDetector (chart.curve (withLineCoordinate x)) rowSpace cutoff m
  surjective_rows (v) :
    ∃ w ∈ dualFiltration (chart.frame (withLineCoordinate x 0)) (cutoff + (m + 1)),
      w ᵥ* s.i.map iC = v

lemma nonempty_detectorJetFrame : Nonempty (DetectorJetFrame s) := by
  have ht : hodgeF (s.E.hodgeAction (withLineCoordinate x 0)) 1 = ⊥ := by
    have e := s.agrees.self_of_nhds
    dsimp only at e
    rw [e, Path.segment_same]
    exact s.isWeightAdapted.F_one
  obtain ⟨F, l⟩ := exists_localHodgeFrame s.good s.center ht
  have tr : F.Transverse (withLineCoordinate x 0) :=
    .of_horizontal l.analytic _ l.realizes s.horiz
  obtain ⟨κ, D, d⟩ := s.detects
  obtain ⟨sensor, sur⟩ := arcFiltrationDetector_of_detectsRows (tr.curve (analyticAt_withLineCoordinate x 0)).1
    ((analyticAt_withLineCoordinate x 0).continuousAt.eventually l.realizes) d
  exact ⟨⟨F, l, tr, κ, D, sensor, sur⟩⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
