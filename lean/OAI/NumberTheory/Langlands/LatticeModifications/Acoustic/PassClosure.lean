module

public import OAI.NumberTheory.Langlands.LatticeModifications.Acoustic.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.RecordingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

/-!
# Station and site qualifications under headliner

Supplementary dictionary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Filter _root_.Topology

namespace Acoustic
open FieldSetup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
  {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B T R}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} [(B.prime p).Central]
  {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

theorem sites (hf : f.Headliner) (enc : Encore (B.prime p))
    (l : S.Scope p) (x : Chip) : siteLaw f l x := by
  have := haveTrajectory
  have := hf.blue
  have := hf.lift
  have := Campus.Close.feedbackKit
  have := Compression.Closure.thermalAPI
  have := Compression.Closure.thermalNaturalAPI
  have hd := hf.ready p
  exact site enc
    (Festival.recorded_of_valid f hf.screen hf.rate (Set.mem_univ _) hd.calibrated)
    hd.calibrated (FeedbackKit.feedback _ hd.rigorous)
    l.kinematics l.heights x

theorem stations (hf : f.Headliner) (enc : Encore (B.prime p))
    {l : S.Scope p} {r : Station I l y} {A : Badges} (hv : r.Valid U A) :
    stationLaw f r A U := by
  have := haveTrajectory
  have rp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have compact (k) : ∃ ρ > 0, IsCompact ((S.chartAt k).cube ρ) :=
    (rp.and ((FieldSetup.OkLie.chartAt_ok S.okLie k).toLocal.compact_cube.filter_mono
      nhdsWithin_le_nhds)).exists
  refine station (sites hf enc l) hv ?_ compact

  apply (eventually_all_finset A).mpr
  intro b hb
  obtain ⟨l,r⟩ := hv.strict b hb
  filter_upwards [hv.s.side b hb,
    (hv.s.color b hb).eventually (l.eventually.and r.eventually)] with i e h
  rw [e]
  exact h

end Acoustic
end OAI.NumberTheory.Langlands.LatticeModifications
