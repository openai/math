module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pipeline
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WPeriod
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Vision.Firing
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Vision.Project
import OAI.NumberTheory.Langlands.Calibration
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.SuccessAPI.WagersTests
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Weighing
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.BoilerProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Readout
import OAI.NumberTheory.Langlands.WeightMonodromy.PigmentProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PortalsFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.TransferBridgeFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.ArmyFinal
import OAI.NumberTheory.Langlands.EN.Screen.GuardLimit
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbePole
import OAI.NumberTheory.Langlands.BayProof
import OAI.NumberTheory.Langlands.EN.Env.EnvFinal
import OAI.NumberTheory.Langlands.BTProb.ProbLimitClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.Geometry.Langlands.SmoothingClosure
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.ArithmeticGeometry.Langlands.CutRepClosure
import OAI.NumberTheory.Langlands.EN.SortTheorem.SortFinal

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands Geometry.Langlands

open Bay EN

/-- Rank and power-test outcomes given the near-period hypotheses
at p (allowing the second sheet away from p with a direct law on
coinvariants). -/
theorem pipeline : Pipeline PeriodInput := by
  have := Env.proved
  have := SortTheorem.proved
  have := ultraResults
  have := cutRepAPI
  have := BTProb.hasLimits
  have := Screen.limitTheory
  have := patchTheorem
  have := pigmentTheorem
  have := Sight.Probe.probeAPI
  have ok : SuccessAPI (fun P => P.GoodTrace ∧ PeriodInput P) := by
    intro c ha hc
    obtain ⟨m, hm⟩ := muster c ha.1
    obtain ⟨n, hn⟩ := portals c ha.2
    refine ⟨max m n, fun s hs => ?_⟩
    obtain ⟨A, b, t, R, d⟩ := hm s fun i => (le_max_left ..).trans (hs i)
    obtain ⟨p, hp⟩ := hn s fun i => (le_max_right ..).trans (hs i)
    obtain ⟨v⟩ : Nonempty (b.Vision A) :=
      Vision.of_tanks smoothingAPI (Well.exists_tank _)
    exact calibration _ hc
      (Story.weighed (v.verse t d.hears) (v.sound t) d.repeats d.alert)
      (transferBridge t _ _ p d.sound d.jensen (v.sound t)
        (Vision.star smoothingAPI v d.sound) (v.furnace t boilerAPI) hp)
      hp.pens
  exact ⟨fun h k => ok.power ⟨h, k⟩, fun h k => ok.rank ⟨h, k⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
