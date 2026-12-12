module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.RationalTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FixedWidth

/-!
Proof adapting Trial in FlagTests.CoordinateTestBounds; now streamlined so that CoordinateTestBounds
uses MarkedLines. `positive_of_rat` moved here from there; adapting Conjecture.Template.Width
(Dense, Probes).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel GHZ.Apartment Filter Topology

namespace Spring
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {T : Tent X Y}

lemma positive_of_rat [CAT.Space X] [CAT.Space Y] (s : Spring T)
    (h : ∀ b u t : ℚ, dist (T.single (b,u)) (T.single (b,t)) ^ 2 =
      T.rate / 2 * ((u : ℝ)-t)^2) :
    Positive T := by
  have hp : Continuous T.single := by
    refine continuous_iff_continuousAt.mpr fun q =>
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun p => Real.le_sqrt_of_sq_le (s.single trivial trivial)) ?_)
    have f : Continuous (fun p => Real.sqrt (T.area.d p q)) := by
      simp_rw [T.area_d]
      fun_prop
    simpa only [T.area.self, Real.sqrt_zero] using f.tendsto q
  suffices T.Full from fun _ _ _ _ => this.single _ _
  apply s.full_of_top
  exact Rat.denseRange_cast.induction_on₃ (isClosed_eq (by fun_prop) (by fun_prop)) h

end Spring

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.MarkedLines

open FlagTests OAI.NumberTheory.Transcendence.Schanuel
open ShiftedLattice FlagTests.Screen

open GHZ.Apartment

public theorem rationalPositivity_holds [ColdSwitchLaws] [Slate] : Claim := by
  refine ⟨inferInstance, ?_⟩
  intro _ ι C n v L h ha hl X g hx hx0 hm
  suffices (live C).Spot X from (h.admissibleTracks hx ha hl hx0).win this
  apply (camp_pos g).mp
  apply (h.light.spring hx _).positive_of_rat
  change Top C X g
  rcases hm with t|f
  · exact t
  intro b u t
  let w (a : ℚ) := Track.signedAt X g b a
  have e (a d : ℚ) :
      call ((live C).view (w a)) ((live C).view (w d)) =
      call (n.screen.view (w a)) (n.screen.view (w d)) :=
    Rat.denseRange_cast.equalizer (continuous_call ..) (continuous_call ..)
      (funext (fun s => (f b a d s).symm))
  refine (congrArg (·^2) (GHZ.dist_eq_of_call (e u t) (e t u))).trans ?_
  refine (h.toRealizesProfiles.shiny.single_iso hx g (b,u) (b,t)).trans ?_
  rw [Tent.area_d]
  simp

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.MarkedLines
