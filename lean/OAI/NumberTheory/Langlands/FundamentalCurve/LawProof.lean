module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Pull
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Ascent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic
import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Jet law at arbitrary level
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level Jet Filter

section
variable [LevelSourceAPI]
  {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {A : B.R.Bundle}

private lemma dense_core [TowerCompletionAPI] (hA : A.Neutral)
    (X : A.Cut) (hx : T.sample.Core A X) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ q : LieQuotient T.K in atTop, ∃ Y, (lie q).sample.Core A Y ∧ dist X Y ≤ ε := by
  have mem := ((full (T := T)).mem_iff_core (Y := hA.inN) X).mpr hx
  have cl := (T.complete.completedBy.mem_iff (X := hA.inN) X).mp mem
  obtain ⟨Y, ⟨q, hy⟩, d⟩ := Metric.mem_closure_iff.mp cl ε he
  have core : (lie q).sample.Core A Y := ((lie q).mem_iff_core (Y := hA.inN) Y).mp hy
  filter_upwards [eventually_ge_atTop q] with q' le
  exact ⟨Y, sample_core_mono (lie_le_lie.mpr le) core, d.le⟩

variable [HaveTiltTrick] [JetLevelAPI] [SetupAPI] [GenericAPI] [JetLaw.API]
  {r : ℝ} {t : Tape B.P r} {port : Port r} {w : ℝ}

private lemma lie_law {q : LieQuotient T.K} {l : t.Label q.G}
    (hl : (lie q).IsTape l) (γ : ReturnGerm B.P) (hc : JetLaw.Control γ A)
    {f : Profile q.G} (fit : port.Fits w f) (hA : A.Neutral) :
    JetLaw.Law (lie q).sample γ t.mult (port.F l w) f
      (jet l (lie q).sample port w f A) := by
  obtain ⟨hf, m, hm, hp, ph⟩ := (isTape_lie _).mp hl
  have packet : PacketMap (.id _) l l := ⟨fun x => ⟨x, rfl⟩, fun _ _ _ => rfl⟩
  have map : JetMap (.id _) l (lie q).sample l m.sample :=
    packet.jetMap hl.jetSetup.genericLaws ph.jetSetup.genericLaws
      (hp.sample_theta hm)
      (fun hx => (hp.sample_core hm _ _).mpr hx)
      (fun _ z => hp.sample_act hm z)
      (fun _ _ _ => (hp.sample_sections hm ..).symm)
  intro ι e
  exact JetLaw.Law.descend map (lie q).sample_action hc fit
    (JetLaw.API.phase ph hf γ fit hA) e

end

public theorem JetLevelLawAPI.of_phase
    [HaveTiltTrick] [JetLevelAPI] [SetupAPI] [GenericAPI] [JetLaw.API]
    [LevelSourceAPI] [TowerCompletionAPI] :
    JetLevelLawAPI where
  toJetLevelAPI := inferInstance
  jetLaw := by
    intro B _ T _ _ r t L l hl γ port w f fit A hA
    have hc := JetLaw.API.control hl.tape.places hl.tape.sparse γ A
    cases L with
    | lie q => intro ι e; exact lie_law hl γ hc fit hA e
    | full =>
      intro ι e
      exact JetLaw.law_of_lie (G:=T.K)
        (full (T:=T)).sample_action hc hl.tape.mult_pos.le hl.jetSetup.genericLaws fit
        (fun q => (lie q).sample) (hl.jetMap_lie)
        (dense_core hA)
        (fun q => (lie q).sample_action)
        (fun q _ h => lie_law (hl.lie q) γ hc h hA)
        e
