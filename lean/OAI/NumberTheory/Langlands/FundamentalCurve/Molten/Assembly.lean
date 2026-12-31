module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Theorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Bill
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Reentry
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Detect
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Support
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Restore
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Slots

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Jet Arith

private theorem fixed {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {l : t.Label G} {m : PrimeMotion P G} (a : CoreMotionLaws l m.sample)
    {p} (hp : p ∈ t.uses) (e : P.Eval p) :
    ∀ z ∈ tangent m p e, ∀ w, 0 ≤ w → ∀ f,
      e.tanGap (P.spec p) (t.T w) (l.kernel w f) (l.kernel w (f.right z)) = 0 := by
  intro z hz w hw f
  exact le_antisymm ((e.tanGap_le_tanDist ..).trans_eq (a.kernel hp hz hw f)) (e.tanGap_nonneg ..)

public theorem assembly [SetupAPI] [MotionAPI] [CoreAPI] [SpCylAPI] [EvalRank]
    [RankQuotients.{0}] [HaveTapeRow] [HaveTapeTransfer] [HaveTapeRank]
    [ModesTheory.{0}] [WaveTheory.{0}] (budget : ∀ R, Excess R) :
    Theorem where
  cosets phase full p hp e := by
    have a := MotionAPI.motion phase.jetSetup full
    have r := pulse a hp e
    have c := (reentry phase hp a phase.jetSetup.good.sample.action e).1
    refine ⟨r,c,?_⟩
    obtain ⟨D,eq⟩ := r.group
    rw [eq]
    have cl := r.closed
    have f := fixed a hp e
    rw [eq] at cl f
    exact detected phase.tape phase.label hp e D cl f
  contact {R} _ _ _ _ _ _ _ _ _ _ _ _ phase full := by
    refine ⟨phase.spectral_energy.spectrum.isLieWave, ?_⟩
    intro W wave
    have := budget R
    have a := MotionAPI.motion phase.jetSetup full
    refine (fun c => ⟨c,restore phase a c⟩) ?_
    intro p hp
    have ht := phase.tape
    have hl := phase.label
    have run := reentry phase hp a phase.jetSetup.good.sample.action
    exact {
      slots := fun r e _ _ hf hg _ _ hab => slot_contact ht hl hp e r hf hg hab
      increments := fun r e => (run e).2 r
      mass := mass wave p
      expected := fun r => expected phase hp r (fun e => (run e).2 r) wave
      support := fun _ hj => support_eq ht hl hp hj (fixed a hp)
        (fun r e => (run e).2 r) (fun r => expected phase hp r (fun e => (run e).2 r) wave)
      stable := fun r e _ _ hf hg _ hd => contact_stable ht hl hp e r
        (fun s => expected phase hp s (fun e => (run e).2 s) wave) hf hg hd
    }

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
