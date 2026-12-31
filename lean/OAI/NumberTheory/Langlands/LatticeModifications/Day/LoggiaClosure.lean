module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Loggia
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rotunda
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AirwavesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Firing
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ArcadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PostalClosure

/-! Solarium coherence and the peer treaty. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open Point Notary
open scoped AG.Concrete Concrete

theorem solarium_beaming [DayKit] :
    ∀ᶠ t in daytime, ∀ D : Daylight t.S, D.Beaming t.c → t.W.Solarium t.c D := by
  have := haveTrajectory
  have := ShellProof.shellAPI
  filter_upwards [arcade_beaming, settles_beaming, telephony] with t arcade mail phone D beam
  have light {o l} (g : t.W.good o l) : o.Bright l D :=
    Beacon.bright_const_iff.mp (fun I => arcade D beam _ _ (g.green I))
  refine ⟨beam, light, ?_, ⟨?_,?_⟩⟩
  · intro o l g _ I _ _ _ _ _ v
    exact Atrium.prismatic (o := Beacon.const I o) (fun _ => g.2) v
  · intro I _ _ _ _ _ _ _ _ _ _ _ g fit morn
    exact mail D beam _ _ (g.green I) fit morn
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ gp gq h
    exact (YellowLaw.daisy (phone.yellowLaw D) gp gq h.quasi
      (fun _ d => Claim.daisy d.fst d.snd (light gp) (light gq))).leads

theorem solarium [DayKit] :
    ∀ᶠ t in daytime, t.W.Solarium t.c t.d := by
  filter_upwards [solarium_beaming, beaming] with t s b using s _ b

end OAI.NumberTheory.Langlands.LatticeModifications.Day
