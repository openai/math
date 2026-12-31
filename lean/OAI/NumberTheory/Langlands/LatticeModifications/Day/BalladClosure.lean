module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Ballad
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Meter
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AirwavesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Firing
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure

/-! Meter dilation reduces leg-only scalar ratios to `QuasiDouble`. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter Notary
open Point
open scoped AG.Concrete Concrete

variable [DayKit]

theorem duetLaw :
    ∀ᶠ t in daytime, ∀ c > 0, DuetLaw t.d t.W.good c := by
  have := haveTrajectory
  have := ShellProof.shellAPI
  filter_upwards [telephony, solarium] with t phone sol
  intro c hc
  refine DuetLaw.scale ?_ hc
  intro I U T _ _ z A b f u φ p q gp gq h
  have aux (r : Claim _ T) (v : r.Soloist U A b f φ 1) :
      r.Vibrato U A b f φ :=
    ⟨v.shaft, v.slot, fun i => (v.hub i).trans (one_mul _), v.climate, v.beat⟩
  have hh : QuasiDouble t.d U z A b f φ p q :=
    ⟨h.fst, h.snd, aux _ h.first, aux _ h.second, h.mask, h.yaw,
      funext h.spans, h.shares⟩
  exact (YellowLaw.daisy (phone.yellowLaw t.d) gp gq hh
    (fun _ d => Claim.daisy d.fst d.snd (sol.bright gp) (sol.bright gq))).leads


theorem cantabile :
    ∀ᶠ t in daytime, ∀ c > 0, Cantabile t.d t.W.good c := by
  filter_upwards [duetLaw] with t h
  exact fun c hc => DuetLaw.cantabile (h c hc)

end OAI.NumberTheory.Langlands.LatticeModifications.Day

