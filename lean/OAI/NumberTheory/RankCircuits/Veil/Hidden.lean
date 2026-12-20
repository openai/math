module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Veil.Fade
public import OAI.NumberTheory.RankCircuits.Carillon.Drain
public import OAI.NumberTheory.RankCircuits.Lantern.Still

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
set_option linter.unusedSectionVars false

variable (z : Archive) [z.Ukulele] [z.Printer]
variable {B C : Obj.{0}}
open Hearth

open Harp
variable [z.Weld] [z.PrinterOK] {z} {p : Permit} {f : Fuel} {k : ℝˢ} {Y : z.Z.Pt}

theorem Node.fits_gS (h : z.Node p Y) : Y.Fits gS := ⟨_, by rtrop, h.visored⟩

theorem Fired.hidden [z.RichHarp] (h : z.Fired p (.burn f k) Y)
    {c} (d : c ∣ masterN z.E) {ρ : Registry z.E}
    (paid : ∀ i, ρ i ≠ 0 → ∃ t, f.Has (ifst i) t ∧
      gS.Tiny ((c:ℝˢ)^2 * price z.E (ifst i) t (isnd i))) :
    Y.Near gS (z.sound (veil c ρ) Y) := by
  have o : z.Node p Y := h.output
  refine near_veil d o.fits_gS o.gentle ?_
  intro i ne
  obtain ⟨t,v,s⟩ := paid i ne
  have cap := (h.sloped z.depot v).cap
  unfold Instrument.rateAt at cap
  exact ⟨t, ((Tag.ok_burn ..).mp h.ok).1.cap v, by rtrop only [cap], s⟩

end Archive
end OAI.NumberTheory.RankCircuits
