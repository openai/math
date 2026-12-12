module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.NSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader

/-! # The jumps and Tate period on Nori systems -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

theorem NGaugeJumps.assemblyStep [MumfordTate.EmptyNatural] [Cell.Frames.Existence] :
    NGaugeJumps where
  exists_gauge σ hσ :=
    ⟨MumfordTate.jumpGauge qbarMap σ, fun {_} _ _ {_ _} r => (MumfordTate.EmptyNatural.natural qbar).jump .val hσ r⟩

lemma gm_frames_nsys [Geo.Comparison] [GmPeriodDlog] :
    (Gm.frames qbarMap).nsys.dual = nTate := by
  refine RSys.ext ?_ rfl
  rw [RSys.dual_P, glDual_unit, Cell.Frames.nsys_P, Gm.frames_period_inv]
  rfl

theorem NTateTheory.assemblyStep [Geo.Comparison] [GmPeriodDlog] : NTateTheory where
  exists_frame := ⟨_, gm_frames_nsys⟩

end OAI.NumberTheory.Transcendence.MixedTate
