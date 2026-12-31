module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular.WireProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Pane
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-!
# Bare widening via the standard window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Probe PIT Supply Lab

variable [CanvasLaw] [CastLaw] [Test.RFLaw] [DayLaw] [Forge.DialLaw]

theorem spanBuild : SpanLaw where
  widens h _ _ F _ a c :=
    let ⟨_,k⟩ := h
    (k.fromCommon a a.yr.choose_spec.anchor a.wide.choose_spec.anchor
      F.window_enters F.window_covers c).1

theorem wireBuild : WireLaw where
  certifies h _ _ F _ a _ _ _ v c :=
    (h.fromCommon a a.yr.choose_spec.anchor a.wide.choose_spec.anchor
      F.window_enters F.window_covers c).2 v

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
