module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Packet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Amber
import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Develop
import OAI.NumberTheory.Langlands.FundamentalCurve.SpindleUpgrade

/-!
# Vistas closure

`PacketAPI` from specialization frame and calibration APIs.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Spec Spindle ArithmeticIntersections Arith ED
open scoped Ac Analysis.Langlands.Frobenius

theorem packetAPI [Division] [Serre.Available.{0}] [FrameAPI] [Calibration] :
    PacketAPI := by
  constructor
  intro I U R S _ _ _ G _ _ q d _ D L P p Q B C g s T i b f r F c u a m v ha hsplit h
  have hs : Scene g.raw T ((amber U R).map i) b f r :=
    ⟨h.seen, h.cube.raw, h.laws, h.frames⟩
  apply hs.develop h.ref h.valid _ h.lift h.films
  obtain ⟨F', c', hp, hv⟩ := h.double
  apply hs.firm h.ref hp h.valid hsplit hv
  · exact On.amber_clear (m := g.two) hs.goodPair (amber_map_tensor i i)
  · apply ha.upgrade (X := C ⊗ₒ C) (Scene.hub_rect (C := amber U R C)) hs.hub_top
    have he := (amber_map_tensor (i ⊗ₐ i) (i ⊗ₐ i)).trans
      (congrArg₂ (fun x y => x ⊗ₐ y) (amber_map_tensor i i) (amber_map_tensor i i))
    exact (On.amber_clear (m := g.four) (hs.quad hs.good) he).read (hs.read24 hs.good)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
