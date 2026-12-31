module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeMatrix
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeLipschitz
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.TapeScale
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.StepProof
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model.OverlapLaws

/-! Tape volume geometry under the P1 kernel and arithmetic APIs. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Arith

theorem geometry [KernelAPI] [FocusSlopeAPI] [ChargeTensorAPI] : VolumeGeometry where
  exists_volume := by
    intros; rename_i ht p _ _ hw
    have h := model ht hw
    exact ⟨h.V, {
      n_pos := p.dim_pos
      pos := h.pos
      perm := fun e _ hd => h.perm e hd
      congr := fun hd _ => h.congr_matrix hd
      empty := h.empty
      split := h.split
      range := h.range
      width_diff := h.width_diff
      homogeneous := h.homogeneous
      scale := h.scale_law
      lipschitz := fun hx => h.lipschitz hx
      step := h.step
      two := h.two
      projection := h.projection
      overlap := h.overlap
    }, h.realizes⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
