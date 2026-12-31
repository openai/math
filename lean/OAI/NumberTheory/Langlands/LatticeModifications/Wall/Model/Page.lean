module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! Passing a relative equivariant polarization to the special fiber. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {M : Model O T}

public theorem Model.Valid.sp_out (h : M.Valid) :
    M.special.Valid := by
  have := landAPI S
  have := chartedAPI R.k
  have sq : IsPullback M.spIncl M.special.map M.map O.spIncl := pb.isPullback ..
  exact ⟨h.layer, h.charted.pullback h.layer.habit.chart_sp h.layer.charted sq,
    h.proper.base sq⟩

public theorem Model.Polarized.sp_out (h : M.Polarized) :
    M.special.Polarized := by
  have sq : IsPullback M.spIncl M.special.map M.map O.spIncl := pb.isPullback ..
  obtain ⟨L, amp⟩ := h.ample
  exact ⟨h.toValid.sp_out, L.line.pull M.gdSp, amp.base sq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
