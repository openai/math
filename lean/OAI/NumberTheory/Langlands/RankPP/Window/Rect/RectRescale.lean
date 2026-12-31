module

public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRescale
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankPP.Window

open ArithmeticIntersections.Packet

theorem Rect.rescale {S : RawSpace ℝ} {W : S.Window} (h : W.Rect)
    (r : ℝ) (hr : 0 < r) : (W.rescale r hr).Rect := by
  intro a b p q hpq
  simp [sp_rescale, h p q hpq]

end OAI.NumberTheory.Langlands.RankPP.Window
