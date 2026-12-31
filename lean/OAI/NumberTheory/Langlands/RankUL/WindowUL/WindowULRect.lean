module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.RankUL.WindowUL
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceULApart
import OAI.NumberTheory.Langlands.RankUL.ArrayUL

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL.WindowUL

open ArithmeticIntersections.Packet Filter

variable {I : Type} {U : UFrame I} {S : I → Space} {T : Space}
  {Q : Space.UL U S T} {W : ∀ i, (S i).Window} {V : T.Window}

theorem rect (h : Q.WindowUL W V) (hr : ∀ᶠ i in U.f, (W i).Rect) :
    V.Rect := by
  intro a b x y d
  obtain ⟨p,q,rfl,rfl,hd⟩ := Q.exists_apart d
  rw [← Q.cls_rect, ← h.cls_sp, ← h.cls_sp, ← h.cls_sp, ← h.cls_rect]
  exact h.cls_congr (hr.mono fun i hi => hi _ _ (hd i))

end OAI.NumberTheory.Langlands.RankUL.WindowUL
