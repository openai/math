module

public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutDirect

/-! # Window rectangularity at untyped cuts -/

public section

namespace OAI.NumberTheory.Langlands.RankPP.Window

open ArithmeticIntersections.Packet

variable {R : Type} [CommRing R] [LinearOrder R] {S : RawSpace R} {W : S.Window}

theorem Rect.cut_tensor (h : W.Rect) {X Y : Cut S} (ha : Apart X Y) (hy : Y.Bare) :
    W.cut (X ⊗ᵤ Y) = W.cut X ⊗ᵤ W.cut Y := by
  obtain ⟨a,b,e,f,p,q,rfl,rfl,d,hpq⟩ := ha.exists_direct hy
  rw [Cut.tensor_place_of d, Obs.cut_place, Obs.cut_place, Obs.cut_place,
    Cut.tensor_place_of d, h p q hpq]

end OAI.NumberTheory.Langlands.RankPP.Window
