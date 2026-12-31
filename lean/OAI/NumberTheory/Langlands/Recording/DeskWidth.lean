module

public import OAI.NumberTheory.Langlands.DeskRun
public import OAI.NumberTheory.Langlands.Recording.RoomParity
public import OAI.NumberTheory.Langlands.Recording.Wire
public import OAI.NumberTheory.Langlands.Score.WidthBounds

/-!
# Width lower bound for desk records

Interface, P4 readings. The cheap-parities hypothesis on splitting pair
layers is needed after realization; allowed further boosting there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands

open scoped Ac

namespace Desk

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
  {I L : Type} (R : Desk C I L) (f : TFun C D)

def room : Room I C := ⟨R.left, fun _ => R.right⟩

def roomPairs : R.room.PairLayers L := fun i _ => R.sheet i

abbrev roomVia := R.room.via f

abbrev roomPairsVia : (R.roomVia f).PairLayers L :=
  R.room.viaPairs R.roomPairs f

variable [Abel D] [Measured D]

def chance [Fintype I] (l : I → L) : ℝ :=
  ∏ i, len D (f (R.cell l i)) / len D (f (R.pair i))

def Cheap [Finite L] [LinearOrder L] (B δ ε : ℝ) : Prop :=
  ∀ m : Motion I D, m.Good B δ →
    ∃ b : (R.roomVia f).Boost, b.extra.Pos ∧
      Room.CheapLeft (b.pairs (R.roomPairsVia f)) m ε

end Desk

class HasDeskWidth : Prop where
  bound {C D : Ac.{0}} [Tensor C] [Abel C] [TensorExact C]
      [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D] [QLinear D]
      {I L S : Type} [LinearOrder I] [Fintype I] [LinearOrder L] [Fintype L] [Finite S]
      {R : Desk C I L} {f : TFun C D} {X : S → C} {p : S → Equiv.Perm I}
      {F : Score (Sb (bipro fun s => f (X s)))}
      {K scale B δ ε : ℝ}
      (hex : f.Exact) (hr : R.Ready) (ha : (R.roomVia f).Pos)
      (hf : F.L2) (hl : EventLoss F p K)
      (hx : 0 < len D (bipro fun s => f (X s)))
      (hk : 0 ≤ K) (hs : 0 < scale) (he : 0 ≤ ε)
      (hB : 2 * K * √(Fintype.card I) ≤ B * scale)
      (hd : 2 * bitCost F p ≤ δ * scale)
      (hc : R.Cheap f B δ ε) (x : S → ℝ) :
    F.width x - 4 * Score.chargeRms (fun s => f (X s)) x * ε * scale ≤
      ∑ l, R.chance f l * (R.run f p F l).width x

end OAI.NumberTheory.Langlands.Recording
