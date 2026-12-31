module

public import OAI.NumberTheory.Langlands.Shallow
public import OAI.NumberTheory.Langlands.Low.Door.Tunnel
public import OAI.NumberTheory.Langlands.DoorCenter

/-!
# Before or after the window
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C C' : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  [Abel C'] [TauDepth C'] [Measured C'] [LocalCore C'] [SemTensor C'] [TailTensor C']
  [Subsingleton (Eval C')]
  {A B : Cloud} [A.Central] [B.Central] [QLinear A.C] [QLinear B.C]
  {F : TFun A.N (FB C)} {G : TFun B.N (FB C')}
  {L : Door A F} {K : Door B G}

variable (t : Tunnel L K)
variable {e : {x : ℝ // 0 < x}} {X : A.N}
variable {p : Sb (win e (F X))}

abbrev showed (L : Door A F) (w : {x : ℝ // 0 < x}) (p : Sb (win e (F X))) : A.Window X e :=
  (L.center.pay w e).showCut (X := X) p

lemma Pair.showed {q} (h : L.Pair e.property p q) (w) :
    A.spread e X (showed L w p) = q :=
  Pair.spread (L := L.center) (X := X) (e := e) h w

lemma Tunnel.tint_showed (h : L.On e.property p) (w) :
    t.e.spree.tintWash e X (showed L w p) =
      showed K w (t.wash e.property p) := by
  apply (B.spread e _).injective
  erw [Cloud.Spree.spread_tintWash, h.pair.showed, (t.pair h.pair).showed]
  rfl

end OAI.NumberTheory.Langlands.Low.Door
