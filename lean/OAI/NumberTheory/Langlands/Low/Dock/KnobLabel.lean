module

public import OAI.NumberTheory.Langlands.Low.Door.Knob
public import OAI.NumberTheory.Langlands.Low.Dock.Label
public import OAI.NumberTheory.Langlands.WireSys.Preamp

/-!
# From label to knob

Compatibility with an actual `Dock`. The knob is obtained by
restricting the label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Dock

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {B : Cloud} [B.Central] {F : TFun B.N (FB C)}
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S}

/-- The two readings agree wherever both are applicable. -/
def Fits (D : Dock B F) (L : Door B F) : Prop :=
  ∀ ⦃d⦄ (hd : 0 < d) ⦃X u⦄ ⦃a : Sb (B.W.eval d X)⦄, L.Pair hd u a → D.cut hd u = a

namespace Label
variable {D : Dock B F} {L : Door B F}
  {G : TFun K B.N} {P : PackOn J K}
  (l : D.Label G P)

def knob (h : D.Fits L) : L.Knob G P where
  ρ := l.ρ
  amp hd := (l.amp hd).pre ((L.sub hd).incl.pull G)
  dances hd := (l.dances hd).pre _
  base hd := WireSys.Emb.ext fun p =>
    (l.base hd p.val).trans (h hd p.property.pair)

end Label

end OAI.NumberTheory.Langlands.Low.Dock
