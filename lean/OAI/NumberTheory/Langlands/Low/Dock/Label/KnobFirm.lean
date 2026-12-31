module

public import OAI.NumberTheory.Langlands.Low.Dock.KnobLabel

/-!
# Firmness of knobs constructed from labels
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

namespace Label
variable {D : Dock B F} {L : Door B F}
  {G : TFun K B.N} {P : PackOn J K}
  (l : D.Label G P)

theorem knob_firm (h : D.Fits L) : (l.knob h).Firm := by
  intro i X
  obtain ⟨a, ha, hf⟩ := l.decoder i X
  refine ⟨a, ha, ?_⟩
  intro d hd p
  exact (hf d hd p.val).trans (congrArg _ (h hd p.property.pair))

end Label
end OAI.NumberTheory.Langlands.Low.Dock
