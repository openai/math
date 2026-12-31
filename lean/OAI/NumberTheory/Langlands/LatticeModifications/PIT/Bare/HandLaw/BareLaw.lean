module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw

/-!
Bare reading criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

class Bare.HandLaw : Prop where
  kept {I : Type} {M : Machine I} [Serre.Available.{0}]
      {w : Wharf M} {v : Viewer M} :
    Bare.Dock w.st v.lamp → Keystone (bare w v) (bareOffice w.st.F v) →
      Kept (bare w v) (fun r => r = v.reader w.st.U)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
