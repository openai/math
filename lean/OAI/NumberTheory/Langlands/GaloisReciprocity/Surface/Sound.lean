module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Activation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Focus
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Half

/-!
# Pressure surface laws
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

/-- The basic laws to assume on a pressure surface. -/
structure Sound {K : Sky} {S : Static} (F : Surface K S) : Prop
    extends F.SlotLaw, F.LensLaw, F.FocusLaw, F.HalfLaw, F.ResponseLaw, F.PressureLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
