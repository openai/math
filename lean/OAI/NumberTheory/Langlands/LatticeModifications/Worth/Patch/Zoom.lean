module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Zoom

/-!
# Focusing a zoom

Only the fee and allowance targets are restricted to cropped masks.
Carriers still test the original masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch

open Stereo Primetime

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {t : Twin}

@[instance_reducible]
def focus (C : Patch S) (z : Zoom t (Mask S)) : Zoom t (Mask S) :=
  { z with
    xi i q b Ω := z.xi i q b (C.crop Ω)
    allow i q b b' Ω := z.allow i q b b' (C.crop Ω) }

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch
