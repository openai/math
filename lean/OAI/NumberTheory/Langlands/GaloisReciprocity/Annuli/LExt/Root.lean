module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Root sharp condition
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

variable {p : ℕ} [Fact p.Prime]

/-- Root sharp condition (no equivariance on the lift). -/
def LExt.Root (K : LExt p) (π : K) (g : Gp p) (z : Tilt p (Cp p)) : Prop :=
  z.sharp = algebraMap (QpBar p) (Cp p) (g π)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
