module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Calibration

/-!
# Uniform elliptic calibration

The same calibration parameters must work at almost every scale along the ultrafilter.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open EllipticReturn Filter

def Lit {ι : Type} (M : DigitScale ι) [∀ i, (M.arena i).Buffered] : Prop :=
  ∃ R, ∀ᶠ i in M.U, HasCalibration R (M.arena i) (M.k i)

end OAI.NumberTheory.Transcendence.Schanuel
