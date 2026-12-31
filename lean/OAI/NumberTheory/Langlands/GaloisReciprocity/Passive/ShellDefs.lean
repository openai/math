module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Denom
public import OAI.NumberTheory.Langlands.Digit.Physical

/-!
# The sensor denominator acting on shell lattices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open Digit

variable (p : ℕ) [Fact p.Prime]
variable (T : ℝ) (m : ℕ) (D : Type) [AddCommGroup D]

/-- Multiplication by sensor denominator. -/
def denMap : Loc p (DA p D) →ₗ[AinfC p] Loc p (DA p D) :=
  den p T m • LinearMap.id

lemma denMap_apply (x) : denMap p T m D x = den p T m • x := rfl

/-- Shift standard by the padding. -/
def padded : DShell p D :=
  fun u => shift (padding p T m u) (std p _)

/-- Multiply the padded lattice by the sensor denominator. -/
def denShell : DShell p D :=
  fun u => (padded p T m D u).map (denMap p T m D)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
