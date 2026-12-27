module

public import Mathlib.NumberTheory.Padics.RingHoms
public import OAI.RingTheory.LocalRing.PrincipalMaximalIdeal

/-!
# Residue field

We record as instances that `p` is a regular generator of the maximal ideal and that the residue
field is finite.
-/

public section

namespace OAI.NumberTheory.Padics

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

instance isRegularMaximalIdealGenerator :
    RingTheory.LocalRing.IsRegularMaximalIdealGenerator (p : ℤ_[p]) where
  maximalIdeal_eq_span := PadicInt.maximalIdeal_eq_span_p
  isRegular := .of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

instance padicResidueFinite : Finite (ResidueField ℤ_[p]) :=
  Finite.of_injective (PadicInt.residueField (p := p)) (PadicInt.residueField (p := p)).injective

/-- The residue field of the $p$-adic integers has $p$ elements. -/
@[simp] theorem card_residueField : Nat.card (ResidueField ℤ_[p]) = p :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)

end OAI.NumberTheory.Padics

end
