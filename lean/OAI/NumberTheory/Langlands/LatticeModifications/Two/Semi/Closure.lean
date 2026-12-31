module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Generate
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi.Lang
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure

/-! Activation for Lang supplement. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi
open Generate Return

attribute [local instance] wittPower
  RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {p n : ℕ} [Fact p.Prime] {k V : Type} [Field k] [CharP k p] [PerfectRing k p]
    [AddCommGroup V] [Module (WittVector p k) V]
    (f : V ≃ₛₗ[(WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k)] V)
    {L M : Submodule (WittVector p k) V}

/-- In particular geometric intervals for arbitrary semilinear φ
(as in §2, preserving some reference lattice) admit portraits. -/
theorem algClosed [IsAlgClosed k]
    (reference : IsLattice (p : WittVector p k) n L)
    (onto : turn f L = L)
    (lattice : IsLattice (p : WittVector p k) n M)
    (stable : turn f M ≤ M) :
    Nonempty (Portrait p n (p : WittVector p k) WittVector.constantCoeff M f) :=
  have := Concrete.activateIntegralLang p n Unit
  witt_interval f reference (generated f reference onto) lattice stable

end OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi
