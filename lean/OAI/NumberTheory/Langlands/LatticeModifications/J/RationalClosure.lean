module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.Rational
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure

/-! Rational stabilizer volume, closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.J
open AG latSpace

public theorem rational_stabilizer
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
    {A : CommAlgCat.{0} k} [PerfectRing A p]
    (hA : IsField A)
    {L : latSpace p k n E A} (hL : (F p k n 1 σ).app L = L) :
    IsOpen {j : J p k n σ | (translate j).app L = L} ∧
    haar p k n σ {j | (translate j).app L = L} = 1 := by
  have := allValid
  have := Concrete.activatePostmarkAPI p k n E
  exact rational_volume hA hL

end OAI.NumberTheory.Langlands.LatticeModifications.J
