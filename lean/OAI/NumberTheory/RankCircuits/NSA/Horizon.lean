/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.RankCircuits.NSA.Sequences

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

def horizonN : ℕˢ := ★[i := idx](max i (horizonCount i))

@[internal] def underN (δ b : ℕˢ) (n : ℕ) : Prop := ★(b ≤ δ ^ n)

class Testable (A : Obj) : Prop where
  finite : HFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

/-- Plot indices: testable types in a common universe. -/
structure Probe where
  obj : Obj.{3}
  test : Testable obj

attribute [coe] Probe.obj
instance : Coe Probe Obj := ⟨Probe.obj⟩
instance : CoeSort Probe (Type 3) := ⟨fun I => I.obj.El⟩
attribute [instance] Probe.test

end OAI.NumberTheory.RankCircuits.NSA
