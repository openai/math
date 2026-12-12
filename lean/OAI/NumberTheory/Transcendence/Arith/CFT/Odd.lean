module

public import OAI.NumberTheory.Transcendence.Arith.Arch
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.CFT.Char

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local

namespace Arith.CFT.Char

variable {K : IntermediateField ℚ ℂ}

/-- Totally odd character of a totally real field. -/
def IsOdd [NumberField K] [IsTotallyReal K] (χ : GalChar K) : Prop :=
  ∀ g, χ (archConjK K g) = -1

/-- Nontrivial on the kernel of cyclotomy at p. -/
def Good (χ : GalChar K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ g : GK K, cycQ p g = 1 ∧ χ g ≠ 1

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
