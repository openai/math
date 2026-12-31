module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Modification
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
public import OAI.NumberTheory.Langlands.BZCuspidality
public import OAI.NumberTheory.Langlands.RSCompletion
public import OAI.NumberTheory.Langlands.SatakeDefs

/-!
# Paper 6 (both editions), inverse pole criterion
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace Inverse

/-- The test restricted tensor product. The genericity hypothesis need not be
added with temperedness. We also drop the requirement that `S` include the
ramified places. -/
structure Test (S : Finset (FinPlace F)) (π : AutoFamily F n) : Prop where
  nonempty : S.Nonempty
  tempered : π.Tempered
  inside (v) : v ∈ S → BZ.Cuspidal (π (.finite v)).toIrr.rep
  outside (v) : v ∉ S → (π (.finite v)).Spherical

/-- `inv:pole`, in the equivalent form "there exists a test `τ` admitting
no pole-free successful modification (with the given bound)".
`growth` makes explicit that the trivial finite-place root growth included
in `HasContinuation` adds no hypothesis to meromorphic continuation. -/
structure Detection (S : Finset (FinPlace F)) (π : AutoFamily F n) : Prop where
  growth (m : ℕ) [NeZero m] (hm : m ≤ n) (τ : UCusp F m) (E : EulerData F)
    (h : ∀ v ∉ S, E.roots v = (π.pair τ.loc).roots v) :
    ∃ σ, E.HasGrowth σ
  detects (B : ℕ) :
    ∃ m ≤ n, ∃ (_ : NeZero m) (τ : UCusp F m), ∀ E,
      IsModification S B (π.pair τ.loc) E → HasPole E

end Inverse

variable (F n)

/-- `inv:pole`. -/
def PoleCriterion [NeZero n] : Prop :=
  ∀ S (π : AutoFamily F n), Inverse.Test S π → Inverse.Detection S π

/-- `inv:pole` holds assuming temperedness through the rank in question. -/
def BoundedPole : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n],
    Ramanujan F n → PoleCriterion F n

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
