module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Reservoir

/-!
# A full-length string as a ledger of nonvanishing references
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)

structure Staff (q : Nat.Primes) (n : ℕ) (Y : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  cool : Cool ι Y
  tall : Tall K e ι q (n + 1) Y
  dim : Y.dim = n + 1

class HasStaff : Prop where
  get {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} :
    Ground K e ι → ∀ q n, ∃ Y, Staff K e ι q n Y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
