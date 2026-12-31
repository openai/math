module

public import OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Libretto

/-!
# Score served under stronger band
-/
@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Score

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}
  {v : I → Venue l y} {Z : Finset ℕ} {M : Type*} {K : Type*} {L : K → Type*}
  [∀ k, Lattice (L k)] [∀ k, Ranked (L k)] [∀ k, Lowers (L k)]

def Served (s : Score v Z M K L) : Prop :=
  ∃ band', (∀ n B m, band' n B m → s.band n B m) ∧
    let s' := { s with band := band' }
    s'.Libretto ∧ s'.Sound

end OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Score
