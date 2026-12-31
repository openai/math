module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regime
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Station

/-!
# Station fastest
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

abbrev Station.Fast (r : Station I l y) (U : UFrame I)
    (A : Badges) (k : ℕ) (f : Badge) :=
  FastestChip U (A.atSlot k) r.x (Function.swap r.micro) f

lemma Station.Fast.slot {r : Station I l y} {U : UFrame I} {A : Badges} {k f}
    (hr : r.Fast U A k f) : k ∈ A.slots :=
  Finset.mem_image.mpr ⟨f, (Badges.mem_atSlot.mp hr.1)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
