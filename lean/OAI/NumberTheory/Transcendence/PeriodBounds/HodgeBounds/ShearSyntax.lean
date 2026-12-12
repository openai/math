module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BandLayout


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
open Matrix

variable {ι : Type} {I : ι → Type}
  [d : DecidableEq ι] [∀ i, Fintype (I i)]

def stop (rev : Bool) (M : Blocks I ℤ) : Blocks I ℤ := if rev then -M else M

variable [Digit] {K : Region} {X Y C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  (e : Rack I K X Y C)

/-- Conjugate through σ (arithmetic → Betti) on the main factor. -/
def soloist (σ : Equiv.Perm X) (hot rev : Bool) (M : Blocks I ℤ) : Equiv.Perm (X × Y) :=
  let p := σ.prodCongr (Equiv.refl Y)
  p.trans ((e.sweep hot (stop rev M)).trans p.symm)

/-- Spaces flattened at a marking. -/
def tabulate (σ : Equiv.Perm X) : X ≃ (AllReal I → Word K) × C :=
  σ.trans e.mainFlat.toEquiv

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
