module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sewn
public import OAI.NumberTheory.Langlands.LatticeModifications.Census

/-!
# Needle supply for a crown

The 'sewing' guarantee asks that at arbitrarily late stages both
frames are readable through the needles. Used in choosing a stage
for the unary album.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Census

open Wall

structure Sewing (c : Census) : Prop where
  sewn {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} {k : Crown D} : c.accept k →
    ∀ (X : D.Rig), k.on X → ∀ (n : ℕ), 1 ≤ n →
      ∃ (Y : D.Rig) (_ : X ≤ Y) (hY : k.on Y), n ≤ Y.O.level ∧
        D.Sewn Y g.top n ((k.dye Y hY).strip g.top)

end OAI.NumberTheory.Langlands.LatticeModifications.Census
