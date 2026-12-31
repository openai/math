module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent

/-!
A wage is the sampled pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

variable {A : Venue L}

structure Sleeve (U : UFrame I) (V : I → Venue L) (F : A.C ⟶ (mix U V).C)
    (p : A.C.Obj → ℂ) (x : ∀ i, (V i).C.Obj → ℂ) : Prop where
  solvent : Solvent U V x
  eq : p = bill U V F x

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
