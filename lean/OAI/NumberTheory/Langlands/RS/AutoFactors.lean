module

public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.RS.Factored
public import OAI.NumberTheory.Langlands.RSGeneric

/-! Factorization data for automorphic Whittaker coefficients. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- A factorization, with Whittaker test vectors. -/
structure AutoFactors
    (ψ : AddCharacter (Adele F)) (π : AutoFamily F n)
    (x : ∀ v, (π v).rep) (W : MGL n (Adele F) → ℂ)
    (w : ∀ v : Place F, MGL n v.Comp → ℂ) (c : ℂ) : Prop where
  generic : π.Generic
  factored : Factored W w c
  ne (v) : w v ≠ 0
  scalar : c ≠ 0
  wh (v) : (ψ.loc v).IsWhittaker (w v)
  finite (v) :
    ∃ L ∈ BZ.wh (ψ.loc (.finite v)) (π (.finite v)).rep.sm, L ≠ 0 ∧
      ∀ y, y.val = x (.finite v) →
        ∀ g, w (.finite v) g = L ((π (.finite v)).rep.sm.ρ g y)
  infinite (v) :
    ∃ L ∈ Arch.wh (ψ.loc (.infinite v)) (π (.infinite v)).rep, L ≠ 0 ∧
      ∀ y, y.val = x (.infinite v) →
        ∀ g, w (.infinite v) g = L ((π (.infinite v)).rep.sρ g y)

end OAI.NumberTheory.Langlands.RS
