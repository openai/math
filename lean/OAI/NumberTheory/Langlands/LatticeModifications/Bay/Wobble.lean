module

public import OAI.NumberTheory.Langlands.LatticeModifications.Linked

/-!
# Tube geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}

namespace Bay

variable {v : Venue l y} {Z : Finset ℕ}

structure Wobble (j : Z) (x z : v.Pose Z) : Prop where
  offset : z.offset = x.offset
  label : z.label j = x.label j
  rest (i) : i ≠ j → z.pair i = x.pair i

structure Tube (j : Z) (w : S.clock.Panel → ℝ) (T k u : ℝ)
    (f : ℝ → v.Pose Z → ℝ) : Prop where
  baseline : ∀ t ∈ Set.Icc 0 T, ∀ x, f 0 x ≤ f t x
  axis : ∀ t ∈ Set.Ioo 0 T, ∀ x, f 0 x < f t x →
      f t x ≤ f 0 x + k*t ∧
      (∀ z, Wobble j x z → f 0 x ≤ f 0 z) ∧
      ∃ b, (v.quake j).Contact w (u*t) b ((x.pair j).string false) ∧
        ∀ r ∈ Set.Ioc 0 T, ∀ z, Wobble j x z →
          (v.quake j).Contact w (u*r) b ((z.pair j).string false) →
            f 0 x + k*r ≤ f r z

end Bay

end OAI.NumberTheory.Langlands.LatticeModifications
