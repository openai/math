module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tuning

/-!
# Frozen tests for variable dust
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

open Supply Vacuum Dust Filter Strings

variable {I : Type} {N : I → Ac.{0}} [∀ i, Tensor (N i)]

/-- Counterpart of Exact.fee and Gate for variable-arity and
variable-width fees. -/
structure Yield
    (U : UFrame I) (S : Shelf) (T : Tune)
    (r : I → RateCard) (c : ∀ i, Cost (N i))
    (w : ∀ i, Weave (N i) Badge)
    (ar : Badges → ℕ+)
    (vol : ℕ → (Col → ℝ) → ℝ) : Prop where
  fee {s L d a} {t : Tuning} :
    (∀ Y ∈ Cell.G d, t.arity Y = ar Y) → Fee S s L d a t →
      AtMost U (fun i => ((w i).cell d).null (c i) / (r i).unit d.A)
        (vol s (ray L (a - t.debt d.G)))
  gate :
    ∀ R ε δ, 0 < R → 0 < ε → 0 < δ →
      ∀ s L d a (t : Tuning) X, (∀ Y ∈ Cell.G d, t.arity Y = ar Y) →
        Fee S s L d a t → S.Unary s X → S.Appends L d X →
        a ≤ R → UpTo R X → δ ≤ a - t.debt d.G →
        (∀ Y ∈ d.G, t.width Y ≤ min R (T.grain R ε δ)) →
        ∀ᶠ i in U.f, ∀ v : Spigot ((w i).v d), v.Rotor (c i).rank →
          (c i).loss ((w i).gate X d v) ≤ ε * (r i).unit X

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
