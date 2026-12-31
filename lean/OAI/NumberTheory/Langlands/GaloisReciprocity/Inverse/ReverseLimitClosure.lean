module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.ReverseLimit
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-! Closure wrapper for prop:reverse-limit. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open _root_.Filter

theorem interpolation {F : Type} [Field F] [NumberField F]
    {S : Set (FinPlace F)}
    {L K : Type}
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (t : FinPlace F → ℕ → integers L) (i : integers L →+* integers K)
    (d : ℕ)
    (hS : S ∈ degreeOne F) (hi : Function.Injective i) (hc : Continuous i)
    (h : ∃ᶠ k in atTop, Approx S t i d k) :
    ∃ f, Interpolated S t d f := by
  have := PNT.frobeniusDensity
  exact reverse_limit t i d hS hi hc h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
