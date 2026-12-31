module

public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.NumberTheory.Langlands.LocalChar.Unramified

/-!
# Suitable unitary cuspidal representations exist globally
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open Langlands.BZ

/-- Paper 6, pu:globalization (including central character
prescription), and corollaries supplying auxiliary cusp tests. -/
structure Globalization (F : Type) [Field F] [NumberField F] : Prop where
  single (v : FinPlace F) (σ : UPCusp v.Comp) :
    ∃ π : UCusp F σ.rank, (π.loc v.toPlace).toIrr = σ.toIrr ∧
      ∀ w : FinPlace F, w ≠ v → (π.loc w.toPlace).Spherical
  multi (n : ℕ) [NeZero n] (S : Finset (FinPlace F)) (hS : S.Nonempty)
      (σ : ∀ v : S, UPCusp v.val.Comp) (hσ : ∀ v, (σ v).rank = n)
      (χ : HeckeChar F) (hχ : χ.IsUnitary)
      (match_center : ∀ v : S, (σ v).central = χ.localComponent v.val.toPlace)
      (outside : ∀ v ∉ S, (χ.localComponent v.toPlace).Unramified) :
    ∃ π : UCusp F n, π.central = χ ∧
      (∀ v : S, (π.loc v.val.toPlace).toIrr = (σ v).toIrr) ∧
      (∀ v ∉ S, (π.loc v.toPlace).Spherical)
  test (n : ℕ) [NeZero n] (S : Finset (FinPlace F)) (hS : S.Nonempty) :
    ∃ π : UCusp F n,
      (∀ v ∈ S, ∃ σ : UPCusp v.Comp, (π.loc v.toPlace).toIrr = σ.toIrr) ∧
      (∀ v ∉ S, (π.loc v.toPlace).Spherical)
  nonempty (n : ℕ) [NeZero n] : Nonempty (UCusp F n)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
