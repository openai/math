module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZ
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsExp
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Arithmetic input for the Hoffman argument

We need a certain cocycle and transport of rational relations. The
intended source is absolute Galois acting on a path torsor, at the
prime 2. Think of the straight path δ : 0 → 1 with tangential ends
in the thrice punctured line. Use categorical composition syntax, so
the **rightmost** path is traversed first. Loops based at 0 live in
a noncommutative power-series algebra via Magnus coordinates: the loop
around 0 goes to 1 + X, the loop around 1 (transported via δ) goes
to 1 + Y. The action is recorded by h(σ) for the difference loop
δ⁻¹ σ(δ), and by φ(σ) for the endomorphism on loops based at 0.

Here we isolate the properties used in deducing independence.
Explicit formulas for φ are only needed for a few cyclotomic characters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series

/-- Period of a positive loop. -/
def period : ℂ := 2 * Real.pi * Complex.I

/-- Tuple of word periods together with one extra number. -/
def tuple (A : Words ℂ Bool) (z : ℂ) : Option (List Bool) → ℂ
  | none => z
  | some w => A w

local notation "R" => ℤ_[2]

/-- Cocycle with transport property. -/
structure Actor (A : Words ℂ Bool) (Γ : Type*) [Group Γ] [TopologicalSpace Γ] where
  kz : IsKZ A
  compact : CompactSpace Γ
  ι : R →+* ℂ
  injective : Function.Injective ι

  /-- Cyclotomic character -/
  χ : Γ →* R
  /-- Complex conjugation -/
  c : Γ
  g : Γ
  χ_c : χ c = -1
  χ_g : χ g = 5
  continuous_χ : Continuous χ

  h : Γ → Words R Bool
  φ : Γ → Words R Bool →ₐ[R] Words R Bool
  continuous_h (w : List Bool) : Continuous fun s => h s w
  aug_h (s : Γ) : aug (h s) = 1
  h_one : h 1 = 1
  h_mul (s t : Γ) : h (s * t) = h s * φ s (h t)
  h_c : h c = 1

  aug_φ (s : Γ) (a) : aug (φ s a) = aug a
  φ_ker {s : Γ} (hs : χ s = 1) :
    φ s (1 + X false) = 1 + X false ∧
    h s * φ s (1 + X true) = (1 + X true) * h s
  φ_g :
    φ g (1 + X false) = (1 + X false) ^ 5 ∧
    h g * φ g (1 + X true) = (1 + X true) ^ 5 * h g
  φ_c (b : Bool) : (1 + X b) * φ c (1 + X b) = 1

  /-- From loops to their iterated-integral series -/
  ψ : Words ℂ Bool →ₐ[ℂ] Words ℂ Bool
  aug_ψ (a) : aug (ψ a) = aug a
  ψ_X : ψ (1 + X false) = exp (period • X false)
  ψ_Y : A * ψ (1 + X true) = exp (period • X true) * A

  transfer (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ) :
    MvPolynomial.aeval (tuple A period) p = 0 →
    MvPolynomial.aeval (tuple (A * ψ (Series.map ι (h s))) (ι (χ s) * period)) p = 0

/-- Assembly node: existence of the cocycle with the required properties. -/
def ActorAssembly : Prop :=
  ∃ (A : Words ℂ Bool) (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ),
    Nonempty (Actor A Γ)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
