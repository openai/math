module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.PlacesDefs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# A short corollary for classical Hasse–Weil

A compact route to verify **part** of what's achieved. Constant coefficients.
L-function specified on the good factors by just point counts.
Analytic continuation, functional equations and zeros.

Less detail than our full theorem; in particular we leave some completion
data unspecified here (not trying to identify conductors or Hodge numbers).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory CategoryTheory Filter Topology

variable {F : Type} [Field F] [NumberField F]

def factor (roots : FinPlace F → Multiset ℂ) (s : ℂ) (v : FinPlace F) : ℂ :=
  ((roots v).map (fun α => 1 - α * (v.q : ℂ)^(-s))).prod⁻¹

structure Analytic (m d : ℕ) (roots : FinPlace F → Multiset ℂ)
    (L Λ Λ' : ℂ → ℂ) : Prop where
  bound (v) : ∀ α ∈ roots v, ‖α‖ ≤ (v.q : ℝ) ^ ((m : ℝ) / 2)
  series (s : ℂ) : (m : ℝ) / 2 + 1 < s.re →
    Summable (fun v => ‖factor roots s v - 1‖) ∧ HasProd (factor roots s) (L s) ∧
    AnalyticAt ℂ L s ∧ L s ≠ 0
  continuation : Meromorphic L
  L_pole (s) : meromorphicOrderAt L s < 0 → s = (m : ℂ) / 2 + 1 ∧ Even m
  L_RH (s : ℂ) : (m : ℝ) / 2 < s.re →
    0 < meromorphicOrderAt L s → s.re = ((m : ℝ) + 1) / 2
  completion : ∃ Q : ℝ, 0 < Q ∧ ∃ shifts : Multiset ℂ,
    (∀ μ ∈ shifts, μ.im = 0 ∧ -(m : ℝ) / 2 ≤ μ.re) ∧ ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z,
    Λ s = (Q : ℂ)^((s - ((m : ℂ) + 1) / 2) / 2) *
      (shifts.map (fun μ => Complex.Gammaℝ (s + μ))).prod * L s
  meromorphic : Meromorphic Λ
  fe : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ s : ℂ,
    Λ s = ε * Λ (m + 1 - s) ∧ Λ s = ε * Λ' (d + 1 - s)
  pole (s) : meromorphicOrderAt Λ s < 0 →
    (s = (m : ℂ) / 2 ∨ s = (m : ℂ) / 2 + 1) ∧ Even m
  RH (s) : 0 < meromorphicOrderAt Λ s → s.re = ((m : ℝ) + 1) / 2

abbrev RingAt (v : FinPlace F) := Localization.AtPrime v.asIdeal

def Model (X : Var F) (v : FinPlace F) (Y : Var (RingAt v)) : Prop :=
  ∃ (i : RingAt v →ₐ[𝓞 F] F) (f : X.obj.left ⟶ Y.obj.left),
    IsPullback f X.obj.hom Y.obj.hom (sp i.toRingHom)

/-- Points on the reduction. Use with K finite. -/
abbrev Points {v : FinPlace F} (Y : Var (RingAt v)) {K : Type} [Field K]
    (j : RingAt v →+* K) :=
  {y : spec K ⟶ Y.obj.left // y ≫ Y.obj.hom = sp j}

structure Counts (X : Var F) (d : ℕ) (roots : ℕ → FinPlace F → Multiset ℂ) : Prop where
  cofinite : ∀ᶠ v in cofinite, ∃ Y, Model X v Y
  fields (v : FinPlace F) (n : ℕ) : n > 0 → ∃ (K : Type) (_ : Field K) (_ : Finite K)
    (_ : RingAt v →+* K), Nat.card K = v.q ^ n
  norm (v Y) : Model X v Y → ∀ m ≤ 2*d, ∀ α ∈ roots m v, ‖α‖ = (v.q : ℝ) ^ ((m : ℝ) / 2)
  trace (v Y) : Model X v Y → ∀ (n : ℕ), n > 0 → ∀ (K : Type) [Field K] [Finite K],
    Nat.card K = v.q ^ n → ∀ j : RingAt v →+* K,
    Finite (Points Y j) ∧
    (Nat.card (Points Y j) : ℂ) =
      ∑ m ∈ Finset.range (2*d + 1), (-1)^m * ((roots m v).map (· ^ n)).sum

def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Var F) (d : ℕ),
  AG.PureDim X.obj.left d →
  ∃ roots, Counts X d roots ∧ ∃ Λ : ℕ → ℂ → ℂ,
    ∀ m ≤ 2*d, ∃ L, Analytic m d (roots m) L (Λ m) (Λ (2*d - m))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
