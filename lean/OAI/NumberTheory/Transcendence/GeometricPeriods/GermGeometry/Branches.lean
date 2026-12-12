module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

/-!
# Branches

For *Grothendieck–André and Mumford–Tate* Hodge loci. We work in local analytic coordinates,
write sets to represent germs, use the reduced-set convention.
An irreducible analytic branch is a maximal irreducible analytic
subgerm.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry

open Set Filter Topology

variable {ι : Type} [Fintype ι]

/-- Analytic-set germ: common zero set of finitely many
holomorphic functions, near x. -/
def Petal (x : ι → ℂ) (s : Set (ι → ℂ)) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : κ → (ι → ℂ) → ℂ),
    (∀ i, AnalyticAt ℂ (f i) x) ∧ ∀ᶠ y in 𝓝 x, y ∈ s ↔ ∀ i, f i y = 0

/-- Containment near x. -/
def Inc {E : Type*} [TopologicalSpace E] (x : E) (s t : Set E) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ s → y ∈ t

/-- Irreducible analytic germ. -/
structure Solid (x : ι → ℂ) (s : Set (ι → ℂ)) : Prop where
  petal : Petal x s
  mem : x ∈ s
  either {u v} (a : Petal x u) (b : Petal x v) (le : Inc x s (u ∪ v)) :
    Inc x s u ∨ Inc x s v

/-- s is a branch of L at x. -/
structure Branch (x : ι → ℂ) (s L : Set (ι → ℂ)) : Prop where
  solid : Solid x s
  inc : Inc x s L
  maximal {t} (h : Solid x t) (sub : Inc x t L) (le : Inc x s t) : Inc x t s

end OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry
