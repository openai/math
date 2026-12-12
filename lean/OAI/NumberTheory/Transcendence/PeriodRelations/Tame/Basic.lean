module

public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Lefschetz.Stiff
public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame

open AlgebraicGeometry CategoryTheory Filter Set Topology
open Geo Betti
open scoped unitInterval

/-- The filter on curves in `B`, imposing continuity of each semialgebraic
observable. All tame-ness here is over the real algebraic numbers (`SA ∅`).

On a semialgebraic space, equivalent description of `Eventually P`:
there exists a finite semialgebraic partition such that `P` holds on
each continuous path contained in any one part. -/
def paths (B : Type) [SACoord B] : Filter (I → B) :=
  ⨅ (f : B → ℝ) (_ : SA ∅ f), 𝓟 {p | Continuous (f ∘ p)}

variable {B : Type} [SACoord B]

/-- For `B` a semialgebraic space, means `f` is a step function:
constant on each part of some finite semialgebraic partition. -/
def Step {α : Sort*} (f : B → α) : Prop :=
  ∀ᶠ p in paths B, f (p 0) = f (p 1)

variable {S : Scheme.{0}} (X : Cell (SFT S))

/-- CycleClass on endpoints compatible along a path (simultaneous pullbacks).
If restriction from probe to each endpoint is bijective, this is the graph
of cohomological parallel transport. Requires continuity. -/
def Linked (γ : I → S.pt ℂ) (R : Type) [Ring R] (i : ℤ)
    (x : X.HB (γ 0) R i) (y : X.HB (γ 1) R i) : Prop :=
  ∃ h : Continuous γ, ∃ z,
    X.evS (SFT.anOver S) R i (T := I) ⟨γ, h⟩ 0 rfl z = x ∧
    X.evS (SFT.anOver S) R i (T := I) ⟨γ, h⟩ 1 rfl z = y

/-- A tame family of Betti cohomology classes in the fibers (with
semialgebraic parameters, over `s` which is usually semialgebraic
too). Tame means: along paths (eventually), the endpoint classes
come from one class over the path probe. -/
def Sect (s : B → S.pt ℂ) (R : Type) [Ring R] (i : ℤ)
    (x : ∀ b, X.HB (s b) R i) : Prop :=
  ∀ᶠ (p : I → B) in paths B, Linked X (fun t => s (p t)) R i (x (p 0)) (x (p 1))

/-- Integral Betti marking, required tame.
Integrality means spanning exactly the image of integral Betti cohomology.
Applications typically work on a stratum with known constant rank.
-/
structure BFrame (i : ℤ) (n : Type) where
  b (s : S.pt ℂ) : Module.Basis n ℚ (X.HB s ℚ i)
  integral (s : S.pt ℂ) : X.IntegralBasis s i (b s)
  sect (j : n) : Sect X id ℚ i (fun s => b s j)

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame
