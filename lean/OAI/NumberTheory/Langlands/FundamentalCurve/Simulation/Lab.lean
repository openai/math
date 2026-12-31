module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Topology.Order.Real

/-!
# Simulating lab experiments

Neutral repetition procedure from paper 2.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open scoped Ac Topology
open Filter

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

/-- A realization of names as cuts with spectator. -/
structure Lab (I : C → Type) where
  H : C
  cut {X : C} (x : I X) : Sb (H ⊗ₒ X)

variable {I : C → Type}

namespace Lab

variable {X Y : C}

variable (L : Lab I)

/-- Cylinder from left name. -/
def left (x : I X) (Y : C) : Sb (L.H ⊗ₒ (X ⊗ₒ Y)) :=
  (tAssoc ..).hom.push ((tRight Y).sub (L.cut x))

/-- Cylinder from right name. -/
def right (X : C) (y : I Y) : Sb (L.H ⊗ₒ (X ⊗ₒ Y)) :=
  (L.H ◁ₐ (tBraid Y X).hom).push (L.left y X)

end Lab

abbrev Size (I : C → Type) := ∀ {X}, I X → ℝ

variable {A : Type}

/-- Pair polarization into AND and OR names, with independent ranks in the limit. -/
structure Family (l : Filter A) (lab : A → Lab I) (s : Size I) : Prop where
  pos : ∀ᶠ a in l, 0 < len C (lab a).H
  rank {X} (x : I X) :
    Tendsto (fun a => rk ((lab a).cut x) / len C (lab a).H) l (𝓝 (s x))
  both {X Y} (x : I X) (y : I Y) : ∃ z : I (X ⊗ₒ Y), s z = s x * s y ∧
    ∀ᶠ a in l, (lab a).cut z ≤ (lab a).left x Y ⊓ (lab a).right X y
  either {X Y} (x : I X) (y : I Y) : ∃ z : I (X ⊗ₒ Y),
    s z + s x * s y = s x * len C Y + len C X * s y ∧
    ∀ᶠ a in l, (lab a).cut z = (lab a).left x Y ⊔ (lab a).right X y

abbrev Sim (I : C → Type) := ∀ {X}, I X → Sb X

/-- Possibility of simulating any countable number of requests.

Ranks, old values on names, containment after a wire arrow,
and cylinder relations.
-/
structure Simulates (l : Filter A) (lab : A → Lab I) (s : Size I)
    (f : Filter (Sim I)) : Prop where
  rank {X} (x : I X) : ∀ᶠ σ in f, rk (σ x) = s x
  old {X} (x : I X) (z : Sb X) :
    (∀ᶠ a in l, (lab a).cut x = (tLeft (lab a).H).sub z) → ∀ᶠ σ in f, σ x = z
  sends {X Y} (x : I X) (y : I Y) (g : Mor X Y) :
    (∀ᶠ a in l, ((lab a).H ◁ₐ g).push ((lab a).cut x) ≤ (lab a).cut y) →
      ∀ᶠ σ in f, g.push (σ x) ≤ σ y
  left {X Y} (x : I X) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).left x Y = (lab a).cut z) →
      ∀ᶠ σ in f, (tRight Y).sub (σ x) = σ z
  right {X Y} (y : I Y) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).right X y = (lab a).cut z) →
      ∀ᶠ σ in f, (tLeft X).sub (σ y) = σ z

variable (C) in
def CanSimulate : Prop :=
  ∀ {I : C → Type} {A : Type} {l : Filter A} [l.NeBot] {lab : A → Lab I} {s : Size I},
    Family l lab s → ∃ f, f.NeBot ∧ CountableInterFilter f ∧ Simulates l lab s f

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
