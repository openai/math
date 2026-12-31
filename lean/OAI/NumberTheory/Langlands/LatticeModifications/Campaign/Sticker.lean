module

public import OAI.NumberTheory.Langlands.LatticeModifications.Manifest

/-!
# Stickers

At a lantern activation, the sampler runs on a fixed limiting scene
and Stone label set. It uses physical stickers `h` (aspiration) and `g`
(comparator). In applications the ordinary campaign prices will be
`h/L` etc., where `L` is the finite width limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Set Filter Topology MulOpposite Sampling

variable {J D X : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P : Plaques J D}

abbrev Sticker (P : Plaques J D) (X : Type) := P.Stone → X → ℝ

namespace Sticker
variable (h : Sticker P X)

def atD (z : D) : X → ℝ := h (P.diagram z)

/-- Price in width units. -/
def tag (L : ℝ) (z : D) (x : X) : ℝ := h.atD z x / L

def Bounded := ∃ C, ∀ a x, |h a x| ≤ C

def Natural [SMul J X] := ∀ (a : P.Stone) (j : J) x, h (op j • a) x = h a (j • x)

def Printed := ∀ x, Continuous fun a => h a x

def Plateau (ball : X → ℝ → Set X) (c : ℝ) :=
  ∀ a x, ∀ y ∈ ball x c, h a y = h a x

/-- Uniformity in anchored trials. -/
def Patterned (ball : X → ℝ → Set X) :=
  ∀ a x, ∀ c > 0, ∀ ε > 0, ∀ᶠ b in 𝓝 a, ∀ y ∈ ball x c,
    |h b y - h a y| ≤ ε

structure Regular [SMul J X] (ball : X → ℝ → Set X) (c : ℝ) : Prop where
  bounded : h.Bounded
  natural : h.Natural
  printed : h.Printed
  plateau : ∀ d ≥ c, h.Plateau ball d
  patterned : h.Patterned ball

end Sticker

/-- The physical rain envelope exceeds baseline but misses the aspiration. -/
structure Challenge (h g w : X → ℝ) (δ : ℝ) : Prop where
  floor (x) : max (g x) 0 ≤ w x
  low : ∃ x, w x < h x - δ

/-- Tape conversion with scale t and clearance ν. -/
def Admitted (B : Booth P X) (a : P.Stone) (h w : X → ℝ) (t ξ ν : ℝ) :=
  ∃ b : ℝ, t * b ≤ -ν ∧
    B.tape a b (fun x => min b ((w x - h x)/t)) ∧
    ∃ x, w x - h x < t * (b - ξ)

def Lengthy (B : Booth P X) (a : P.Stone) (w : X → ℝ) (c : ℝ) :=
  ∀ x, B.safe a x c → ConcaveOn ℝ (Ici c) (fun r => sInf (w '' B.ball x r))

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
