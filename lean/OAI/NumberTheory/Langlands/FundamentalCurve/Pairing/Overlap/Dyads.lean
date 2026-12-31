module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.FundamentalCurve.Corner
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A commuting pair of rational isomorphisms on a wire

Abstracting corner cuts to either intertwining map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology
open scoped Ac

/-- Dyadic iterates. -/
def twice {C : Ac} {X : C} (f : IsoA X X) : ℕ → IsoA X X
  | 0 => f
  | n+1 => (twice f n).trans (twice f n)

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}

/-- Two commuting automorphisms. -/
structure Dyad (X : W.C) where
  x : IsoA X X
  y : IsoA X X
  rx : W.score.rat x.hom
  ry : W.score.rat y.hom
  comm : x.hom ≫ₐ y.hom = y.hom ≫ₐ x.hom

variable {X Y : W.C}

/-- Cost of a square. -/
def slip (x y : IsoA X X) : ℝ :=
  W.score.height x.hom + W.score.height y.hom - W.score.height (y.inv ≫ₐ x.hom)

/-- Asymptotic sharpness. -/
def Dyad.Sharp (d : Dyad X) : Prop :=
  Tendsto (fun n => slip (twice d.x n) (twice d.y n) / 2^n) atTop (𝓝 0)

/-- Intertwining both. -/
structure Dyad.Arrow (d : Dyad X) (d' : Dyad Y) (u : Mor X Y) : Prop where
  x : d.x.hom ≫ₐ u = u ≫ₐ d'.x.hom
  y : d.y.hom ≫ₐ u = u ≫ₐ d'.y.hom

/-- Sharpness hereditary along split maps. -/
def Hereditary (W : Wires A k) : Prop :=
  ∀ {X Y : W.C} (d : Dyad X) (d' : Dyad Y) (c : Corner X Y),
    W.score.rat c.i → W.score.rat c.p →
    d'.Arrow d c.i ∨ d.Arrow d' c.p → d.Sharp → d'.Sharp

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
