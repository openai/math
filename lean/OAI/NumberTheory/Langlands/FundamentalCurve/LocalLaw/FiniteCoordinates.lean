module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Fusing
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Hypotheses
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Phase coordinates on finite atlases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {Y : Type} [TopologicalSpace Y] {A : Arrays ℝ Y}
variable {R : Rotations D Y} {I J : Type}

/-- One-parameter central subgroup lifting translation. -/
structure PhaseLine {G : Type} [Group G] [TopologicalSpace G] (t : G → ℝ) where
  c : ℝ → G
  cont : Continuous c
  add (r s) : c (r + s) = c r * c s
  phase (r) : t (c r) = r
  central (r) : c r ∈ Subgroup.center G

/-- Some compact set missing 1 detects all nontrivial normals in the kernel. -/
def DetectsNormals {G : Type} [Group G] [TopologicalSpace G] (t : G → ℝ) : Prop :=
  ∃ B : Set G, IsCompact B ∧ 1 ∉ B ∧ (∀ x ∈ B, t x = 0) ∧
    ∀ N : Subgroup G, N.Normal → (∀ x ∈ N, t x = 0) → (∀ x ∈ N, x ∉ B) → N = ⊥

/-- Lie inputs for choosing phase coordinates. -/
structure SplittingResult : Prop where
  split {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (t : G → ℝ) : (∀ a b, t (a * b) = t a + t b) → IsProperMap t →
    Function.Surjective t → (∃ a ∈ Subgroup.center G, 0 < t a) →
    DetectsNormals t → Nonempty (PhaseLine t)
  quotient {L : Type} [Group L] [TopologicalSpace L] [IsCompactLie L]
    (H : Subgroup L) [H.Normal] (h : IsClosed (H : Set L)) : IsLie (L ⧸ H)

structure Coordinates (A : Arrays ℝ Y) (R : Rotations D Y) where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [t2 : T2Space G]
  [compact : CompactSpace G]
  k : ℝ → ℝ → G → G → Y
  q : D →ₜ* G
  onto (x : G) : ∃ l : kerTime D, q l = x
  continuous : Continuous (fun p : (ℝ × ℝ) × G × G => k p.1.1 p.1.2 p.2.1 p.2.2)
  rotate (s t x y a b) :
    k (s-time a) (t-time b) (x * q a) (y * q b) = R.rot a b (k s t x y)
  gauge (s t x y g) : k s t (g*x) (g*y) = k s t x y
  translate (u s t x y) : k (u+s) (u+t) x y = k s t x y
  sep (s x x') : (∀ t y, k s t x y = k s t x' y) → x = x'
  recovery {I : Type} (s : I → ℝ) (x y : I → G) :
    (∀ t z, ∀ c : Finset I, ∃ i ∉ c, s i = t ∧ x i = z) →
    (∀ i j, i ≠ j → k (s i) (s j) (y i) (y j) = k (s i) (s j) (x i) (x j)) →
    ∃ g, ∀ i, y i = g * x i
  possible {I : Type} [Finite I] (s : I → ℝ) (x : I → G) :
    A.possible s (fun i j => k (s i) (s j) (x i) (x j))

attribute [instance] Coordinates.group Coordinates.top Coordinates.topGroup
  Coordinates.t2 Coordinates.compact

/-- Output in the finite case for a closed system of possible configurations
admitting rotations and fusion. -/
def CoordinatesResult : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {A : Arrays ℝ Y} {R : Rotations D Y},
    FiniteHyp D → A.Fusion R → A.Closed → Nonempty (Coordinates A R)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
