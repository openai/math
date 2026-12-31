module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Label
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RMap
public import OAI.NumberTheory.Langlands.RankedGrid
public import OAI.NumberTheory.Langlands.IndepPair
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A box of ages and its edge tests

Interface for P2 §20. The ranks are in volume units. We use
**negative ages** in the grid, so that prefixes are upper events.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set Topology

/-- Ranked lattice and test operators for a box of widths `w`. -/
structure Box (D : Type) [Group D] [TopologicalSpace D] {I : Type} [Fintype I] (w : I → ℝ) where
  L : Type
  [lattice : CompleteLattice L]
  [ranked : Ranked L]
  [cutOK : CutOK L]
  cube : Grid (I → ℝ) L
  cube_law : cube.law = volume.restrict (Icc (-w) 0)
  test : Label D I → RMap L
  commute (p q) : Commute (test p) (test q)

/-- Choice of box for each finite nondegenerate shape. For laws see
`GoodBoxFamily`. -/
structure BoxFamily (D : Type) [Group D] [TopologicalSpace D] where
  box {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) : Box D w

namespace Box

attribute [instance] lattice ranked cutOK

variable {D : Type} [Group D] [TopologicalSpace D] {I : Type} [Fintype I] {w : I → ℝ} (B : Box D w)

/-- Prefix of an age axis. -/
def axis (i : I) (t : ℝ) : B.L := B.cube.cut {x | -t ≤ x i}

/-- Slit or self kernel. -/
def ker (p : Label D I) : B.L := (B.test p).pre ⊥

/-- Product of tests. -/
def tests (l : List (Label D I)) : RMap B.L := (l.map B.test).prod

section

variable {J : Type} [Fintype J] {v : J → ℝ}

/-- Axis padding compatibility. -/
structure Pads (C : Box D v) (e : I ↪ J) (pad : BoundedLatticeHom B.L C.L) : Prop where
  cube {s} (hs : UpperEvent s) :
    pad (B.cube.cut s) = C.cube.cut {x | x ∘ e ∈ s}
  img (p) (x) : pad ((B.test p).img x) = (C.test (p.map e)).img (pad x)
  pre (p) (x) : pad ((B.test p).pre x) = (C.test (p.map e)).pre (pad x)

end

open Classical in
/-- Axis erosion embedding. A fresh box `C` identifies with a ranked
sublattice of the slice from `a` to `b` in `B`, compatibly with the
induced tests. -/
structure Erosion {u : I → ℝ} (C : Box D u) (i : I) (a b : ℝ) where
  lift : LatticeHom C.L B.L
  bottom : lift ⊥ = B.axis i a
  top : lift ⊤ = B.axis i b
  gap_lift (x y) : gap (lift x) (lift y) = gap x y
  cube {s} (hs : UpperEvent s) :
    lift (C.cube.cut {x | x - Pi.single i a ∈ s}) =
      (B.cube.cut s ⊓ B.axis i b) ⊔ B.axis i a
  img (p) (x) : lift ((C.test p).img x) = (B.test p).img (lift x) ⊔ B.axis i a
  pre (p) (x) : lift ((C.test p).pre x) = (B.test p).pre (lift x) ⊓ B.axis i b

end Box
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
