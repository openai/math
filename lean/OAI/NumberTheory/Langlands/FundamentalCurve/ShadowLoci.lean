module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ColumnTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryIdeal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Sets.Compacts

/-!
# Unary closed loci criterion

Purely chart-level; interface to Theorem fc:stack:closed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow TopologicalSpace

namespace Shadow.Stage

variable {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
variable {G : Ground} {A : Arena G}
variable (B : Stage m) (i : M) (s : Scores A (m i).R)

/-- Chart pullback of a closed subset. -/
def ClosedPart (I : Ideal B.Chart) : Prop :=
  ∀ p, (I.map (B.rowMap p)).radical = I

/-- Invariance input for a closed part: any translated nonvanishing
locus is detected by some chart equation of the part. The typical case
is that for each z, a row placement of every translated equation is
an equation again. We need only the consequent equality on tangent ranks.
-/
def TurnInvariant (I : Ideal B.Chart) : Prop :=
  ∀ z : G.Z, ∀ x ∈ I, ∃ y ∈ I, ∀ p,
    s.q p 0 (B.read i y) = s.q (z • p) 0 (B.read i x)

/-- Ideal of compact set of points. -/
def cell (C : Compacts G.Pt) : Ideal B.Chart :=
  (B.unaryIdeal i s (Pattern.base C C.isCompact)).radical

/-- Some section is a unit at p. -/
def Misses (I : Ideal B.Chart) (p : A.Pt) : Prop :=
  ∃ x ∈ I, IsUnit (s.tan p (B.read i x))

structure Loci : Prop where
  cell_closed (C) : B.ClosedPart (B.cell i s C)
  cell_le {C D} : B.cell i s C ≤ B.cell i s D ↔ D ≤ C
  cell_bot : B.cell i s ⊥ = ⊤
  point_ne (p) : B.cell i s {p} ≠ ⊤
  union (C) (J : Ideal B.Chart) (h : J.IsPrime) :
    B.cell i s C ≤ J ↔ ∃ p ∈ C, B.cell i s {p} ≤ J
  upper {I} : B.ClosedPart I → ∀ C, B.cell i s C ≤ I → ∃ D, B.cell i s D = I
  invariant {I} : B.ClosedPart I → B.TurnInvariant i s I → I ≠ ⊤ →
    ∃ p, I ≤ B.cell i s {p}
  misses {I} : B.ClosedPart I → IsOpen {p | B.Misses i s I p}
  point_le {I} : B.ClosedPart I → ∀ p,
    (I ≤ B.cell i s {p} ↔ ¬ B.Misses i s I (A.inc p))
  disjoint {I} : B.ClosedPart I → ∀ p,
    (I ⊔ B.cell i s {p} = ⊤ ↔ B.Misses i s I (A.inc p))

end Shadow.Stage

/-- Chart-level classification. -/
class HaveLoci : Prop where
  loci {k W M : Type} [Field k] {P : Pool W} {m : M → Model k P}
    {G : Ground} [G.Top] {A : Arena G} [A.Top]
    (B : Stage m) (i : M) (s : Scores A (m i).R)
    [Scores.Play (m i) s] [s.Compactifies] [(m i).Pencils]
    [Scores.ColumnTest (m i) s] :
    B.Localizes i s → B.HasDiffuse i s → B.Loci i s

namespace Shadow.Stage
export HaveLoci (loci)
