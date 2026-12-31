module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.WallTest.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Safe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.OnShort.Short
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs

/-! # Potential hypotheses at a fixed wall

We quantify tests on two classes of arcs: arcs of constant model
reduction, and arcs sweeping out a residue curve (background),
with a PL correction there given by a degree budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall Berk MulOpposite

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {Y : Deck O Empty} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

/-- Curvature-bounded potentials on the sampling wall.

Take for `u` the stopped or the original potential (assuming the flat
comparison for the original in the latter case). Only values below stop
are needed to test at sampling depth; the rays at all greater depths
will be tested with `u` itself. -/
structure Potential (ct : Y.Activation r C) (s : Y.special.gd.Pixel)
    (Z : Set (Y.space F.ring)) (L : EPicR s.gd)
    (d : D.Stone) (b : EReal) (u : C.Strings → EReal) : Prop where
  below : ∃ m : ℝ, ∀ x, ↑m ≤ u x
  location (f : C.Framed) : u f.strings < b → ct.pt d f 0 ∈ Z
  flat {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (hA : IsCurve A)
      (a : C.FlatArc A) (p : RootPt Y.special R.home) (hp : point p.pt ⊥ ∈ s.set)
      (red : ∀ z, ct.root d (a.eval z) 0 = p)
      (m : ℝ) :
    WPSHOn (inner F.K A) fun z => -clip m (u (a.strings z))
  sweep {K : CFF.FunctionField R.k} {T : Finset K.Places}
      (g : BG Y.special K T)
      (hg : point g.gen.pt ⊥ ∈ s.set)
      (moving : Moving g) (j : Y.Chart g)
      (m : ℝ) (hm : ↑m < b) :
    j.OnShort ct fun {U _} a =>
      ∀ i : R.JAll, op i • d ∈ g.event r →
        ∀ ρ, CFF.Strict F.K U ρ → a.Γ.Full ρ →
        ∀ q : K.Places → ℝ, price L g ≤ ∑ w ∈ U, q w →
          WPSHOn (a.Γ.inside ρ) fun z =>
            a.Γ.slope q (Berk.pt z) - clip m (u (i • a.path.strings z))

/-- The sampling task with these hypotheses and with the given
effective dimension, Haar weights and integral. -/
def acoustic (ct : Y.Activation r C) (s : Y.special.gd.Pixel)
    (Z : Set (Y.space F.ring)) (L : EPicR s.gd)
    (d : ℕ) (wt : PlaqueRoot D.plaques → ℝ) (I : ℝ) :
    WallTest D.plaques C.Strings where
  dim := d
  I := I
  wt := wt
  ball := C.ball
  safe := (World.plain C).Safe ct s
  admissible := Potential ct s Z L

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
