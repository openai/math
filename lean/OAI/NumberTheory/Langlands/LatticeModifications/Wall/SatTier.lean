module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sat

/-!
# Two-tier transport

Sharper anisotropic bound from a size-zero starting point: precision
depends on size at each point of evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

structure SatTierBounds {R : Roster} (S : Shape R) (c : ℝ) : Prop where
  pos : 0 < c
  perturb {F : FieldOver R.toGround} {C : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {x : C.Path A} {d : S.Depths} {r : ℝ}
      (hx : x.tune.Size r) (hd : d.Native) (hb : ∀ i j, c*r < d i j)
      {z : A →ₐ[F.K] F.K} (hz : (x.evalTune z).Size 0)
      {w : C.Strings} (hw : C.Near d (x.strings z) w) :
      ∃ y : C.Path A, y.strings z = w ∧ x.voltage = y.voltage ∧
        (∀ {b N}, x.Harbor b N → y.Harbor b N) ∧
        ∀ u t, t ≤ r → (x.evalTune u).Size t →
          C.Near (d - Shape.Depths.const (c*t)) (x.strings u) (y.strings u)

class SatTierAPI : Prop where
  bounds {R : Roster} (S : Shape R) : ∃ c, SatTierBounds S c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
