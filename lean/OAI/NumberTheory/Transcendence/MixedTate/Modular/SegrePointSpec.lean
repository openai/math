module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreSpec

/-!
# Local detection on a single pointed curve

Strengthens PathDetectsTwist: instead of knowing agreement on paths of
all affine curves it's enough to know agreement on one suitable open
and at one point (all lengths).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Pretriangulated DAgm Curves

def LoopAgreement {X : SchFT qbar} (g h : Gauge (algebraMap qbar ℂ))
    (x : SFT.base (Sp qbar) ⟶ X) : Prop :=
  ∀ m : ℕ, g.act (Cobar.path x x m) 0 = h.act _ _

def LoopFill : Prop :=
  ∀ {X Y : SchFT qbar}, IsCurve X → IsCurve Y → IsAffine X.X → IsAffine Y.X →
    ∀ u : X ⟶ Y, IsOpenImmersion u.hom →
    ∀ (g h : Gauge (algebraMap qbar ℂ)) (x : SFT.base (Sp qbar) ⟶ X),
      LoopAgreement g h x → LoopAgreement g h (x ≫ u)

structure PointDetection : Prop where
  fill : LoopFill
  curve {X : SchFT qbar} (hx : IsCurve X) [IsAffine X.X]
      {g h : Gauge (algebraMap qbar ℂ)} {x : SFT.base (Sp qbar) ⟶ X}
      (loop : LoopAgreement g h x) (i) :
      g.act (Cell.single X) i = h.act _ _
  twist (n : ℕ) (hn : 2 ≤ n)
      (Y : SmFT qbar) (hy : IsCurve Y.toSFT) [IsAffine Y.X]
      (f : (Q qbar).obj ((Cell.single Y).shift (2*n-2)) ⟶ (Q qbar).obj (Tpow qbar n)) :
      ∃ (X : SchFT qbar) (u : X ⟶ Y.toSFT),
      IsCurve X ∧ IsAffine X.X ∧ IsOpenImmersion u.hom ∧
      ∀ (X' : SchFT qbar) (j : X' ⟶ X),
      IsCurve X' → IsAffine X'.X → IsOpenImmersion j.hom →
      ∀ (g h : Gauge (algebraMap qbar ℂ)),
      g*g = 1 → h*h = 1 → g.chi = 1 → h.chi = 1 →
      ∀ x : SFT.base (Sp qbar) ⟶ X', LoopAgreement g h x →
      ∀ {Z : DAgm qbar} (a : _ ⟶ Z) b,
      Triangle.mk f a b ∈ distTriang (DAgm qbar) →
      ∀ i, g.act (Z.cell.map (SmFT.forget qbar)) i = h.act _ _

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
