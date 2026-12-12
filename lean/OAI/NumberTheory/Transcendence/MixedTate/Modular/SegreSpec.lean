module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Tate
public import OAI.NumberTheory.Transcendence.Curves.Cobar.API

/-!
# Interface: detecting gauges on motivic twist classes using paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Pretriangulated DAgm Curves

def PathDetectsTwist : Prop :=
  ∀ (g h : Gauge (algebraMap qbar ℂ)),
    g*g = 1 → h*h = 1 → g.chi = 1 → h.chi = 1 →
    (∀ (X : SchFT qbar), IsCurve X → IsAffine X.X →
      ∀ (y : SFT.base (Sp qbar) ⟶ X) (m : ℕ),
        g.act (Cobar.path y y m) 0 = h.act _ _) →
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (Y : SmFT qbar), IsCurve Y.toSFT → IsAffine Y.X →
    ∀ (f : (Q qbar).obj ((Cell.single Y).shift (2*n-2)) ⟶ (Q qbar).obj (Tpow qbar n))
      {Z : DAgm qbar} (a : (Q qbar).obj (Tpow qbar n) ⟶ Z) (b),
      Triangle.mk f a b ∈ distTriang (DAgm qbar) →
      ∀ i, g.act (Z.cell.map (SmFT.forget qbar)) i = h.act _ _

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
