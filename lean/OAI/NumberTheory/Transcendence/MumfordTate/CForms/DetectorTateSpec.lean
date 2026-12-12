module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModel
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorBox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate

open CategoryTheory AlgebraicGeometry ModularForm CongruenceSubgroup
open MixedTate.Elliptic UpperHalfPlane

structure AnnulusTest {M n : ℕ} (S : KSModel M) (B : Box n) where
  /-- The base curve point. -/
  base : S.Y.X.pt (B.R (Vertex.full n))
  /-- pre-M elliptic points. -/
  preE : Fin n → S.E.pt base
  /-- The weight-one scale. -/
  scale : B.R (Vertex.full n)
  base_faces {a} (f g : Vertex.full n ⟶ a) : base.map (B.face f) = base.map (B.face g)
  faces {a} (f g : Vertex.full n ⟶ a) (i) :
    (M • preE i).val.map (B.face f) = (M • preE i).val.map (B.face g)
  affine (i) : Set.range (preE i).val.hom ⊆ S.aff
  unit_y (i) : IsUnit ((preE i).val.ev S.y)
  Dx (i j) :
    B.D (some j) ((preE i).val.ev S.x) =
      if i = j then scale * (preE i).val.ev S.y else 0
  Dbase (r : S.Y.X.Raw) (hr : S.Y.X.RegOn Set.univ r) (j) : B.D (some j) (base.ev r) = 0
  beta :
    let a := base.ev S.p
    let b := base.ev S.q
    algebraMap ℚ _ (3 / (2 * M)) * (2 * a * B.D none b - 3 * b * B.D none a) =
      (a ^ 3 - 27 * b ^ 2) * scale ^ 2
  extract (k : ℕ) (f : CuspForm (Gamma1 M) k)
      (h : S.Y.X.Raw) (hr : S.Y.X.RegOn Set.univ h)
      (hu : ∀ z, (S.u z).val.eval h = f z / S.s z ^ k)
      (j : ℕ) :
    (B.res j (base.ev h * scale ^ k) : ℂ) = (qExpansion 1 f).coeff j

/-- Existence of the test cube. -/
def HasAnnulusTests : Prop :=
  ∀ {M} (S : KSModel M) (n : ℕ), ∃ B : Box n, Nonempty (AnnulusTest S B)

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate
