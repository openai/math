module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Inputs towards existence of the dual AV
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Duality

variable {k : Type} [Field k] {X Y Z : SFT (Sp k)}

def axis (A : AGp (Sp k)) (Y : SFT (Sp k)) : Y ⟶ A.alg.prod Y :=
  SFT.pair (Y.toBase ≫ A.zeroHom) (𝟙 Y)

/-- The triviality locus of a normalized family is closed. -/
class TrivialityLocus : Prop where
  locus {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A : AGp (Sp k)} (h : A.AbVar) (Y : SFT (Sp k)) (L : (A.alg.prod Y).X.Line)
    (e : ((axis A Y).hom.lineMap L).Isomorphic 1) :
    ∃ (Z : SFT (Sp k)) (i : Z ⟶ Y), IsClosedImmersion i.hom ∧
      ∀ (T : SFT (Sp k)) (t : T ⟶ Y),
      ((SFT.prodMap (𝟙 A.alg) t).hom.lineMap L).Isomorphic 1 ↔
        ∃ z : T ⟶ Z, z ≫ i = t

/-- Quotient by finite subgroup and descent for an axis-normalized
line on a product. -/
class QuotientTheory : Prop where
  quotient {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {A B : AGp (Sp k)} (hA : A.AbVar) (hB : B.AbVar)
    (K : AddSubgroup B.ratPt) [Finite K]
    (L : (A.alg.prod B.alg).X.Line) (e : ((axis A B.alg).hom.lineMap L).Isomorphic 1)
    (inv : ∀ b ∈ K, ((SFT.prodMap (𝟙 A.alg) (B.ratTranslation b)).hom.lineMap L).Isomorphic L) :
    ∃ (D : AGp (Sp k)) (q : B ⟶ D) (M : (A.alg.prod D.alg).X.Line),
      D.AbVar ∧ Etale q.alg.hom ∧ Surjective q.alg.hom ∧ (q.pt _).ker = K ∧
      ((SFT.prodMap (𝟙 A.alg) q.alg).hom.lineMap M).Isomorphic L

end OAI.NumberTheory.Transcendence.AGp.Duality
