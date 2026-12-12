module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Chern
public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Generation
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Integral Lefschetz (1,1) and positive classes — specifications

`Lefschetz`: Integral Lefschetz (1,1) for smooth projective X over
the complex numbers.

`FSClass`: Comparison of the hyperplane class with Fubini–Study.

`AmpleCriterion`: Very ample realization with Kodaira bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open CategoryTheory Limits AlgebraicGeometry
open Analytic Analytic.Kahler Kodaira Betti

/-- The marked embedding in this file. -/
abbrev cxPt : (Sp ℂ).pt ℂ := Sp.pt (RingHom.id _)

/-- The tested filtration condition, on an integral 2-class. -/
def InF1 {k : Type} [Field k] (X : SchFT k) (s : k →+* ℂ)
    (x : cohom ℤ (X.pt (Sp.pt s)) 2) : Prop :=
  (Cell.singleB (Sp.pt s) ℂ 2 X).symm (extendH ℤ ℂ _ _ x) ∈ (Cell.single X).F s 2 1

class Lefschetz : Prop where
  integral (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
      (x : cohom ℤ (X.pt cxPt) 2) :
      InF1 X (RingHom.id _) x ↔ ∃ L, X.c1 cxPt L = x

/-- η represents (the complex image of) x via de Rham comparison
by integration on smooth simplices. Intended when η is a closed
2-form on a manifold. -/
def Represents {X : Type} [TopologicalSpace X] [Plots X]
    (η : Form X) (x : cohom ℤ X 2) : Prop :=
  Form.integralClass 2 η = (restrictSmooth ℂ X).H 2 (extendH ℤ ℂ _ _ x)

/-- Kähler form from a projective embedding. -/
def kform {S : Scheme.{0}} (X : SFT S) [Smooth X.π] (s : S.pt ℂ)
    {ι : Type} [Finite ι] (i : X.X ⟶ PSpace ι)
    [IsClosedImmersion (prod.lift X.π i)] (ω : KForm (CP ι)) : KForm (X.pt s) :=
  ω.pull (fun x => i.pt x.val) (i.holEmbedding_of_prod X.π).holImmersion

class FSClass : Prop where
  represents {S : Scheme.{0}} (X : SFT S) [Smooth X.π] (s : S.pt ℂ)
      {ι : Type} [Finite ι] (i : X.X ⟶ PSpace ι)
      [IsClosedImmersion (prod.lift X.π i)] {ω : KForm (CP ι)} (hω : FS ω) :
      Represents (kform X s i ω).form (X.c1 s (i.lineMap (PSpace.O1 _)))

/-- Combine with `Lefschetz`: for an integral Hodge class of type
(1,1) admitting such η there is a *very ample* L with that c₁. -/
class AmpleCriterion : Prop where
  veryAmple {k : Type} [Field k] (X : SchFT k) [Smooth X.π] (s : (Sp k).pt ℂ)
      {ι : Type} [Finite ι] (i : X.X ⟶ PSpace ι)
      [IsClosedImmersion (prod.lift X.π i)] {ω : KForm (CP ι)} (hω : FS ω)
      {C : ℝ} (bound : GenerationBound (kform X s i ω) C)
      (L : X.X.Line)
      {η : Form (X.pt s)} (hη : Curvature η) (above : Above η (kform X s i ω) C)
      (rep : Represents η (X.c1 s L)) :
      L.IsVeryAmple X.π

/-- Auxiliary node: algebraization for line bundles. -/
class Algebraization : Prop where
  exists_line (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
      (L : LineBundle (HolSheaf (X.pt cxPt))) :
      ∃ M, (X.holLine cxPt M).Isomorphic L
  reflects (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
      {L M : X.X.Line} :
      (X.holLine cxPt L).Isomorphic (X.holLine cxPt M) → L.Isomorphic M

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
