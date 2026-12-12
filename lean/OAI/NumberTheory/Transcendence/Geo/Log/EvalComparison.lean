module

public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Katz.DiffTerms

/-!
# Comparison lemma for the de Rham theories

Assuming finiteness or comparison for coefficient modules.
-/

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.DiffSpace

variable {A B : DiffSpace} {R K : Type} [CommRing R] [CommRing K]
  {F : Theory}


section Lift

-- Pass between single spaces/arrow and corresponding hypercohomology.
-- Isolate the cutoff defeq here.
attribute [local irreducible] deRham
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg

private lemma finite_lift [IsNoetherianRing K] (hF : IsDR F) (s : A.Scalar K)
    {Q : ModSh.{0,0,0} A.pl.A → Prop}
    (fin : QC.FiniteFor s.val Q) (b : (deRham.data.obj A).Bounded)
    (ha : letI := deRham.scalar s
          ∀ i, QC.HasAction s.val Q ((deRham.data.obj A).term i)) :
    letI := F.scalar s
    (F.obj A).IsHFinite K := by
  let := deRham.scalar s
  cases hF with
  | all => exact fin.terms b ha
  | cut p => exact fin.cut b.2 p (fun i _ => ha i)

private lemma comparison_lift (hF : IsDR F) (f : A ⟶ B)
    (s : B.Scalar R) (t : A.Scalar K)
    {σ : R →+* K} {Q : ModSh.{0,0,0} B.pl.A → Prop}
    {P : Cx.MapDevissage.{0,0} σ}
    (h : QC.Comparison f.arrow.toMap.ring s.val t.val Q P)
    (b : (deRham.data.obj B).Bounded)
    (ha : letI := deRham.scalar s
          letI := deRham.scalar t
          ∀ i, QC.MatchPull f.arrow.toMap.ring s.val t.val Q
            ((deRham.data.move f).termMap i)) :
    letI := F.scalar s
    letI := F.scalar t
    P.good (F.map f) := by
  let := deRham.scalar s
  let := deRham.scalar t
  cases hF with
  | all => exact h.terms (w := deRham.data.move f) b ha
  | cut p => exact h.cut (w := deRham.data.move f) b.2 ha p

end Lift

public section

/-- Finiteness criterion. -/
lemma IsDR.isHFinite [IsNoetherianRing K] (hF : IsDR F) (s : A.Scalar K)
    {Q : ModSh.{0,0,0} A.pl.A → Prop}
    (fin : QC.FiniteFor s.val Q)
    (b : A.cdga.cx.Bounded)
    (ha : ∀ i, Q (A.diff.piece i)) :
    letI := F.scalar s
    (F.obj A).IsHFinite K :=
  finite_lift hF s fin b (fun i => s.over.hasAction i Q (ha i))

/-- Criterion for comparison via dévissage.

The module-level comparison is assumed; to pass to complexes,
it suffices to have base change for log differentials and boundedness.
-/
lemma IsDR.comparison (hF : IsDR F) (f : A ⟶ B)
    (s : B.Scalar R) (t : A.Scalar K)
    {σ : R →+* K} {Q : ModSh.{0,0,0} B.pl.A → Prop}
    {P : Cx.MapDevissage.{0,0} σ}
    (h : QC.Comparison f.arrow.toMap.ring s.val t.val Q P)
    (bc : ∀ x, (B.diff.stalk _).OmegaBC (A.diff.stalk x)
      (f.arrow.toMap.log.stalk x))
    (b : B.cdga.cx.Bounded)
    (ha : ∀ i, Q (B.diff.piece i)) :
    letI := F.scalar s
    letI := F.scalar t
    P.good (F.map f) :=
  comparison_lift hF f s t h b (fun i => f.allows.matchPull s.over t.over bc i Q (ha i))

end
end OAI.NumberTheory.Transcendence.DiffSpace
