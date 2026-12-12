module

public import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.OpenSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.DivisorSpec
public import OAI.NumberTheory.Transcendence.Geo.QC.GAGA
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.NumberTheory.Transcendence.Geo.Log.HolBC
import OAI.NumberTheory.Transcendence.Geo.Log.EvalComparison
import OAI.NumberTheory.Transcendence.Geo.Log.Admissible
import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact

/-! # Comparison on good pairs: reduction to algebraic log restriction -/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open DiffSpace LogSch Analytic

variable {K L : Type} [Field K] [Field L]

open Topology Function in
private lemma gaga [QC.GAGA] {X : Scheme.{0}} (π : X ⟶ Sp K)
    [Smooth π] [IsProjective π]
    (σ : K →+* ℂ) :
    QC.Comp π σ (π.anHolMap (Sp.pt σ)) (HolSheaf _).holC := by
  let ρ : RingSh.Map (TopSite.map (ContinuousMap.id _)) (π.ASheaf (Sp.pt σ))
      (HolSheaf (π.An (Sp.pt σ))) :=
    ⟨_, (π.anHol (Sp.pt σ)).good.comp (RingSh.Map.topId _).good⟩
  have h := QC.GAGA.absolute ρ IsEmbedding.id surjective_id (π.bijective_anHol)
  have e : ρ.sections.comp (π.ASheaf (Sp.pt σ)).holScalar = (HolSheaf _).holC := by
    refine RingHom.ext fun c => ?_
    ext x
    exact (π.anHolOs x).commutes c
  rw [Sp.toRingHom_pt, e] at h
  exact h

namespace LogFam

variable {F : Theory} {A : LogFam (.units (Sp K))}

public lemma Analyzed.comparison_hbc [QC.GAGA] (hF : IsDR F) (σ : K →+* ℂ)
    [Smooth A.π.hom] [IsProjective A.π.hom]
    (adm : A.Admissible) (a : A.Analyzed (Sp.pt σ)) :
    letI := F.scalar (A.spaceScalar (spScalars K))
    letI := F.scalar a.scalar
    (F.map a.comparison).HBC σ := by
  have := IsProjective.isProper A.π.hom
  have := QuasiCompact.compactSpace_of_compactSpace (Y := Sp K) A.π.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (Y := Sp K) A.π.hom
  have h := gaga A.π.hom σ
  unfold QC.Comp at h
  have e : A.π.hom.spSections = (A.spaceScalar (spScalars K)).val := by
    simpa only [Category.comp_id] using! A.π.hom.comp_spSections (𝟙 (Sp K))
  rw [e] at h
  exact hF.comparison a.comparison (A.spaceScalar _) a.scalar h.comparison
    a.omegaBC adm.bounded adm.piece_fp

end LogFam

namespace Geo

open LogFam

attribute [local implicit_reducible] SnPair.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

section

variable {F : Theory} [DivisorFacts]

private lemma admissible_family (X : SNC K) : X.family.Admissible :=
  Or.inr X.boundary.vb

private lemma logsToHol_hbc_aux [QC.GAGA] (hF : IsDR F) (σ : K →+* ℂ) (X : SNC K) :
    ((logsToHol F σ).app (.op X)).HBC σ := by
  have : Smooth X.family.π.hom := inferInstanceAs (Smooth X.bar.π)
  have : IsProjective X.family.π.hom := inferInstanceAs (IsProjective X.bar.π)
  exact (X.analysis (Sp.pt σ)).comparison_hbc hF σ (admissible_family X)

attribute [local irreducible] LogFam.space LogFam.Map.space LogFam.spaceScalar

private lemma logsBase_hbc_aux [EvalFacts] (hF : IsDR F) (σ : K →+* L) :
    (logsBase F σ).HBC σ := by
  have flat : σ.Flat := by
    let := σ.toAlgebra
    exact inferInstanceAs (Module.Flat K L)
  have : IsIso (𝟙 (Sp K) : Sp K ⟶ Sp K) := CategoryTheory.IsIso.id (Sp K)
  have : IsIso (𝟙 (Sp L) : Sp L ⟶ Sp L) := CategoryTheory.IsIso.id (Sp L)
  have r : (logsBase F σ).RBC σ :=
    (EvalFacts.eval_rbc (f := SnPair.logBase (Sp.map σ)) hF σ
      (𝟙 (Sp K)) (𝟙 (Sp L)) admissible_family
      (fun X => inferInstanceAs (IsSFT X.bar.π))
      ⟨unitsMap_strict _, fun X => X.cart_log_isBC _⟩
      ((Category.comp_id _).trans (Category.id_comp _).symm) (.inl flat) :)
  exact fun X => (r X).hbc (.inl flat)

end

public theorem LogComparison.assemblyStep
    [DivisorFacts] [EvalFacts] [QC.GAGA] (rest : LogOpenComparison) :
    LogComparison where
  qiso := rest
  hbc hF _ _ σ X := logsToHol_hbc_aux hF σ X.unop
  base hF _ _ _ _ σ := logsBase_hbc_aux hF σ

end Geo
end OAI.NumberTheory.Transcendence
