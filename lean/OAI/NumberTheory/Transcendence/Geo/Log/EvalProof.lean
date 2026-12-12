module

public import OAI.NumberTheory.Transcendence.Geo.Log.EvalComparison
import OAI.NumberTheory.Transcendence.Geo.Log.Admissible
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC

/-!
# Finiteness and derived base change

Termwise dévissage of bounded hypercohomology on an admissible family.
-/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogFam

open DiffSpace

variable {F : Theory} {S T : LogSch} {A : LogFam S} {B : LogFam T} {u : S ⟶ T}
variable {K L : Type} [CommRing K] [CommRing L]

private lemma vertex_finite_aux [QC.CohFinite.{0}] [IsNoetherianRing K]
    (hF : IsDR F) (s : S.X ⟶ Sp K) [IsIso s]
    (proj : IsProjective A.π.hom) (adm : A.Admissible) :
    letI := A.evalAction F s.spSections
    (A.evalObj F).IsHFinite K := by
  have := IsProjective.isProper A.π.hom
  have := QuasiCompact.compactSpace_of_compactSpace (A.π.hom ≫ s)
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian (A.π.hom ≫ s)
  refine hF.isHFinite (A.spaceScalar s.spSections) (Q := ModSh.FP) ?_
    adm.bounded adm.piece_fp
  rw [show (A.spaceScalar s.spSections).val = (A.π.hom ≫ s).spSections from
    (A.π.hom.comp_spSections s).symm]
  exact QC.CohFinite.projective (A.π.hom ≫ s)

private lemma vertex_rbc_aux
    (hF : IsDR F) (σ : K →+* L)
    (t : T.X ⟶ Sp K) [IsIso t] (s : S.X ⟶ Sp L) [IsIso s]
    {f : A.Map B u} (adm : B.Admissible) (ft : IsSFT B.π.hom) (bc : f.IsBC)
    (square : u.hom ≫ t = s ≫ Sp.map σ) (flat : σ.Flat ∨ B.FlatFamily) :
    letI := B.evalAction F t.spSections
    letI := A.evalAction F s.spSections
    (f.eval F).RBC σ := by
  have := QuasiCompact.compactSpace_of_compactSpace (B.π.hom ≫ t)
  have := quasiSeparatedSpace_of_quasiSeparated (B.π.hom ≫ t)
  refine hF.comparison f.space (B.spaceScalar t.spSections) (A.spaceScalar s.spSections)
    (P := Cx.MapDevissage.rbc σ)
    (Q := QC.Eligible σ (B.π.hom ≫ t)) ?_ bc.omegaBC adm.bounded ?_
  · have h := QC.cohRBC.{0,0} (bc.sq.paste_vert (IsPullback.of_vert_isIso ⟨square⟩))
    rw [Scheme.Hom.comp_spSections, Scheme.Hom.comp_spSections] at h
    exact h
  · refine fun i => ⟨adm.piece_qc i, flat.imp_right ?_⟩
    rintro ⟨hflat, hv⟩
    exact (hv.piece i).flatOver _

public theorem EvalFacts.assemblyStep [QC.CohFinite.{0}] : EvalFacts where
  vertex_finite hF _ s _ _ proj adm := vertex_finite_aux hF s proj adm
  vertex_rbc hF σ _ _ t _ s _ _ _ _ _ adm ft bc square flat :=
    vertex_rbc_aux hF σ t s adm ft bc square flat

end OAI.NumberTheory.Transcendence.LogFam
