module

public import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
import OAI.NumberTheory.Transcendence.Geo.QC.Affine

/-!
# The complex of de Rham forms computes derived sections in the affine case
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory DiffSpace

variable {K : Type} [CommRing K]
variable {S T : LogSch} {X : LogFam S} {Y : LogFam T} {u : S ⟶ T}

section
attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

/-- Global forms give derived cochains. -/
def secInto (X : LogFam S) : X.secCx.Hom X.drCx :=
  DiffSpace.into.obj X.space

lemma secInto_linear (X : LogFam S) (α : K →+* S.X.𝒪.Sections) :
    letI := X.secAction α
    letI := X.drAction α
    X.secInto.Linear K :=
  DiffSpace.into.linear (X.spaceScalar α)

lemma Map.dr_secInto (f : X.Map Y u) :
    f.dr.comp Y.secInto = X.secInto.comp f.sec :=
  DiffSpace.into.naturality f.space
end

lemma secInto_qiso (X : LogFam S) [IsAffine X.X] (qc : ∀ i, (X.diff.piece i).QC) :
    X.secInto.Qiso :=
  X.diff.cdga.cx.intoRsections_qiso_affine
    ⟨0, fun p => (X.diff.stalk p).cdga.isGE_zero (X.diff.stalk p).cdga_nonneg⟩
    (fun i => ⟨(X.diff.piece i).action, qc i⟩)

lemma secInto_qiso_strict (X : LogFam S) [IsAffine X.X] (h : X.π.IsStrict) :
    X.secInto.Qiso :=
  X.secInto_qiso (piece_qc h)

end OAI.NumberTheory.Transcendence.LogFam

namespace OAI.NumberTheory.Transcendence.Geo

open AlgebraicGeometry LogSch LogFam Opposite

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

lemma Ninto_qiso_affine {K : Type} [CommRing K] (X : SchFT K) [IsAffine X.X] :
    ((Ninto K).app (op X)).Qiso :=
  let : IsAffine ((ofSFT (Sp K)).obj X).X := show IsAffine X.X from inferInstance
  secInto_qiso_strict ((ofSFT _).obj X) (unitsMap_strict _)

end OAI.NumberTheory.Transcendence.Geo
