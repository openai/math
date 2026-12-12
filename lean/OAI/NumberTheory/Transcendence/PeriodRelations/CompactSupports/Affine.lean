module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Compactification
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Compactifiability

Useful criteria from affine or quasi-projective structure.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{0}} {X Y : SFT S} {Y' : SFT T} {u : S ⟶ T}

lemma Compactifiable.of_quasiProjective (X : SFT S) [IsQuasiProjective X.π] :
    X.Compactifiable := by
  obtain ⟨ι,_,g,h⟩ := IsQuasiProjective.embedding (f := X.π)
  let P : SFT S := { X := S ⨯ PSpace ι, π := Limits.prod.fst, sft := {} }
  have : IsProper P.π := by dsimp [P]; infer_instance
  have := Compactifiable.of_proper P
  let f : X ⟶ P := ⟨Limits.prod.lift X.π g,Limits.prod.lift_fst ..⟩
  have : IsImmersion f.hom := h
  exact .of_immersion f

lemma Compactifiable.of_affine [IsAffine S] (X : SFT S) [IsAffine X.X] :
    X.Compactifiable :=
  have := IsQuasiProjective.of_affine X.π
  .of_quasiProjective X

instance Compactifiable.prod (X Y : SFT S) [X.Compactifiable] [Y.Compactifiable] :
    (X.prod Y).Compactifiable := by
  obtain ⟨M⟩ := X.nonempty_cModel
  obtain ⟨N⟩ := Y.nonempty_cModel
  have : IsProper (SFT.fst M.P N.P).hom :=
    MorphismProperty.of_isPullback (prod_pb _ _).flip inferInstance
  have : IsProper (M.P.prod N.P).π := by
    rw [← (SFT.fst _ _).over]
    infer_instance
  have := Compactifiable.of_proper (M.P.prod N.P)
  exact .of_immersion (prodMap M.j N.j)

lemma Compactifiable.of_xImmersion (f : XHom u X Y')
    [IsImmersion f.hom] [Y'.Compactifiable] : X.Compactifiable := by
  let c := Y'.cart u
  have : IsImmersion ((f.lift c).hom ≫ c.hom) := by
    rw [XHom.lift_hom]; infer_instance
  have := IsImmersion.of_comp (f.lift c).hom c.hom
  exact .of_immersion (f.lift c)
end AlgebraicGeometry.SFT
