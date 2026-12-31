module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# The return cape
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f : X ⟶ Y} [IsIso f]

private lemma cancel {A : CommAlgCat k} (x : Y A) : f.app ((inv f).app x) = x :=
  congrArg (·.app x) (IsIso.inv_hom_id f)

def unrobe (U : G.Map H f) [IsIso U.arr] : H.Map G (inv f) where
  arr := inv U.arr
  src a := (mono_iff_injective f).mp inferInstance _ (by rw [← U.src,cancel,cancel])
  tgt a := (mono_iff_injective f).mp inferInstance _ (by rw [← U.tgt,cancel,cancel])
  comp a b h := (mono_iff_injective U.arr).mp inferInstance _ (by simp only [U.comp,cancel])
end

namespace Shape
variable {R : Roster} (S : Shape R)

/-- The return direction on arrow spaces, e.g. to feed the approximation APIs. -/
def capeMap (l : ℕ) : (S.costume l).Map (S.gd l) (inv (S.script l)) :=
  unrobe (S.costumeMap l)

@[reassoc (attr := simp)]
lemma costumeMap_capeMap (l : ℕ) :
    (S.costumeMap l).arr ≫ (S.capeMap l).arr = 𝟙 _ := IsIso.hom_inv_id _

@[reassoc (attr := simp)]
lemma capeMap_costumeMap (l : ℕ) :
    (S.capeMap l).arr ≫ (S.costumeMap l).arr = 𝟙 _ := IsIso.inv_hom_id _

instance (l : ℕ) : IsIso (S.capeMap l).arr :=
  ⟨_,S.capeMap_costumeMap l,S.costumeMap_capeMap l⟩

lemma gd_affine (l : ℕ∞) : IsAffine (S.gd l).arr :=
  (Affine.of_isIso (S.patrolMap l).arr).isAffine
    ((((S.permit_affine l).affine .pt (toPt _)).base (prod.isPullback _ _)).isAffine
      (S.atlas_affine l))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
