module

public import OAI.NumberTheory.Langlands.MeadowIso

/-! Meadows with unrestrained algebraically closed ground field. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

structure Savanna where
  p : ℕ
  [prime : Fact p.Prime]
  k : Type
  [fld : Field k]
  [char : CharP k p]
  [algClosed : IsAlgClosed k]

abbrev Ground.savanna (G : Ground) : Savanna where
  p := G.p
  k := G.k

namespace Savanna
attribute [instance] prime fld char algClosed

variable (G : Savanna)

abbrev Alg := CommAlgCat.{0} G.k

/-- Perfect affine space in core coordinates. -/
def meadow (ι : Type) : Space G.k where
  obj A := ι → core G.p A
  map f v := (core.map G.p f).hom.toRingHom ∘ v
  map_id _ := by rw [core.map_id]; rfl
  map_comp _ _ _ := by rw [core.map_comp]; rfl

variable (ι : Type)

abbrev unitFlat := AffSpace (pt G.k) ι

def meadowCore : G.meadow ι ≅ (G.unitFlat ι).onCore G.p where
  hom := ⟨fun v => ((),v), fun _ _ => rfl⟩
  inv := ⟨Prod.snd,fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def meadowPerf : G.meadow ι ⟶ (G.unitFlat ι).perfection G.p :=
  (G.meadowCore ι).hom ≫ coreToPerf _ _

instance : IsIso (G.meadowPerf ι) := by
  have : IsIso (coreToPerf G.p (G.unitFlat ι)) := iso_coreToPerf _ (affSpacePt_isAffine _)
  unfold meadowPerf
  infer_instance

lemma meadowPerf_app {A : G.Alg} (v : G.meadow ι A) :
    (G.meadowPerf ι ≫ Space.perfection.proj _ _).app v =
      ((),fun i => core.proj _ _ (v i)) := by
  rw [meadowPerf,Category.assoc,coreToPerf_proj]; rfl

lemma meadow_affine : IsAffine (G.meadow ι) := by
  obtain ⟨B,⟨e⟩⟩ := (affSpacePt_isAffine (k := G.k) ι).perfection G.p
  exact ⟨_,⟨e ≪≫ (asIso (G.meadowPerf ι)).symm⟩⟩

instance : Space.IsPerfect G.p (G.meadow ι) :=
  (OpenImm.of_isIso (G.meadowPerf ι)).isPerfect _

end Savanna
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
