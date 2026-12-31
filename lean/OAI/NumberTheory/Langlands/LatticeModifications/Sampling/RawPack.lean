module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra

/-! # Packing raw points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall UFrame _root_.CategoryTheory

section

variable {k : Type} [CommRing k] {X : Space k}
         {A : CommAlgCat.{0} k} {I : Type}

lemma pack_data (h : IsAffine X) :
    Function.Bijective (fun (z : X (PowAlg I A)) i => X.map (proj A i) z) := by
  obtain ⟨_,⟨e⟩⟩ := h
  constructor
  · intro x y f
    suffices e.inv.app x = e.inv.app y by simpa using congrArg e.hom.app this
    have g (i : I) : e.inv.app x ≫ proj A i = e.inv.app y ≫ proj A i :=
      (e.inv.naturality ..).symm.trans ((congrArg e.inv.app (congrFun f i)).trans (e.inv.naturality ..))
    change @Eq (_ ⟶ _) _ _
    ext a i
    exact ConcreteCategory.congr_hom (g i) a
  intro z
  refine ⟨e.hom.app (family (fun i => e.inv.app (z i))),funext fun i => ?_⟩
  refine (e.hom.naturality ..).symm.trans ?_
  change e.hom.app (e.inv.app _) = _
  simp

end


variable {R : Roster} {S : Shape R} {l : ℕ∞} {A : R.Alg} {I : Type}

def rawPack (z : I → S.atlas l A) : S.atlas l (PowAlg I A) :=
  ((pack_data (S.atlas_affine l)).surjective z).choose

lemma rawPack_proj (z : I → S.atlas l A) (i : I) :
    (S.atlas _).map (proj _ i) (rawPack z) = z i :=
  congrFun ((pack_data (S.atlas_affine l)).surjective z).choose_spec i

lemma raw_ext {x y : S.atlas l (PowAlg I A)}
    (e : ∀ i, (S.atlas _).map (proj _ i) x = (S.atlas _).map (proj _ i) y) :
    x = y :=
  (pack_data (S.atlas_affine l)).injective (funext e)

lemma rawPack_const (x : S.atlas l A) :
    rawPack (fun _ : I => x) = (S.atlas _).map (family (fun _ => 𝟙 _)) x :=
  raw_ext fun i => by rw [rawPack_proj,← (S.atlas _).map_comp,family_proj,(S.atlas _).map_id]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
