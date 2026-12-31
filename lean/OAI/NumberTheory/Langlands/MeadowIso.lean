module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! Identification of the core affine space. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


open Space

variable {k : Type} [CommRing k] {X : Space k}

lemma affSpacePt_isAffine (ι : Type) : IsAffine (AffSpace (pt k) ι) := by
  let e := (ptIso k).symm
  let e' : AffSpace (Spec (baseAlg k)) ι ≅ AffSpace (pt k) ι :=
    { hom := AffSpace.map e.hom _
      inv := AffSpace.map e.inv _
      hom_inv_id := by rw [← AffSpace.map_comp,e.hom_inv_id,AffSpace.map_id]
      inv_hom_id := by rw [← AffSpace.map_comp,e.inv_hom_id,AffSpace.map_id] }
  exact ⟨_,⟨asIso (AffSpace.ofSpec _ _) ≪≫ e'⟩⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

set_option backward.isDefEq.respectTransparency.types false in
lemma iso_coreProj [IsPerfect p X] (hx : IsAffine X) : IsIso (X.coreProj p) := by
  obtain ⟨C,⟨e⟩⟩ := hx
  have : PerfectRing C p :=
    (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro x y h
    have eq : e.inv.app x = e.inv.app y := by
      refine core.ext p ?_
      change (Spec C).map _ _ = (Spec C).map _ _
      rw [← e.inv.naturality, ← e.inv.naturality]
      exact congrArg _ h
    change @Eq (X _) x y
    simpa using congrArg e.hom.app eq
  intro x
  refine ⟨e.hom.app (core.lift p (e.inv.app x)),?_⟩
  rw [coreProj_app, ← e.hom.naturality]
  simp


def shed (X : Space k) : (X.perfection p).onCore p ⟶ X.onCore p where
  app := (perfection.proj p X).app
  naturality _ _ := (perfection.proj p X).naturality _ _

instance : IsIso (shed p X) := by
  rw [Space.isIso_iff_bijective]
  intro A
  exact (PerfectEquiv.proj p X) _

def coreToPerf (X : Space k) : X.onCore p ⟶ X.perfection p :=
  inv (shed p X) ≫ (X.perfection p).coreProj p

lemma iso_coreToPerf (hx : IsAffine X) : IsIso (coreToPerf p X) := by
  have := iso_coreProj p (hx.perfection p)
  unfold coreToPerf
  infer_instance

lemma coreToPerf_proj (X : Space k) :
    coreToPerf p X ≫ perfection.proj p X = X.coreProj p := by
  rw [coreToPerf,Category.assoc,IsIso.inv_comp_eq]
  exact Space.hom_ext (fun _ x => (perfection.proj p X).naturality _ _)

end OAI.NumberTheory.Langlands.AG


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground

open AG Space

variable (G : Ground) (ι : Type)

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

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
