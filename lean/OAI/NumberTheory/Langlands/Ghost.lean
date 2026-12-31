module

public import OAI.NumberTheory.Langlands.AG.SpaceResidue
public import OAI.NumberTheory.Langlands.AG.SpaceZariski
public import OAI.NumberTheory.Langlands.LatticeModifications.Ghost.Ghost

/-! # Zariski descent of ghost elements -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands
open AG AG.Space
variable {k : Type} [CommRing k]

lemma AG.Zariski.of_residue (X : Space k)
    (h : ∀ A, Function.Bijective fun x : X A => fun q ↦ X.map (toResidue q) x) :
    Zariski X := by
  have : ZariskiSep X :=
    ⟨fun e ↦ (h _).injective (funext fun _ ↦ (e.map _).eq_of_localRing)⟩
  apply Zariski.mk'
  intro A S hs f
  have mem (q : PrimeSpectrum A) : S.mem (toResidue q) :=
    ((S.covering_spec.mpr hs) (toResidue q)).mem_of_localRing
  obtain ⟨x,hx⟩ := (h A).surjective fun q ↦ f.app ⟨_, mem q⟩
  refine ⟨x, fun B g hg ↦ (h B).injective (funext fun q ↦ ?_)⟩
  let r := primeMap (g ≫ toResidue q) ⊥
  obtain ⟨φ,e⟩ := exists_liftResidue r (g ≫ toResidue q) (Field.toIsField _) ⊥ rfl
  have hxr : X.map (toResidue r) x = f.app ⟨_,mem r⟩ := congrFun hx r
  erw [← map_comp, ← e, map_comp, hxr, ← f.naturality, ← f.naturality]
  exact congrArg f.app (Subtype.ext e)

namespace LatticeModifications.Ghost
open _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

lemma field_bijective (K : Type) [Field K] :
    Function.Bijective (algebraMap (Laurent p K) (Ghost p K)) := by
  let q := (⊥ : PrimeSpectrum K)
  have h : Function.Bijective
      (Laurent.map (p := p) (algebraMap K q.asIdeal.ResidueField)) :=
    (Laurent.congr (RingEquiv.ofBijective (algebraMap K q.asIdeal.ResidueField)
      ⟨RingHom.injective _, q.asIdeal.algebraMap_residueField_surjective⟩)).bijective
  constructor
  · intro x y hxy
    apply h.injective
    rw [← eval_laurent, ← eval_laurent, hxy]
  · intro x
    obtain ⟨y,e⟩ := h.surjective (eval q x)
    refine ⟨y, ext fun r ↦ ?_⟩
    rw [Subsingleton.elim r q, eval_laurent]
    exact e

def res (f : A ⟶ B) : Ghost p A →+* Ghost p B := map f.hom.toRingHom

lemma res_residue (q : PrimeSpectrum A) (x : Ghost p A) :
    res (toResidue q) x = algebraMap _ _ (eval q x) := by
  ext r
  rw [res, eval_map _ _ (primeMap_toResidue q r), eval_laurent]
  congr 2
  ext
  erw [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]; rfl

lemma res_comp (f : A ⟶ B) (g : B ⟶ C) (x : Ghost p A) :
    res g (res f x) = res (f ≫ g) x :=
  DFunLike.congr_fun (map_comp ..).symm _

lemma res_residue_bijective :
    Function.Bijective (fun x : Ghost p A ↦ fun q ↦ res (toResidue q) x) := by
  constructor
  · intro x y e
    ext q
    apply (field_bijective (residueAlg q)).injective
    rw [← res_residue, ← res_residue]
    exact congrFun e q
  · intro x
    choose y hy using fun q ↦ (field_bijective (residueAlg q)).surjective (x q)
    exact ⟨mk y, funext fun q ↦ by dsimp only; rw [res_residue, eval_mk]; exact hy q⟩

def space (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] : Space k where
  obj A := Ghost p A
  map f := res f
  map_id _ := DFunLike.congr_fun map_id _
  map_comp f g x := (res_comp f g x).symm

instance : Zariski (space p k) :=
  .of_residue _ fun _ ↦ res_residue_bijective

end LatticeModifications.Ghost
end OAI.NumberTheory.Langlands
