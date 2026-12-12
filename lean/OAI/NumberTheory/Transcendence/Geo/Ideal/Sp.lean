module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Ideal sheaves on the spectrum of a ring

`Sp.ideal` passes from ideals to ideal sheaves.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Sp

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

open Scheme IdealSheafData

def idealEquivOfBijective (f : A →+* B) (h : Function.Bijective f) : Ideal A ≃+*o Ideal B where
  __ := (Ideal.relIsoOfBijective f h).symm
  map_mul' := Ideal.map_mul f
  map_add' x y := Ideal.map_sup f x y
  map_le_map_iff' := (Ideal.relIsoOfBijective f h).symm.le_iff_le

/-- On an affine scheme, ideal sheaves correspond to ideals of the ring.
Together with product and order compatibility. -/
def ideal : Ideal A ≃+*o (Sp A).IdealSheafData :=
  (idealEquivOfBijective (A := Γ(Sp A, ⊤)) (B := A) (ΓSpecIso (.of A)).hom.hom
    (ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.bijective).symm.trans
    equivOfIsAffine.symm

lemma ideal_eq (I : Ideal A) :
    Sp.ideal I = ofIdealTop (I.comap (ΓSpecIso (.of A)).hom.hom) := rfl

lemma ideal_le_ideal {I J : Ideal A} : Sp.ideal I ≤ Sp.ideal J ↔ I ≤ J :=
  Sp.ideal.map_le_map_iff'

lemma ideal_surjective : Function.Surjective (Sp.ideal (A := A)) := Sp.ideal.surjective

lemma ker_map (f : A →+* B) : (Sp.map f).ker = Sp.ideal (RingHom.ker f) := by
  rw [ideal_eq, ker_of_isAffine, RingHom.comap_ker]
  have e :
      f.comp (ΓSpecIso (.of A)).hom.hom =
      (ΓSpecIso (.of B)).hom.hom.comp (Sp.map f).appTop.hom :=
    congrArg CommRingCat.Hom.hom (ΓSpecIso_naturality (CommRingCat.ofHom f)).symm
  rw [e]
  exact congrArg ofIdealTop
    (RingHom.ker_equiv_comp _ (ΓSpecIso (.of B)).commRingCatIsoToRingEquiv).symm

lemma ker_mk (I : Ideal A) : (Sp.map (Ideal.Quotient.mk I)).ker = Sp.ideal I := by
  rw [ker_map, Ideal.mk_ker]

lemma map_ideal (f : A →+* B) (I : Ideal B) :
    (Sp.ideal I).map (Sp.map f) = Sp.ideal (I.comap f) := by
  rw [← ker_mk I, map_ker, ← Sp.map_comp, ker_map, ← RingHom.comap_ker, Ideal.mk_ker]

lemma comap_ideal (f : A →+* B) (I : Ideal A) :
    (Sp.ideal I).comap (Sp.map f) = Sp.ideal (I.map f) := by
  apply eq_of_forall_ge_iff
  intro K
  obtain ⟨J, rfl⟩ := ideal_surjective K
  rw [← le_map_iff_comap_le, map_ideal, ideal_le_ideal, ideal_le_ideal, Ideal.map_le_iff_le_comap]

lemma coe_support_ideal (I : Ideal A) :
    ((Sp.ideal I).support : Set (Sp A)) = PrimeSpectrum.zeroLocus I := by
  rw [ideal_eq, coe_support_ofIdealTop, Spec_zeroLocus]
  congr 1
  ext x
  change (ΓSpecIso (.of A)).hom ((ΓSpecIso (.of A)).inv x) ∈ I ↔ x ∈ I
  rw [Iso.inv_hom_id_apply]

lemma mem_support_ideal (I : Ideal A) (x : Sp A) :
    x ∈ (Sp.ideal I).support ↔ I ≤ x.asIdeal := by
  change x ∈ ((Sp.ideal I).support : Set (Sp A)) ↔ _
  rw [coe_support_ideal]
  rfl

end AlgebraicGeometry.Sp
