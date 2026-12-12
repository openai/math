module

public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Base change for open and closed subschemes -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {A B C : SFT S} {A' B' C' : SFT T} {u : S ⟶ T}
variable {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'}
variable {f : A ⟶ B} {f' : A' ⟶ B'}

lemma Cart.Comm.of_mono {g : B ⟶ C} {g' : B' ⟶ C'} [Mono g'.hom]
    (hg : b.Comm c g g') (h : a.Comm c (f ≫ g) (f' ≫ g')) :
    a.Comm b f f' := by
  unfold Comm
  rw [← cancel_mono g'.hom]
  simpa only [Comm, SFT.comp_hom, Category.assoc, hg.eq] using h

section Open

variable [IsLocallyNoetherian S] [IsLocallyNoetherian T]

lemma Hom.isPullback_openSub_of_eq (f : A ⟶ B) {I : A.X.Opens} {J : B.X.Opens}
    (h : I = f.hom ⁻¹ᵁ J) :
    IsPullback (f.openSub I J h.le).hom (A.openImm I).hom (B.openImm J).hom f.hom := by
  subst I
  exact f.isPullback_openSub J

lemma Hom.isIso_openSub (f : A ⟶ B) [IsIso f] {I : A.X.Opens} {J : B.X.Opens}
    (h : I = f.hom ⁻¹ᵁ J) : IsIso (f.openSub I J h.le) := by
  have := (f.isPullback_openSub_of_eq h).isIso_fst_of_isIso
  exact isIso_of_hom _

/-- Base change of an open subscheme. -/
def Cart.openSub (a : Cart u A A') (I : A.X.Opens) (J : A'.X.Opens)
    (h : I = a.hom ⁻¹ᵁ J) : Cart u (A.openSub I) (A'.openSub J) where
  hom := a.hom.resLE J I h.le
  pb := by
    rw [← (A.openImm I).over, ← (A'.openImm J).over]
    refine IsPullback.paste_vert ?_ a.pb
    subst I
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact isPullback_morphismRestrict _ _

lemma Cart.comm_openImm (a : Cart u A A') {I : A.X.Opens} {J : A'.X.Opens} (h) :
    (a.openSub I J h).Comm a (A.openImm I) (A'.openImm J) :=
  (Scheme.Hom.resLE_comp_ι ..).symm

@[reassoc (attr := simp)]
lemma Cart.openSub_imm (a : Cart u A A') (I : A.X.Opens) (J : A'.X.Opens) (h) :
    (a.openSub I J h).hom ≫ (A'.openImm J).hom = (A.openImm I).hom ≫ a.hom :=
  (a.comm_openImm h).eq.symm

variable {I : A.X.Opens} {I' : A'.X.Opens}
variable {J : B.X.Opens} {J' : B'.X.Opens}

lemma Cart.Comm.openSub (h : a.Comm b f f') (hI hJ hf hf') :
    (a.openSub I I' hI).Comm (b.openSub J J' hJ) (f.openSub I J hf) (f'.openSub I' J' hf') := by
  apply (b.comm_openImm hJ).of_mono
  simp only [Hom.openSub_imm]
  exact (a.comm_openImm hI).comp h

lemma Cart.Comm.openLift (h : a.Comm b f f') (hJ hf hf') :
    a.Comm (b.openSub J J' hJ) (f.openLift J hf) (f'.openLift J' hf') := by
  apply (b.comm_openImm hJ).of_mono
  simpa only [Hom.openLift_imm] using h

def baseChangeOpenIso (A : SFT T) (u : S ⟶ T) (I : A.X.Opens) :
    (A.openSub I).baseChange u ≅ (A.baseChange u).openSub ((A.cart u).hom ⁻¹ᵁ I) :=
  ((A.openSub I).cart u).iso ((A.cart u).openSub _ I rfl)

@[reassoc (attr := simp)]
lemma baseChangeOpenIso_hom_imm (A : SFT T) (u : S ⟶ T) (I : A.X.Opens) :
    (A.baseChangeOpenIso u I).hom ≫ (A.baseChange u).openImm _ = (A.openImm I).baseChange u := by
  have h := (((A.openSub I).cart u).comm_iso _).comp ((A.cart u).comm_openImm (J := I) rfl)
  rw [Category.id_comp] at h
  exact h.unique (comm_baseChange _ _)

@[reassoc (attr := simp)]
lemma baseChangeOpenIso_inv_imm (A : SFT T) (u : S ⟶ T) (I : A.X.Opens) :
    (A.baseChangeOpenIso u I).inv ≫ (A.openImm I).baseChange u = (A.baseChange u).openImm _ := by
  rw [← baseChangeOpenIso_hom_imm, Iso.inv_hom_id_assoc]

end Open

section Closed

open Scheme.IdealSheafData

lemma Hom.isPullback_closedSub_of_eq (f : A ⟶ B) {I : A.X.IdealSheafData} {J : B.X.IdealSheafData}
    (h : I = J.comap f.hom) :
    IsPullback (f.closedSub I J h.ge).hom (A.closedImm I).hom (B.closedImm J).hom f.hom := by
  subst I
  exact f.isPullback_closedSub J

lemma Hom.isIso_closedSub (f : A ⟶ B) [IsIso f] {I : A.X.IdealSheafData} {J : B.X.IdealSheafData}
    (h : I = J.comap f.hom) : IsIso (f.closedSub I J h.ge) := by
  have := (f.isPullback_closedSub_of_eq h).isIso_fst_of_isIso
  exact isIso_of_hom _

/-- Base change of a closed subscheme. -/
def Cart.closedSub (a : Cart u A A') (I : A.X.IdealSheafData) (J : A'.X.IdealSheafData)
    (h : I = J.comap a.hom) : Cart u (A.closedSub I) (A'.closedSub J) where
  hom := I.subschemeMap J a.hom (le_map_iff_comap_le.mpr h.ge)
  pb := by
    rw [← (A.closedImm I).over, ← (A'.closedImm J).over]
    refine IsPullback.paste_vert ?_ a.pb
    rw [closedImm_hom, closedImm_hom]
    refine (isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_).flip
    · exact (subschemeMap_subschemeι ..).symm
    · simpa using h.symm

lemma Cart.comm_closedImm (a : Cart u A A') {I : A.X.IdealSheafData} {J : A'.X.IdealSheafData} (h) :
    (a.closedSub I J h).Comm a (A.closedImm I) (A'.closedImm J) :=
  (subschemeMap_subschemeι I J a.hom (le_map_iff_comap_le.mpr h.ge)).symm

@[reassoc (attr := simp)]
lemma Cart.closedSub_imm (a : Cart u A A') (I : A.X.IdealSheafData) (J : A'.X.IdealSheafData) (h) :
    (a.closedSub I J h).hom ≫ (A'.closedImm J).hom = (A.closedImm I).hom ≫ a.hom :=
  (a.comm_closedImm h).eq.symm

variable {I : A.X.IdealSheafData} {I' : A'.X.IdealSheafData}
variable {J : B.X.IdealSheafData} {J' : B'.X.IdealSheafData}

lemma Cart.Comm.closedSub (h : a.Comm b f f') (hI hJ hf hf') :
    (a.closedSub I I' hI).Comm (b.closedSub J J' hJ)
      (f.closedSub I J hf) (f'.closedSub I' J' hf') := by
  apply (b.comm_closedImm hJ).of_mono
  simp only [Hom.closedSub_imm]
  exact (a.comm_closedImm hI).comp h

lemma Cart.Comm.closedLift (h : a.Comm b f f') (hJ hf hf') :
    a.Comm (b.closedSub J J' hJ) (f.closedLift J hf) (f'.closedLift J' hf') := by
  apply (b.comm_closedImm hJ).of_mono
  simpa only [Hom.closedLift_imm] using h

def baseChangeClosedIso (A : SFT T) (u : S ⟶ T) (I : A.X.IdealSheafData) :
    (A.closedSub I).baseChange u ≅ (A.baseChange u).closedSub (I.comap (A.cart u).hom) :=
  ((A.closedSub I).cart u).iso ((A.cart u).closedSub _ I rfl)

@[reassoc (attr := simp)]
lemma baseChangeClosedIso_hom_imm (A : SFT T) (u : S ⟶ T) (I : A.X.IdealSheafData) :
    (A.baseChangeClosedIso u I).hom ≫ (A.baseChange u).closedImm _ =
      (A.closedImm I).baseChange u := by
  have h := (((A.closedSub I).cart u).comm_iso _).comp ((A.cart u).comm_closedImm (J := I) rfl)
  rw [Category.id_comp] at h
  exact h.unique (comm_baseChange _ _)

@[reassoc (attr := simp)]
lemma baseChangeClosedIso_inv_imm (A : SFT T) (u : S ⟶ T) (I : A.X.IdealSheafData) :
    (A.baseChangeClosedIso u I).inv ≫ (A.closedImm I).baseChange u =
      (A.baseChange u).closedImm _ := by
  rw [← baseChangeClosedIso_hom_imm, Iso.inv_hom_id_assoc]

end Closed

end AlgebraicGeometry.SFT
