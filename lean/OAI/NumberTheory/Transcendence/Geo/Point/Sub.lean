module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Open and closed subschemes in SFT

For open subschemes, we restrict to locally noetherian base schemes,
so that every open subscheme is of finite type.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u
variable {S : Scheme.{u}} (A : SFT S) {B C : SFT S}

section Open

variable [IsLocallyNoetherian S]

instance instLocallyNoetherian : IsLocallyNoetherian A.X :=
  LocallyOfFiniteType.isLocallyNoetherian A.π

/-- Open subscheme. -/
abbrev openSub (U : A.X.Opens) : SFT S where
  X := U
  π := U.ι ≫ A.π
  sft := by
    have : IsSFT U.ι := {}
    infer_instance

/-- Inclusion of an open subscheme. -/
def openImm (U : A.X.Opens) : A.openSub U ⟶ A :=
  ⟨U.ι, rfl⟩

lemma openImm_hom (U : A.X.Opens) : (A.openImm U).hom = U.ι := rfl

instance (U : A.X.Opens) : IsOpenImmersion (A.openImm U).hom :=
  inferInstanceAs (IsOpenImmersion U.ι)

instance (U : A.X.Opens) : Mono (A.openImm U) :=
  (forget S).mono_of_mono_map (by change Mono (A.openImm U).hom; infer_instance)

variable {A}

/-- Restrict a morphism to open subschemes. -/
def Hom.openSub (f : A ⟶ B) (U : A.X.Opens) (V : B.X.Opens)
    (h : U ≤ f.hom ⁻¹ᵁ V) : A.openSub U ⟶ B.openSub V :=
  ⟨f.hom.resLE V U h, by
    change f.hom.resLE V U h ≫ V.ι ≫ B.π = U.ι ≫ A.π
    rw [Scheme.Hom.resLE_comp_ι_assoc, f.over]⟩

lemma Hom.openSub_hom (f : A ⟶ B) (U : A.X.Opens) (V : B.X.Opens) (h) :
    (f.openSub U V h).hom = f.hom.resLE V U h := rfl

@[reassoc (attr := simp)]
lemma Hom.openSub_imm (f : A ⟶ B) (U : A.X.Opens) (V : B.X.Opens) (h) :
    f.openSub U V h ≫ B.openImm V = A.openImm U ≫ f :=
  Hom.ext (Scheme.Hom.resLE_comp_ι ..)

@[simp]
lemma openSub_id (U : A.X.Opens) :
    Hom.openSub (𝟙 A) U U le_rfl = 𝟙 _ := by
  rw [← cancel_mono (A.openImm U)]
  erw [Hom.openSub_imm]
  simp

lemma openSub_comp (f : A ⟶ B) (g : B ⟶ C) (U : A.X.Opens) (V : B.X.Opens)
    (W : C.X.Opens) (hf hg) :
    f.openSub U V hf ≫ g.openSub V W hg =
      Hom.openSub (f ≫ g) U W (hf.trans (f.hom.preimage_mono hg)) := by
  rw [← cancel_mono (C.openImm W)]
  simp

lemma Hom.isPullback_openSub (f : A ⟶ B) (V : B.X.Opens) :
    IsPullback (f.openSub _ V le_rfl).hom (A.openImm _).hom (B.openImm V).hom f.hom := by
  rw [f.openSub_hom, Scheme.Hom.resLE_eq_morphismRestrict]
  exact isPullback_morphismRestrict _ _

variable (A)

/-- Inclusion of nested opens. -/
def openIncl {U V : A.X.Opens} (h : U ≤ V) : A.openSub U ⟶ A.openSub V :=
  ⟨A.X.homOfLE h, by
    change A.X.homOfLE h ≫ V.ι ≫ A.π = U.ι ≫ A.π
    simp⟩

lemma openIncl_hom {U V : A.X.Opens} (h : U ≤ V) :
    (A.openIncl h).hom = A.X.homOfLE h := rfl

@[reassoc (attr := simp)]
lemma openIncl_imm {U V : A.X.Opens} (h : U ≤ V) :
    A.openIncl h ≫ A.openImm V = A.openImm U := by
  ext
  simp [openImm_hom, openIncl_hom]

instance : IsIso (A.openImm ⊤) := by
  have : IsIso (A.openImm ⊤).hom := inferInstanceAs (IsIso A.X.topIso.hom)
  exact isIso_of_hom _

variable {A}

/-- Lift a morphism to an open subscheme. -/
def Hom.openLift (f : A ⟶ B) (V : B.X.Opens) (h : ⊤ ≤ f.hom ⁻¹ᵁ V) :
    A ⟶ B.openSub V :=
  inv (A.openImm ⊤) ≫ f.openSub ⊤ V h

@[reassoc (attr := simp)]
lemma Hom.openLift_imm (f : A ⟶ B) (V : B.X.Opens) (h) :
    f.openLift V h ≫ B.openImm V = f := by
  simp [Hom.openLift]

end Open

section Closed

open Scheme.IdealSheafData

/-- Closed subscheme defined by an ideal. -/
abbrev closedSub (I : A.X.IdealSheafData) : SFT S where
  X := I.subscheme
  π := I.subschemeι ≫ A.π
  sft := by
    have : IsSFT I.subschemeι := {}
    infer_instance

def closedImm (I : A.X.IdealSheafData) : A.closedSub I ⟶ A :=
  ⟨I.subschemeι, rfl⟩

lemma closedImm_hom (I : A.X.IdealSheafData) :
    (A.closedImm I).hom = I.subschemeι := rfl

instance (I : A.X.IdealSheafData) : IsClosedImmersion (A.closedImm I).hom :=
  inferInstanceAs (IsClosedImmersion I.subschemeι)

instance (I : A.X.IdealSheafData) : Mono (A.closedImm I) :=
  (forget S).mono_of_mono_map (by change Mono (A.closedImm I).hom; infer_instance)

instance : IsIso (A.closedImm ⊥) := by
  have : IsIso (A.closedImm ⊥).hom := by rw [closedImm_hom]; infer_instance
  exact isIso_of_hom _

@[simp]
lemma ker_closedImm (I : A.X.IdealSheafData) : (A.closedImm I).hom.ker = I := I.ker_subschemeι

variable {A}

/-- Lift to a closed subscheme. -/
def Hom.closedLift (f : A ⟶ B) (J : B.X.IdealSheafData) (h : J ≤ f.hom.ker) :
    A ⟶ B.closedSub J :=
  ⟨IsClosedImmersion.lift J.subschemeι f.hom (by rw [ker_subschemeι]; exact h), by
    change _ ≫ J.subschemeι ≫ B.π = _
    rw [IsClosedImmersion.lift_fac_assoc, f.over]⟩

@[reassoc (attr := simp)]
lemma Hom.closedLift_imm (f : A ⟶ B) (J : B.X.IdealSheafData) (h) :
    f.closedLift J h ≫ B.closedImm J = f := by
  apply Hom.ext
  simp only [comp_hom, closedImm_hom, closedLift, IsClosedImmersion.lift_fac]

/-- Restrict to closed subschemes. -/
def Hom.closedSub (f : A ⟶ B) (I : A.X.IdealSheafData) (J : B.X.IdealSheafData)
    (h : J.comap f.hom ≤ I) : A.closedSub I ⟶ B.closedSub J :=
  Hom.closedLift (A.closedImm I ≫ f) J (le_map_iff_comap_le.mpr h)

lemma Hom.closedSub_hom (f : A ⟶ B) (I : A.X.IdealSheafData)
    (J : B.X.IdealSheafData) (h) :
    (f.closedSub I J h).hom = I.subschemeMap J f.hom (le_map_iff_comap_le.mpr h) := rfl

@[reassoc (attr := simp)]
lemma Hom.closedSub_imm (f : A ⟶ B) (I : A.X.IdealSheafData)
    (J : B.X.IdealSheafData) (h) :
    f.closedSub I J h ≫ B.closedImm J = A.closedImm I ≫ f := closedLift_imm ..

@[simp]
lemma closedSub_id (I : A.X.IdealSheafData) (h) :
    Hom.closedSub (𝟙 A) I I h = 𝟙 _ := by
  rw [← cancel_mono (A.closedImm I)]
  simp

lemma closedSub_comp (f : A ⟶ B) (g : B ⟶ C) (I : A.X.IdealSheafData)
    (J : B.X.IdealSheafData) (K : C.X.IdealSheafData) (hf hg) :
    f.closedSub I J hf ≫ g.closedSub J K hg =
      Hom.closedSub (f ≫ g) I K (by
        rw [comp_hom, comap_comp]
        exact le_trans (comap_mono _ hg) hf) := by
  rw [← cancel_mono (C.closedImm K)]
  simp

lemma Hom.isPullback_closedSub (f : A ⟶ B) (J : B.X.IdealSheafData) :
    IsPullback (f.closedSub _ J le_rfl).hom (A.closedImm _).hom (B.closedImm J).hom f.hom := by
  refine (isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_).flip
  · rw [← comp_hom, ← comp_hom, closedSub_imm]
  · simp

variable (A)

/-- Inclusion of nested closed subschemes. -/
def closedIncl {I J : A.X.IdealSheafData} (h : I ≤ J) :
    A.closedSub J ⟶ A.closedSub I :=
  ⟨inclusion h, by
    change inclusion h ≫ I.subschemeι ≫ A.π = J.subschemeι ≫ A.π
    rw [inclusion_subschemeι_assoc]⟩

lemma closedIncl_hom {I J : A.X.IdealSheafData} (h : I ≤ J) :
    (A.closedIncl h).hom = inclusion h := rfl

@[reassoc (attr := simp)]
lemma closedIncl_imm {I J : A.X.IdealSheafData} (h : I ≤ J) :
    A.closedIncl h ≫ A.closedImm I = A.closedImm J := by
  ext
  rw [comp_hom, closedImm_hom, closedIncl_hom, inclusion_subschemeι, closedImm_hom]

end Closed

instance [CompactSpace S] : CompactSpace A.X :=
  QuasiCompact.compactSpace_of_compactSpace A.π

instance [IsNoetherian S] : IsNoetherian A.X where

end AlgebraicGeometry.SFT
