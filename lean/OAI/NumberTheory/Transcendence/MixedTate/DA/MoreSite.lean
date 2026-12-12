module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Site
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth

/-!
# Additional constructions in `SmFT`

Open subsets (mirroring `SFT` operations), and projective space.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.SmFT

variable {k : Type} [Field k] {A B C : SmFT k}

/-! ## Open subschemes -/

section

variable (A)

/-- An open subscheme. -/
@[implicit_reducible] def openSub (U : A.X.Opens) : SmFT k where
  toSFT := A.toSFT.openSub U
  smooth := inferInstanceAs (Smooth (U.ι ≫ A.π))

@[simp] lemma openSub_toSFT (U : A.X.Opens) :
    (A.openSub U).toSFT = A.toSFT.openSub U := rfl

def openImm (U : A.X.Opens) : A.openSub U ⟶ A :=
  ⟨A.toSFT.openImm U⟩

@[simp] lemma openImm_base (U : A.X.Opens) :
    (A.openImm U).base = A.toSFT.openImm U := rfl

instance (U : A.X.Opens) : IsOpenImmersion (A.openImm U).base.hom :=
  inferInstanceAs (IsOpenImmersion U.ι)

instance (U : A.X.Opens) : Mono (A.openImm U) :=
  (forget k).mono_of_mono_map (inferInstanceAs (Mono (A.toSFT.openImm U)))

instance : IsIso (A.openImm ⊤) := by
  have : IsIso (A.openImm ⊤).base := inferInstanceAs (IsIso (A.toSFT.openImm ⊤))
  exact isIso_of_base _

def openIncl {U V : A.X.Opens} (h : U ≤ V) : A.openSub U ⟶ A.openSub V :=
  ⟨A.toSFT.openIncl h⟩

@[simp] lemma openIncl_base {U V : A.X.Opens} (h : U ≤ V) :
    (A.openIncl h).base = A.toSFT.openIncl h := rfl

@[reassoc (attr := simp)]
lemma openIncl_imm {U V : A.X.Opens} (h : U ≤ V) :
    A.openIncl h ≫ A.openImm V = A.openImm U :=
  Hom.ext (A.toSFT.openIncl_imm h)

instance {U V : A.X.Opens} (h : U ≤ V) : IsOpenImmersion (A.openIncl h).base.hom :=
  inferInstanceAs (IsOpenImmersion (A.X.homOfLE h))

instance {U V : A.X.Opens} (h : U ≤ V) : Mono (A.openIncl h) :=
  mono_of_mono_fac (openIncl_imm A h)

@[simp] lemma openIncl_self (U : A.X.Opens) : A.openIncl (le_refl U) = 𝟙 _ := by
  rw [← cancel_mono (A.openImm U)]; simp

@[reassoc (attr := simp)]
lemma openIncl_openIncl {U V W : A.X.Opens} (h : U ≤ V) (g : V ≤ W) :
    A.openIncl h ≫ A.openIncl g = A.openIncl (h.trans g) := by
  rw [← cancel_mono (A.openImm W)]; simp

variable {A}

def Hom.openLift (f : A ⟶ B) (V : B.X.Opens) (h : ⊤ ≤ f.base.hom ⁻¹ᵁ V) :
    A ⟶ B.openSub V :=
  ⟨f.base.openLift V h⟩

@[simp] lemma Hom.openLift_base (f : A ⟶ B) (V : B.X.Opens) (h) :
    (f.openLift V h).base = f.base.openLift V h := rfl

@[reassoc (attr := simp)]
lemma Hom.openLift_imm (f : A ⟶ B) (V : B.X.Opens) (h) :
    f.openLift V h ≫ B.openImm V = f :=
  ext (f.base.openLift_imm ..)

def Hom.openSub (f : A ⟶ B) (U : A.X.Opens) (V : B.X.Opens)
    (h : U ≤ f.base.hom ⁻¹ᵁ V) : A.openSub U ⟶ B.openSub V :=
  ⟨f.base.openSub U V h⟩

@[simp] lemma Hom.openSub_base (f : A ⟶ B) (U : A.X.Opens) (V : B.X.Opens) (h) :
    (f.openSub U V h).base = f.base.openSub U V h := rfl

@[reassoc (attr := simp)]
lemma Hom.openSub_imm (f : A ⟶ B) (U : A.X.Opens) (V : B.X.Opens) (h) :
    f.openSub U V h ≫ B.openImm V = A.openImm U ≫ f :=
  ext (f.base.openSub_imm ..)

@[simp] lemma openSub_id (U : A.X.Opens) :
    Hom.openSub (𝟙 A) U U le_rfl = 𝟙 _ :=
  Hom.ext (SFT.openSub_id U)

lemma openSub_comp (f : A ⟶ B) (g : B ⟶ C) (U : A.X.Opens) (V : B.X.Opens)
    (W : C.X.Opens) (hf hg) :
    f.openSub U V hf ≫ g.openSub V W hg =
      Hom.openSub (f ≫ g) U W (le_trans hf (f.base.hom.preimage_mono hg)) :=
  Hom.ext (SFT.openSub_comp ..)

lemma Hom.isPullback_openSub (f : A ⟶ B) (V : B.X.Opens) :
    IsPullback (f.openSub _ V le_rfl).base.hom (A.openImm _).base.hom
      (B.openImm V).base.hom f.base.hom :=
  f.base.isPullback_openSub V

@[reassoc]
lemma Hom.openSub_incl (f : A ⟶ B) (U : A.X.Opens) {V V' : B.X.Opens}
    (h) (hv : V ≤ V') :
    f.openSub U V h ≫ B.openIncl hv =
      f.openSub U V' (le_trans h (f.base.hom.preimage_mono hv)) := by
  rw [← cancel_mono (B.openImm V')]
  simp

@[reassoc]
lemma Hom.incl_openSub (f : A ⟶ B) {U U' : A.X.Opens} (V : B.X.Opens)
    (hu : U ≤ U') (h) :
    A.openIncl hu ≫ f.openSub U' V h = f.openSub U V (hu.trans h) := by
  rw [← cancel_mono (B.openImm V)]
  simp

end

/-- Projective space with coordinates indexed by ι. -/
@[implicit_reducible] def pSpace (k : Type) [Field k] (ι : Type) [Finite ι] : SmFT k where
  toSFT := PSpace.rel ι (Sp k)
  smooth := inferInstanceAs (Smooth (Limits.prod.fst : Sp k ⨯ PSpace ι ⟶ Sp k))

@[simp] lemma pSpace_toSFT (k : Type) [Field k] (ι : Type) [Finite ι] :
    (pSpace k ι).toSFT = PSpace.rel ι (Sp k) := rfl

/-- The projective line. -/
abbrev pOne (k : Type) [Field k] := pSpace k (Fin 2)

instance (ι : Type) [Finite ι] : IsProper (pSpace k ι).π :=
  inferInstanceAs (IsProper (PSpace.rel ι (Sp k)).π)

instance (ι : Type) [Finite ι] : IsProjective (pSpace k ι).π :=
  inferInstanceAs (IsProjective (PSpace.rel ι (Sp k)).π)

variable {ι : Type} [Finite ι] {L : Type} [Field L]

def pLift (A : SmFT k) (f : A.X ⟶ PSpace ι) : A ⟶ pSpace k ι :=
  ⟨PSpace.relLift A.toSFT f⟩

@[simp] lemma pLift_base (A : SmFT k) (f : A.X ⟶ PSpace ι) :
    (A.pLift f).base = PSpace.relLift A.toSFT f := rfl

lemma pSpace_ext {f g : A ⟶ pSpace k ι}
    (h : f.base.hom ≫ PSpace.relSnd ι (Sp k) = g.base.hom ≫ PSpace.relSnd ι (Sp k)) :
    f = g :=
  Hom.ext (PSpace.rel_ext h)

def pSpaceBaseChangeIso (ι : Type) [Finite ι] (u : Sp L ⟶ Sp k) :
    (pSpace k ι).baseChange u ≅ pSpace L ι :=
  isoMk (PSpace.relBaseChangeIso ι u)

@[simp] lemma pSpaceBaseChangeIso_hom_base (ι : Type) [Finite ι] (u : Sp L ⟶ Sp k) :
    (pSpaceBaseChangeIso ι u).hom.base = (PSpace.relBaseChangeIso ι u).hom := rfl

@[simp] lemma pSpaceBaseChangeIso_inv_base (ι : Type) [Finite ι] (u : Sp L ⟶ Sp k) :
    (pSpaceBaseChangeIso ι u).inv.base = (PSpace.relBaseChangeIso ι u).inv := rfl

end OAI.NumberTheory.Transcendence.SmFT
