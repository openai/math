module

public import OAI.NumberTheory.Transcendence.Deep.LDR.PA
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx
public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Log.Forms

/-!
# De Rham functor for pre-log algebras

Over a base ring B (with trivial prelog).

* `P.diff`: `Diff` for P; `PA.allows`: functoriality.
* `P.Omega`: module of 1-forms.
* `P.Form i`: i-forms.
* `Ω L B`: Cx-valued functor, de Rham complex stupid-truncated to
  degrees < L. `ΩMap L` for changes of base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.LDR

open CategoryTheory Function

variable {B C : Type} [CommRing B] [CommRing C]
variable {P Q R : PA B}

namespace PA

abbrev diff (P : PA B) : Diff P.log :=
  .over _ P.base

abbrev Omega (P : PA B) := P.diff.Omega

abbrev Form (P : PA B) := P.diff.cdga.Piece

abbrev omegaCx (P : PA B) (L : ℕ) :=
  (P.diff.cdga.cx.cut L).quot

@[simp] lemma dx_base (P : PA B) (x : B) :
    P.diff.dx (P.base x) = 0 := Diff.over_dx ..

lemma allows (f : P ⟶ Q) : P.diff.Allows Q.diff f.log :=
  Diff.allows_over (fun x => by rw [Hom.base f, dx_base])

lemma allowsOver (i : B →+* C) {T : PA C} (f : P ⟶ (res i).obj T) :
    P.diff.Allows T.diff f.log :=
  Diff.allows_over (fun x => by rw [Hom.base f]; exact T.dx_base _)

/-- Map on forms. -/
def Hom.form (f : P ⟶ Q) (n : ℤ) : P.Form n →+ Q.Form n :=
  ((allows f).pieceMap n).toAddMonoidHom

def formOver (i : B →+* C) {T : PA C} (f : P ⟶ (res i).obj T) (n : ℤ) :
    P.Form n →+ T.Form n :=
  ((allowsOver i f).pieceMap n).toAddMonoidHom

@[simp] lemma form_id (n : ℤ) (x : P.Form n) :
    Hom.form (𝟙 P : P ⟶ P) n x = x :=
  GA.Piece.ext (congrArg (fun g => g.f x) (Diff.Allows.map_id (D := P.diff)))

@[simp] lemma form_comp (f : P ⟶ Q) (g : Q ⟶ R) (n : ℤ) (x : P.Form n) :
    Hom.form (f ≫ g) n x = Hom.form g n (Hom.form f n x) :=
  GA.Piece.ext (congrArg (fun k => k.f x) (Diff.Allows.map_comp (allows g) (allows f)))

@[simp] lemma form_smul (f : P ⟶ Q) (n : ℤ) (a : P.A) (x : P.Form n) :
    Hom.form f n (a • x) = f.ring a • Hom.form f n x :=
  ((allows f).pieceMap n).map_smulₛₗ _ _

lemma form_eq (f : P ⟶ Q) (n : ℤ) (x : P.Form n) :
    Hom.form f n x = (allows f).pieceMap n x := rfl

@[simp] lemma formOver_smul (i : B →+* C) {T : PA C} (f : P ⟶ (res i).obj T)
    (n : ℤ) (a : P.A) (x : P.Form n) :
    formOver i f n (a • x) =
      (f.ring a : T.A) • formOver i f n x :=
  ((allowsOver i f).pieceMap n).map_smulₛₗ _ _

lemma formOver_pre (i : B →+* C) {T : PA C} (f : P ⟶ Q) (g : Q ⟶ (res i).obj T)
    (n : ℤ) (x : P.Form n) :
    formOver i (f ≫ g) n x = formOver i g n (Hom.form f n x) :=
  GA.Piece.ext (congrArg (fun k => k.f x) (Diff.Allows.map_comp (allowsOver i g) (allows f)))

lemma formOver_post (i : B →+* C) {T S : PA C} (f : P ⟶ (res i).obj T) (g : T ⟶ S)
    (n : ℤ) (x : P.Form n) :
    formOver i (f ≫ (res i).map g) n x = Hom.form g n (formOver i f n x) :=
  GA.Piece.ext (congrArg (fun k => k.f x) (Diff.Allows.map_comp (allows g) (allowsOver i f)))

lemma form_congr {f g : P ⟶ Q} (h : f = g) (n : ℤ) (x : P.Form n) :
    Hom.form f n x = Hom.form g n x := by cases h; rfl

lemma form_bijective (e : P ≅ Q) (n : ℤ) : Bijective (Hom.form e.hom n) :=
  have l : LeftInverse (Hom.form e.inv n) (Hom.form e.hom n) :=
    fun _ => by rw [← form_comp, e.hom_inv_id, form_id]
  have r : RightInverse (Hom.form e.inv n) (Hom.form e.hom n) :=
    fun _ => by rw [← form_comp, e.inv_hom_id, form_id]
  ⟨l.injective, r.surjective⟩

@[simp] lemma form_base (f : P ⟶ Q) (x : P.A) :
    Hom.form f 0 (P.diff.base x) = Q.diff.base (f.ring x) :=
  (allows f).pieceMap_base x

lemma form_gen (f : P ⟶ Q) (x : P.Omega) :
    Hom.form f 1 (P.diff.gen x) = Q.diff.gen ((allows f).omegaMap x) :=
  (allows f).pieceMap_gen x

lemma formOver_base (i : B →+* C) {T : PA C} (f : P ⟶ (res i).obj T) (x : P.A) :
    formOver i f 0 (P.diff.base x) = T.diff.base (f.ring x) :=
  (allowsOver i f).pieceMap_base x

lemma omegaMap_id (x : P.Omega) : (allows (𝟙 P)).omegaMap x = x := by
  apply P.diff.gen.injective
  rw [← form_gen, form_id]

lemma omegaMap_comp (f : P ⟶ Q) (g : Q ⟶ R) (x : P.Omega) :
    (allows (f ≫ g)).omegaMap x = (allows g).omegaMap ((allows f).omegaMap x) := by
  apply R.diff.gen.injective
  rw [← form_gen, form_comp, form_gen, form_gen]

lemma subsingleton_form (P : PA B) (i : ℤ) (hi : i < 0) :
    Subsingleton (P.Form i) :=
  have z (x : P.Form i) : x.val = 0 := by
    have h := x.property
    rw [P.diff.cdga_nonneg i hi] at h
    exact h
  ⟨fun x y => GA.Piece.ext ((z x).trans (z y).symm)⟩

end PA

/-- Truncated de Rham functor. -/
@[implicit_reducible] def Ω (L : ℕ) (B : Type) [CommRing B] : PA B ⥤ Cx where
  obj P := P.omegaCx L
  map f := (PA.allows f).map.cx.mapQuot (Cx.cut.mapsTo _ _)
  map_id P := by
    have h : (PA.allows (𝟙 P)).map = .id _ := Diff.Allows.map_id
    rw [h, CDGA.Hom.id_cx, Cx.Hom.mapQuot_id]
    rfl
  map_comp f g := by
    have h : (PA.allows (f ≫ g)).map = (PA.allows g).map.comp (PA.allows f).map :=
      Diff.Allows.map_comp _ _
    rw [h, CDGA.Hom.comp_cx]
    exact (Cx.Hom.mapQuot_comp _ _).symm

variable {L : ℕ}

lemma Ω_isLE (L) (P : PA B) : ((Ω L B).obj P).IsLE ((L : ℤ) - 1) :=
  Cx.cut.quot_isLE

namespace PA

/-- Projection from forms into the truncated complex. -/
def π (P : PA B) (L : ℕ) (i : ℤ) : P.Form i →+ ((Ω L B).obj P).E i :=
  (P.diff.cdga.cx.cut L).π.f i

lemma π_surjective (P : PA B) (L : ℕ) (i : ℤ) : Surjective (P.π L i) :=
  (P.diff.cdga.cx.cut L).π_surjective

lemma π_bijective (P : PA B) {i : ℤ} (hi : i < L) : Bijective (P.π L i) :=
  Cx.cut.π_bijective hi

end PA

lemma Ω_isGE (L) (P : PA B) : ((Ω L B).obj P).IsGE 0 := by
  intro i hi
  have := P.subsingleton_form i hi
  exact (P.π_surjective L i).subsingleton

@[simp] lemma Ω_π (L) (f : P ⟶ Q) (i : ℤ) (x : P.Form i) :
    ((Ω L B).map f).f i (P.π L i x) = Q.π L i (PA.Hom.form f i x) := rfl

/-- Base-changing component. -/
def ΩOver (L) (i : B →+* C) {T : PA C} (f : P ⟶ (PA.res i).obj T) :
    (Ω L B).obj P ⟶ (Ω L C).obj T :=
  (PA.allowsOver i f).map.cx.mapQuot (Cx.cut.mapsTo _ _)

@[simp] lemma ΩOver_π (L) (i : B →+* C) {T : PA C} (f : P ⟶ (PA.res i).obj T)
    (n : ℤ) (x : P.Form n) :
    (ΩOver L i f).f n (P.π L n x) = T.π L n (PA.formOver i f n x) := rfl

lemma ΩOver_pre (L) (i : B →+* C) {T : PA C} (f : P ⟶ Q) (g : Q ⟶ (PA.res i).obj T) :
    ΩOver L i (f ≫ g) = (Ω L B).map f ≫ ΩOver L i g := by
  refine Cx.Hom.ext fun n x => ?_
  obtain ⟨y, rfl⟩ := P.π_surjective L n x
  simp [PA.formOver_pre]

lemma ΩOver_post (L) (i : B →+* C) {T S : PA C} (f : P ⟶ (PA.res i).obj T) (g : T ⟶ S) :
    ΩOver L i (f ≫ (PA.res i).map g) = ΩOver L i f ≫ (Ω L C).map g := by
  refine Cx.Hom.ext fun n x => ?_
  obtain ⟨y, rfl⟩ := P.π_surjective L n x
  simp [PA.formOver_post]

def ΩMap (L) (i : B →+* C) : PA.res i ⋙ Ω L B ⟶ Ω L C where
  app T := ΩOver L i (𝟙 ((PA.res i).obj T))
  naturality T S g := by
    change (Ω L B).map ((PA.res i).map g) ≫ ΩOver L i (𝟙 _) =
      ΩOver L i (𝟙 _) ≫ (Ω L C).map g
    rw [← ΩOver_pre, ← ΩOver_post, Category.comp_id, Category.id_comp]

lemma ΩOver_eq (L) (i : B →+* C) {T : PA C} (f : P ⟶ (PA.res i).obj T) :
    ΩOver L i f = (Ω L B).map f ≫ (ΩMap L i).app T := by
  change _ = _ ≫ ΩOver L i (𝟙 _)
  rw [← ΩOver_pre, Category.comp_id]

/-- Forms in a single degree. -/
@[implicit_reducible] def formFunctor (n : ℤ) (B : Type) [CommRing B] :
    PA B ⥤ AddCommGrpCat where
  obj P := AddCommGrpCat.of (P.Form n)
  map f := AddCommGrpCat.ofHom (PA.Hom.form f n)
  map_id _ := AddCommGrpCat.ext fun _ => PA.form_id ..
  map_comp _ _ := AddCommGrpCat.ext fun _ => PA.form_comp ..

end OAI.NumberTheory.Transcendence.Deep.LDR
