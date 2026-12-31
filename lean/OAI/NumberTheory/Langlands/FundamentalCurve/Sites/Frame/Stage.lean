module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextPair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentationSite

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


open Context
variable {k Z : Type} [CommRing k] [Group Z]

namespace Frame
variable (F : Frame k Z) {X Y : F.site.Test}
variable {c d e : Context Z}

/-- Tube on two labels of a test. -/
def contactIdeal (X : F.site.Test) (i j : Label (F.idx X)) : Ideal X.base.unop :=
  F.tube.on (F.evalObj X (pair i j))

def Contact (X : F.site.Test) (i j : Label (F.idx X)) : Prop :=
  F.contactIdeal X i j = ⊥

theorem contactIdeal_pull (f : X ⟶ Y) (i j : Label (F.idx Y)) :
    F.contactIdeal X ((F.subst f).pull i) ((F.subst f).pull j) =
      (F.contactIdeal Y i j).map (coeff (baseMap f)) :=
  (F.evalObj_map F.tube f (comp_pair _ _ _)).symm

theorem contact_pull (f : X ⟶ Y) {i j} (h : F.Contact Y i j) :
    F.Contact X ((F.subst f).pull i) ((F.subst f).pull j) := by
  unfold Contact at *
  rw [contactIdeal_pull, h, Ideal.map_bot]

/-- Tube equivalence on labels. We use the generated equivalence (also forcing
translation stability), so curve constructions do not need hypotheses. Under `TubeLaw`
no closure is necessary and this is just `Contact`. -/
def Rel (X : F.site.Test) : Label (F.idx X) → Label (F.idx X) → Prop :=
  Relation.EqvGen (fun i j => ∃ z : Z, F.Contact X (z • i) (z • j))

theorem rel_equiv (X : F.site.Test) : Equivalence (F.Rel X) :=
  Relation.EqvGen.is_equivalence _

theorem rel_of_contact {i j} (h : F.Contact X i j) : F.Rel X i j :=
  .rel _ _ ⟨1, by simpa⟩

theorem rel_smul (z : Z) {i j} (h : F.Rel X i j) : F.Rel X (z • i) (z • j) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨a, h⟩ := h
    exact .rel _ _ ⟨a * z⁻¹, by simpa [mul_smul]⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

theorem rel_pull (f : X ⟶ Y) {i j} (h : F.Rel Y i j) :
    F.Rel X ((F.subst f).pull i) ((F.subst f).pull j) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨z, h⟩ := h
    exact .rel _ _ ⟨z, by simpa using F.contact_pull f h⟩
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

/-- Tube vanishing directly gives the equivalence. -/
class TubeLaw : Prop where
  equiv (X : F.site.Test) : Equivalence (F.Contact X)
  smul {X : F.site.Test} (z : Z) {i j} (h : F.Contact X i j) :
    F.Contact X (z • i) (z • j)

theorem rel_iff [F.TubeLaw] {i j} : F.Rel X i j ↔ F.Contact X i j := by
  refine ⟨fun h => ?_, F.rel_of_contact⟩
  induction h with
  | rel _ _ h =>
    obtain ⟨z, h⟩ := h
    simpa using TubeLaw.smul z⁻¹ h
  | refl => exact (TubeLaw.equiv X).refl _
  | symm _ _ _ h => exact (TubeLaw.equiv X).symm h
  | trans _ _ _ _ _ h h' => exact (TubeLaw.equiv X).trans h h'

/-- Relation on labels for the stage presentation. False is the unseparated space
(Y-stage) and true the curve space. -/
def Agree (sep : Bool) (X : F.site.Test) (s t : F.idx X ⟶ c) : Prop :=
  match sep with
  | false => s = t
  | true => ∀ i, F.Rel X (s.label i) (t.label i)

variable {sep : Bool} {s t : F.idx X ⟶ c}

theorem agree_false : F.Agree false X s t ↔ s = t := .rfl

theorem agree_true :
    F.Agree true X s t ↔ ∀ i, F.Rel X (s.label i) (t.label i) := .rfl

theorem agree_equiv (sep : Bool) (X : F.site.Test) :
    Equivalence (F.Agree (c := c) sep X) := by
  cases sep with
  | false => exact ⟨Eq.refl, Eq.symm, Eq.trans⟩
  | true =>
    exact ⟨fun _ _ => (F.rel_equiv X).refl _,
      fun h i => (F.rel_equiv X).symm (h i),
      fun h h' i => (F.rel_equiv X).trans (h i) (h' i)⟩

theorem agree_refl (sep : Bool) (s : F.idx X ⟶ c) :
    F.Agree sep X s s := (F.agree_equiv sep X).refl s

theorem agree_pull (f : X ⟶ Y) {s t : F.idx Y ⟶ c} (h : F.Agree sep Y s t) :
    F.Agree sep X (F.subst f ≫ s) (F.subst f ≫ t) := by
  cases sep with
  | false => rw [agree_false] at *; rw [h]
  | true => exact fun i => F.rel_pull f (h i)

theorem agree_comp (h : F.Agree sep X s t) (u : c ⟶ d) :
    F.Agree sep X (s ≫ u) (t ≫ u) := by
  cases sep with
  | false => rw [agree_false] at *; rw [h]
  | true => exact fun i => F.rel_smul (u.label i).z (h (u.label i).leg)

/-- Presentation of a Y- or curve space. -/
abbrev space (sep : Bool) (c : Context Z) : Presentation F.site where
  val X := ULift (F.idx X ⟶ c)
  map f s := .up (F.subst f ≫ s.down)
  map_id s := by simp
  map_comp f g s := by simp
  rel X s t := F.Agree sep X s.down t.down
  equiv X := ⟨fun s => F.agree_refl sep s.down,
    (F.agree_equiv sep X).symm, (F.agree_equiv sep X).trans⟩
  stable f := F.agree_pull f

/-- Site at a stage. -/
abbrev stage (sep : Bool) (c : Context Z) := (F.space sep c).site

/-- Site of the n-th power of the curve. -/
abbrev pow (n : ℕ) := F.stage true (free Z n)

/-- Point of a stage. -/
abbrev point (sep : Bool) (X : F.site.Test) (s : F.idx X ⟶ c) :
    (F.stage sep c).Test :=
  (F.space sep c).test X (.up s)

/-- Stage projection. -/
abbrev proj (sep : Bool) (c : Context Z) : DisplayMap (F.stage sep c) F.site :=
  (F.space sep c).proj

/-- Underlying test of a point. -/
abbrev under (A : (F.stage sep c).Test) : F.site.Test := (F.proj sep c).obj A

/-- Stage label. -/
abbrev label (A : (F.stage sep c).Test) : F.idx (F.under A) ⟶ c :=
  ((F.space sep c).label A).down

@[simp] theorem under_point (sep : Bool) (X : F.site.Test) (s : F.idx X ⟶ c) :
    F.under (F.point sep X s) = X := rfl

@[simp] theorem label_point (sep : Bool) (X : F.site.Test) (s : F.idx X ⟶ c) :
    F.label (F.point sep X s) = s := rfl

variable {A B C : (F.stage sep c).Test}

/-- Underlying arrow. -/
abbrev forget (f : A ⟶ B) : F.under A ⟶ F.under B := (F.proj sep c).map f

theorem agrees (f : A ⟶ B) :
    F.Agree sep (F.under A) (F.label A) (F.subst (F.forget f) ≫ F.label B) :=
  (F.space sep c).proj_matches f

theorem stage_ext {f g : A ⟶ B} (h : F.forget f = F.forget g) : f = g :=
  (F.space sep c).hom_ext h

@[simp] theorem forget_id (A : (F.stage sep c).Test) : F.forget (𝟙 A) = 𝟙 _ := rfl

@[simp] theorem forget_comp (f : A ⟶ B) (g : B ⟶ C) :
    F.forget (f ≫ g) = F.forget f ≫ F.forget g := rfl

@[simp] theorem baseMap_forget (f : A ⟶ B) : baseMap (F.forget f) = baseMap f := rfl

/-- Arrow constructor. -/
def stageArr (f : F.under A ⟶ F.under B)
    (h : F.Agree sep (F.under A) (F.label A) (F.subst f ≫ F.label B)) : A ⟶ B :=
  (F.space sep c).arr f h

@[simp] theorem forget_stageArr (f : F.under A ⟶ F.under B) (h) :
    F.forget (F.stageArr f h) = f := rfl

theorem agrees_false {A B : (F.stage false c).Test} (f : A ⟶ B) :
    F.subst (F.forget f) ≫ F.label B = F.label A :=
  (F.agree_false.mp (F.agrees f)).symm

/-- Evaluation on the unseparated stage. -/
abbrev eval (c : Context Z) : DisplayMap (F.stage false c) (F.P.obj c) where
  data A := (F.evalObj (F.under A) (F.label A)).data
  map' f := F.evalMap _ (F.agrees_false f)
  map_id' A := F.evalMap_id (F.label A)
  map_comp' f g := F.evalMap_comp _ _ (F.agrees_false f) (F.agrees_false g)
  base_map' f := F.baseMap_evalMap _ (F.agrees_false f)

theorem eval_obj (A : (F.stage false c).Test) :
    (F.eval c).obj A = F.evalObj (F.under A) (F.label A) := rfl

theorem eval_map {A B : (F.stage false c).Test} (f : A ⟶ B) :
    (F.eval c).map f = F.evalMap _ (F.agrees_false f) := rfl

/-- Forget separation data by passing from Y to curve space. -/
abbrev quotHom (c : Context Z) : (F.space false c).Hom (F.space true c) where
  app _ s := s
  resp {X Y} f s t h := by
    change s.down = F.subst f ≫ t.down at h
    change F.Agree true X s.down (F.subst f ≫ t.down)
    rw [h]
    exact F.agree_refl true _

/-- Site map from Y to curve stage. -/
abbrev quot (c : Context Z) : DisplayMap (F.stage false c) (F.stage true c) :=
  (F.quotHom c).siteMap

/-- Substitution on stage presentations. -/
abbrev subHom (sep : Bool) (u : c ⟶ d) : (F.space sep c).Hom (F.space sep d) where
  app _ s := .up (s.down ≫ u)
  resp {X Y} f s t h := by
    change F.Agree sep X (s.down ≫ u) (F.subst f ≫ t.down ≫ u)
    rw [← Category.assoc]
    exact F.agree_comp h u

/-- Substitution on stages. -/
abbrev sub (sep : Bool) (u : c ⟶ d) : DisplayMap (F.stage sep c) (F.stage sep d) :=
  (F.subHom sep u).siteMap

@[simp] theorem under_quot (A : (F.stage false c).Test) :
    F.under ((F.quot c).obj A) = F.under A := rfl

@[simp] theorem label_quot (A : (F.stage false c).Test) :
    F.label ((F.quot c).obj A) = F.label A := rfl

@[simp] theorem forget_quot {A B : (F.stage false c).Test} (f : A ⟶ B) :
    F.forget ((F.quot c).map f) = F.forget f := rfl

@[simp] theorem quot_point (X : F.site.Test) (s : F.idx X ⟶ c) :
    (F.quot c).obj (F.point false X s) = F.point true X s := rfl

@[simp] theorem under_sub (u : c ⟶ d) (A : (F.stage sep c).Test) :
    F.under ((F.sub sep u).obj A) = F.under A := rfl

@[simp] theorem label_sub (u : c ⟶ d) (A : (F.stage sep c).Test) :
    F.label ((F.sub sep u).obj A) = F.label A ≫ u := rfl

@[simp] theorem forget_sub (u : c ⟶ d) (f : A ⟶ B) :
    F.forget ((F.sub sep u).map f) = F.forget f := rfl

@[simp] theorem sub_point (sep : Bool) (u : c ⟶ d) (X : F.site.Test) (s : F.idx X ⟶ c) :
    (F.sub sep u).obj (F.point sep X s) = F.point sep X (s ≫ u) := rfl

theorem quot_sub (u : c ⟶ d) :
    (F.quot c).comp (F.sub true u) = (F.sub false u).comp (F.quot d) := rfl

theorem subHom_id (sep : Bool) (c : Context Z) :
    F.subHom sep (𝟙 c) = Presentation.Hom.id _ :=
  Presentation.Hom.ext (fun _ x => congrArg ULift.up (Category.comp_id x.down))

theorem subHom_comp (sep : Bool) (u : c ⟶ d) (v : d ⟶ e) :
    F.subHom sep (u ≫ v) = (F.subHom sep u).comp (F.subHom sep v) :=
  Presentation.Hom.ext (fun _ x => congrArg ULift.up (Category.assoc x.down u v).symm)

theorem sub_id (sep : Bool) (c : Context Z) :
    F.sub sep (𝟙 c) = DisplayMap.id _ :=
  congrArg Presentation.Hom.siteMap (F.subHom_id sep c)

theorem sub_comp (sep : Bool) (u : c ⟶ d) (v : d ⟶ e) :
    F.sub sep (u ≫ v) = (F.sub sep u).comp (F.sub sep v) :=
  congrArg Presentation.Hom.siteMap (F.subHom_comp sep u v)

end Frame

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
