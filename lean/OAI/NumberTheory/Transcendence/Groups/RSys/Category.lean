module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
public import OAI.NumberTheory.Transcendence.Groups.RSys.Strict

/-!
# Categories of comparison systems

We work with the full subcategory defined by a predicate `p` on systems. This
file gives the basic category structure. In later files we will consider in
particular the case that `p` is tensor closed.

* `p.Obj`: bundled system satisfying `p`.
* Morphisms `X ⟶ Y` bundled too (`val` is a matrix, `property` says `IsHom`).

When writing expressions like `(𝟙 X : X ⟶ X).val`, the type ascription
can be useful for elaborating field notation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Matrix CategoryTheory
open Function (Bijective Injective Surjective)

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (p : Pred K I)

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Constructor with explicit predicate. -/
abbrev obj (X : RSys K I n) (h : p X) : p.Obj :=
  ⟨X, h⟩

variable {p}

/-- Morphism. -/
structure Hom (X Y : p.Obj) where
  val : Matrix Y.idx X.idx ℂ
  property : X.sys.IsHom Y.sys val

variable {X Y Z : p.Obj}

lemma Hom.ext' {f g : Hom X Y} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  congr

instance : Category p.Obj where
  Hom := Hom
  id X := ⟨1, X.sys.isHom_id⟩
  comp f g := ⟨g.val * f.val, g.property.comp f.property⟩
  id_comp f := Hom.ext' (Matrix.mul_one f.val)
  comp_id f := Hom.ext' (Matrix.one_mul f.val)
  assoc f g h := Hom.ext' (Matrix.mul_assoc h.val g.val f.val).symm

@[ext]
lemma Hom.ext {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Hom.ext' h

@[simp]
lemma id_val (X : p.Obj) : (𝟙 X : X ⟶ X).val = 1 := rfl

@[simp]
lemma comp_val (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = g.val * f.val := rfl

/-- Unfold the morphism space. -/
def homEquiv (X Y : p.Obj) : (X ⟶ Y) ≃ X.sys.homSpace Y.sys where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.val, f.property⟩

instance : Preadditive p.Obj where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Matrix.mul_add h.val f.val g.val)
  comp_add _ _ _ f g h := Hom.ext (Matrix.add_mul g.val h.val f.val)

def homAddEquiv (X Y : p.Obj) : (X ⟶ Y) ≃+ X.sys.homSpace Y.sys :=
  ⟨homEquiv X Y, fun _ _ => rfl⟩

instance : Linear ℚ p.Obj where
  homModule X Y := (homAddEquiv X Y).module ℚ
  smul_comp _ _ _ q f g := Hom.ext (Matrix.mul_smul g.val q f.val)
  comp_smul _ _ _ f q g := Hom.ext (Matrix.smul_mul q g.val f.val)

@[simp]
lemma zero_val : (0 : X ⟶ Y).val = 0 := rfl

@[simp]
lemma add_val (f g : X ⟶ Y) : (f + g).val = f.val + g.val := rfl

@[simp]
lemma neg_val (f : X ⟶ Y) : (-f).val = -f.val := rfl

@[simp]
lemma sub_val (f g : X ⟶ Y) : (f - g).val = f.val - g.val := rfl

@[simp]
lemma smul_val (q : ℚ) (f : X ⟶ Y) : (q • f).val = q • f.val := rfl

@[simp]
lemma nsmul_val (n : ℕ) (f : X ⟶ Y) : (n • f).val = n • f.val := rfl

@[simp]
lemma zsmul_val (n : ℤ) (f : X ⟶ Y) : (n • f).val = n • f.val := rfl

/-- Linear identification with `RSys.homSpace`. -/
def homLinearEquiv (X Y : p.Obj) : (X ⟶ Y) ≃ₗ[ℚ] X.sys.homSpace Y.sys :=
  (homAddEquiv X Y).linearEquiv ℚ

@[simp]
lemma homLinearEquiv_val (f : X ⟶ Y) : (homLinearEquiv X Y f).val = f.val := rfl

@[simp]
lemma homLinearEquiv_symm_val (f : X.sys.homSpace Y.sys) :
    ((homLinearEquiv X Y).symm f).val = f.val := rfl

/-- Linear map forgetting to the matrix. -/
def valLinear (X Y : p.Obj) : (X ⟶ Y) →ₗ[ℚ] Matrix Y.idx X.idx ℂ :=
  (X.sys.homSpace Y.sys).subtype.comp (homLinearEquiv X Y).toLinearMap

@[simp]
lemma valLinear_apply (f : X ⟶ Y) : valLinear X Y f = f.val := rfl

@[simp]
lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (valLinear X Y) f s

lemma val_inj {f g : X ⟶ Y} : f.val = g.val ↔ f = g :=
  ⟨Hom.ext, congrArg _⟩

/-! ## Isomorphisms -/

lemma mono_of_injective (f : X ⟶ Y) (h : Injective f.val.mulVec) : Mono f :=
  ⟨fun _ _ e => Hom.ext (mat_cancel_left h (congrArg Hom.val e))⟩

lemma epi_of_surjective (f : X ⟶ Y) (h : Surjective f.val.mulVec) : Epi f :=
  ⟨fun _ _ e => Hom.ext (mat_cancel_right h (congrArg Hom.val e))⟩

lemma isIso_iff (f : X ⟶ Y) : IsIso f ↔ Bijective f.val.mulVec := by
  constructor
  · rintro ⟨g, hg, hg'⟩
    exact ⟨minj_of_leftInverse (congrArg Hom.val hg), msurj_of_rightInverse (congrArg Hom.val hg')⟩
  · intro h
    obtain ⟨g, hg, hl, hr⟩ := f.property.exists_inverse h
    exact ⟨⟨⟨g, hg⟩, Hom.ext hl, Hom.ext hr⟩⟩

lemma isomorphic_iff : X.sys.Isomorphic Y.sys ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨f, hf, h⟩
    let g : X ⟶ Y := ⟨f, hf⟩
    have : IsIso g := (isIso_iff g).mpr h
    exact ⟨asIso g⟩
  · rintro ⟨e⟩
    exact ⟨_, e.hom.property, (isIso_iff _).mp inferInstance⟩

/-! ## Inclusion -/

variable {q r : Pred K I}

/-- Inclusion of a full subcategory. -/
@[implicit_reducible]
def inclusion (h : p ≤ q) : p.Obj ⥤ q.Obj where
  obj X := ⟨X.sys, h _ _ _ _ X.prop⟩
  map f := ⟨f.val, f.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma inclusion_obj (h : p ≤ q) (X : p.Obj) :
    (inclusion h).obj X = ⟨X.sys, h _ _ _ _ X.prop⟩ := rfl

@[simp]
lemma inclusion_obj_idx (h : p ≤ q) (X : p.Obj) :
    ((inclusion h).obj X).idx = X.idx := rfl

@[simp]
lemma inclusion_obj_sys (h : p ≤ q) (X : p.Obj) :
    ((inclusion h).obj X).sys = X.sys := rfl

@[simp]
lemma inclusion_map_val (h : p ≤ q) (f : X ⟶ Y) :
    ((inclusion h).map f).val = f.val := rfl

instance (h : p ≤ q) : (inclusion h).Additive where
  map_add := rfl

/-- The inclusion is fully faithful. -/
def fullyFaithfulInclusion (h : p ≤ q) : (inclusion h).FullyFaithful where
  preimage f := ⟨f.val, f.property⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance (h : p ≤ q) : (inclusion h).Full := (fullyFaithfulInclusion h).full
instance (h : p ≤ q) : (inclusion h).Faithful := (fullyFaithfulInclusion h).faithful

lemma inclusion_id (h : p ≤ p) : inclusion h = 𝟭 _ := rfl

lemma inclusion_comp (h : p ≤ q) (h' : q ≤ r) :
    inclusion h ⋙ inclusion h' = inclusion (h.trans h') := rfl

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
