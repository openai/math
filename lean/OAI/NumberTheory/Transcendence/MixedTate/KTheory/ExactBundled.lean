module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactDiagrams
public import Mathlib.Data.Fintype.Order
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactSituations

/-!
# Category of probed categories

The S construction will be strictly functorial for exact functors and
continuous for directed unions. This file has the bundled categories,
notation for isomorphisms of exact functors, and embeddings
(`Embedding`) and directed unions (`Wide`). Also two functorial
constructions used for strictification: doubling via a span (`Twice`),
and adjoining a zero object (`Adjoin`).
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

/-- Probed category. -/
structure PCat where
  carrier : Type
  [category : SmallCategory carrier]
  [preadditive : Preadditive carrier]
  [probes : Probes carrier]

attribute [instance] PCat.category PCat.preadditive PCat.probes

namespace PCat

instance : CoeSort PCat (Type 0) := ⟨carrier⟩

abbrev of (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : PCat := ⟨C⟩

/-- Bundled exact functor. -/
structure Hom (C D : PCat) where
  F : C ⥤ D
  exact : IsExactFn F

instance : Category PCat where
  Hom := Hom
  id _ := ⟨𝟭 _, .id⟩
  comp f g := ⟨f.F ⋙ g.F, f.exact.comp g.exact⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {C D E A B : PCat}

instance (f : C ⟶ D) : f.F.Additive := f.exact.add

@[simp] lemma id_F : Hom.F (𝟙 C) = 𝟭 C := rfl
@[simp] lemma comp_F (f : C ⟶ D) (g : D ⟶ E) : (f ≫ g).F = f.F ⋙ g.F := rfl

@[ext] lemma hom_ext {f g : C ⟶ D} (h : f.F = g.F) : f = g := by
  cases f; cases g; cases h; rfl

lemma hom_hext {f g : C ⟶ D} (h : ∀ x, f.F.obj x = g.F.obj x)
    (k : ∀ (x y : C) (i : x ⟶ y), f.F.map i ≍ g.F.map i) : f = g :=
  hom_ext (Functor.hext h k)

/-- Natural isomorphism of exact functors. -/
structure Cell (C D : PCat) where
  src : C ⟶ D
  tgt : C ⟶ D
  iso : src.F ≅ tgt.F

namespace Cell

lemma hext {u v : Cell C D}
    (l : u.src = v.src) (r : u.tgt = v.tgt)
    (h : ∀ x, u.iso.hom.app x ≍ v.iso.hom.app x) : u = v := by
  cases u; cases v; cases l; cases r
  congr
  ext x
  exact eq_of_heq (h x)

@[simps! src tgt iso_hom_app iso_inv_app]
def pre (u : Cell C D) (f : A ⟶ C) : Cell A D :=
  ⟨f ≫ u.src, f ≫ u.tgt, Functor.isoWhiskerLeft f.F u.iso⟩

@[simps! src tgt iso_hom_app iso_inv_app]
def post (u : Cell C D) (f : D ⟶ E) : Cell C E :=
  ⟨u.src ≫ f, u.tgt ≫ f, Functor.isoWhiskerRight u.iso f.F⟩

@[simp] lemma pre_id (u : Cell C D) : u.pre (𝟙 C) = u := rfl

@[simp] lemma post_id (u : Cell C D) : u.post (𝟙 D) = u := rfl

lemma pre_comp (u : Cell C D) (f : A ⟶ B) (g : B ⟶ C) :
    u.pre (f ≫ g) = (u.pre g).pre f := rfl

lemma post_comp (u : Cell C D) (f : D ⟶ E) (g : E ⟶ A) :
    u.post (f ≫ g) = (u.post f).post g := rfl

lemma pre_post (u : Cell C D) (f : A ⟶ C) (g : D ⟶ E) :
    (u.pre f).post g = (u.post g).pre f := rfl

end Cell

/-- Strict embeddings. Besides full faithful and injective on objects,
reflects SES. -/
structure Embedding (f : C ⟶ D) : Prop where
  full : f.F.Full
  faithful : f.F.Faithful
  inj : Function.Injective f.F.obj
  reflect {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} :
    SES (f.F.map i) (f.F.map p) → SES i p

lemma range_comp_functor {J : Type} [SmallCategory J]
    {X Y : Type} [SmallCategory X] [SmallCategory Y]
    (F : X ⥤ Y) [F.Full] [F.Faithful]
    (G : J ⥤ Y) (h : ∀ j, G.obj j ∈ Set.range F.obj) :
    ∃ G', G' ⋙ F = G := by
  choose x hx using h
  let G' : J ⥤ X := {
    obj := x
    map := fun {i j} g => F.preimage (eqToHom (hx i) ≫ G.map g ≫ eqToHom (hx j).symm)
    map_id := fun _ => F.map_injective (by simp)
    map_comp := fun _ _ => F.map_injective (by simp) }
  exact ⟨G', CategoryTheory.Functor.ext hx (by intros; simp [G'])⟩

namespace Embedding

lemma id : Embedding (𝟙 C) where
  full := show (𝟭 C).Full from inferInstance
  faithful := show (𝟭 C).Faithful from inferInstance
  inj := fun _ _ e => e
  reflect := fun s => s

lemma comp {f : C ⟶ D} {g : D ⟶ E} (h : Embedding f) (k : Embedding g) :
    Embedding (f ≫ g) where
  full := by rw [comp_F]; have := h.full; have := k.full; infer_instance
  faithful := by rw [comp_F]; have := h.faithful; have := k.faithful; infer_instance
  inj := k.inj.comp h.inj
  reflect s := h.reflect (k.reflect s)

lemma of_comp {f : C ⟶ D} {g : D ⟶ E} (k : Embedding g)
    (h : Embedding (f ≫ g)) : Embedding f where
  full := by
    have := k.faithful
    have := h.full
    exact ⟨fun x => by
      obtain ⟨y, hy⟩ := (f ≫ g).F.map_surjective (g.F.map x)
      exact ⟨y, g.F.map_injective hy⟩⟩
  faithful := by
    have := h.faithful
    exact ⟨fun e => (f ≫ g).F.map_injective (congrArg g.F.map e)⟩
  inj := fun _ _ e => h.inj (congrArg g.F.obj e)
  reflect s := h.reflect (g.exact.map s)

lemma range {f : C ⟶ D} (h : Embedding f) (g : A ⟶ D)
    (w : ∀ x, g.F.obj x ∈ Set.range f.F.obj) :
    ∃ g', g' ≫ f = g := by
  have := h.full
  have := h.faithful
  cases g with | mk G hG =>
  obtain ⟨G', rfl⟩ := range_comp_functor f.F G w
  have := hG.add
  refine ⟨⟨G', ⟨⟨?_⟩, fun s => h.reflect (hG.map s)⟩⟩, rfl⟩
  intro _ _ i j
  apply f.F.map_injective
  rw [f.F.map_add]
  exact (G' ⋙ f.F).map_add

end Embedding

variable {I : Type} {X : I → PCat}

/-- Directed union, with literal equality cover (not up to isomorphism). -/
structure Wide (f : ∀ i, X i ⟶ C) : Prop where
  nonempty : Nonempty I
  emb : ∀ i, Embedding (f i)
  dir : Directed (· ≤ ·) (fun i => Set.range (f i).F.obj)
  cover : ∀ x, ∃ i, x ∈ Set.range (f i).F.obj

variable {f : ∀ i, X i ⟶ C}

namespace Wide

lemma factor (h : Wide f) (i j : I) :
    ∃ (k : I) (a : X i ⟶ X k) (b : X j ⟶ X k), a ≫ f k = f i ∧ b ≫ f k = f j := by
  obtain ⟨k, r, s⟩ := h.dir i j
  obtain ⟨a, e⟩ := (h.emb k).range (f i) (fun x => r ⟨x, rfl⟩)
  obtain ⟨b, d⟩ := (h.emb k).range (f j) (fun x => s ⟨x, rfl⟩)
  exact ⟨k, a, b, e, d⟩

lemma cover_finite (h : Wide f) {J : Type*} [Finite J] (x : J → C) :
    ∃ i, ∀ j, x j ∈ Set.range (f i).F.obj := by
  have := h.nonempty
  choose t w using fun j => h.cover (x j)
  obtain ⟨i, l⟩ := h.dir.finite_le t
  exact ⟨i, fun j => l j (w j)⟩

lemma directed (h : Wide f) {α : Type*} [Preorder α] (p : I → α)
    (g : ∀ {i j} (a : X i ⟶ X j), a ≫ f j = f i → p i ≤ p j) :
    Directed (· ≤ ·) p := by
  intro i j
  obtain ⟨k, a, b, e, d⟩ := h.factor i j
  exact ⟨k, g a e, g b d⟩

lemma combine (h : Wide f) (P Q : I → Prop)
    (hp : ∀ {i j} (a : X i ⟶ X j), a ≫ f j = f i → P i → P j)
    (hq : ∀ {i j} (a : X i ⟶ X j), a ≫ f j = f i → Q i → Q j) :
    (∃ i, P i) → (∃ i, Q i) → ∃ i, P i ∧ Q i := by
  rintro ⟨i, p⟩ ⟨j, q⟩
  obtain ⟨k, a, b, e, d⟩ := h.factor i j
  exact ⟨k, hp a e p, hq b d q⟩

lemma map (h : Wide f) (F : PCat ⥤ PCat)
    (e : ∀ i, Embedding (F.map (f i)))
    (w : ∀ x, ∃ i, x ∈ Set.range (F.map (f i)).F.obj) :
    Wide (fun i => F.map (f i)) :=
  ⟨h.nonempty, e, h.directed _ fun _ he => by
    rw [← he, F.map_comp, comp_F]
    rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩, w⟩

end Wide

/-! ## Full subcategories -/

abbrev sub (P : ObjectProperty C) : PCat := of P.FullSubcategory

def incl (P : ObjectProperty C) : sub P ⟶ C := ⟨P.ι, .full_ι P⟩

lemma emb_incl (P : ObjectProperty C) : Embedding (incl P) :=
  ⟨show P.ι.Full from inferInstance, show P.ι.Faithful from inferInstance,
   fun x y e => by cases x; cases y; cases e; rfl,
   fun s => (ses_full_iff ..).mpr s⟩

def lift (P : ObjectProperty D) (g : C ⟶ D) (h : ∀ x, P (g.F.obj x)) :
    C ⟶ sub P := ⟨_, g.exact.lift P h⟩

lemma lift_incl (P : ObjectProperty D) (g : C ⟶ D) (h : ∀ x, P (g.F.obj x)) :
    lift P g h ≫ incl P = g := rfl

def ofLE {P Q : ObjectProperty C} (h : P ≤ Q) : sub P ⟶ sub Q :=
  ⟨_, .ιOfLE h⟩

lemma ofLE_incl {P Q : ObjectProperty C} (h : P ≤ Q) :
    ofLE h ≫ incl Q = incl P := rfl

lemma range_incl (P : ObjectProperty C) (x : C) :
    x ∈ Set.range (incl P).F.obj ↔ P x :=
  ⟨by rintro ⟨y, rfl⟩; exact y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

lemma range_incl_mono {P Q : ObjectProperty C} (h : P ≤ Q) :
    Set.range (incl P).F.obj ≤ Set.range (incl Q).F.obj :=
  fun _ m => (range_incl ..).mpr (h _ ((range_incl ..).mp m))

lemma wide_incl [Nonempty I] (P : I → ObjectProperty C)
    (dir : Directed (· ≤ ·) P) (cover : ∀ x, ∃ i, P i x) :
    Wide (fun i => incl (P i)) :=
  ⟨inferInstance, fun _ => emb_incl _, fun i j =>
    let ⟨k, r, s⟩ := dir i j
    ⟨k, range_incl_mono r, range_incl_mono s⟩, fun x =>
      (cover x).imp (fun _ => (range_incl ..).mpr)⟩


def Cell.lift (u : Cell C D) (P : ObjectProperty D)
    (l : ∀ x, P (u.src.F.obj x)) (r : ∀ x, P (u.tgt.F.obj x)) : Cell C (sub P) where
  src := PCat.lift P u.src l
  tgt := PCat.lift P u.tgt r
  iso :=
    { hom := { app := fun x => ⟨u.iso.hom.app x⟩
               naturality := fun _ _ f => P.ι.map_injective (u.iso.hom.naturality f) }
      inv := { app := fun x => ⟨u.iso.inv.app x⟩
               naturality := fun _ _ f => P.ι.map_injective (u.iso.inv.naturality f) }
      hom_inv_id := by ext x; exact u.iso.hom_inv_id_app x
      inv_hom_id := by ext x; exact u.iso.inv_hom_id_app x }

lemma Cell.lift_incl (u : Cell C D) (P : ObjectProperty D)
    (l : ∀ x, P (u.src.F.obj x)) (r : ∀ x, P (u.tgt.F.obj x)) :
    (u.lift P l r).post (incl P) = u := rfl


/-! ## Doubling -/

/-- Category of witnesses of biproduct doubles. Morphisms are determined
by the maps on the original (single) objects. Forms the left end of a
natural span representing "multiply by two" with no arbitrary biproduct
choices; also works for input categories where not all doubles exist. -/
structure Twice (C : PCat) where
  x : C
  y : C
  b : BiprodData x x y

namespace Twice

instance : SmallCategory (Twice C) :=
  inferInstanceAs (SmallCategory (InducedCategory C (x (C := C))))

instance : Preadditive (Twice C) :=
  inferInstanceAs (Preadditive (InducedCategory C (x (C := C))))

def fst (C : PCat) : Twice C ⥤ C := inducedFunctor x

instance : (fst C).Additive :=
  inferInstanceAs (inducedFunctor x).Additive

instance : (fst C).Full := inferInstanceAs (inducedFunctor x).Full
instance : (fst C).Faithful := inferInstanceAs (inducedFunctor x).Faithful

instance : Probes (Twice C) := inducedProbes (fst C)

lemma ses {s t u : Twice C} (i : s ⟶ t) (p : t ⟶ u) :
    SES i p ↔ SES i.hom p.hom :=
  ⟨fun h => ⟨h.inj, h.surj, h.exact⟩, fun h => ⟨h.inj, h.surj, h.exact⟩⟩

def left (C : PCat) : of (Twice C) ⟶ C :=
  ⟨fst C, ⟨inferInstance, (ses ..).mp⟩⟩

def right (C : PCat) : of (Twice C) ⟶ C :=
  ⟨_, (left C).exact.sum (left C).exact (pointwiseSumData (fst C) (fst C) b)⟩

def sum (C : PCat) : BiprodData (left C).F (left C).F (right C).F :=
  pointwiseSumData (fst C) (fst C) b

lemma equiv_left [HasBinaryBiproducts C] :
    IsExactEquiv (left C).F where
  equiv := by
    change (fst C).IsEquivalence
    have : (fst C).EssSurj :=
      ⟨fun c => ⟨⟨c, _, .std ..⟩, ⟨.refl _⟩⟩⟩
    exact Functor.IsEquivalence.mk
  exact := (left C).exact
  reflect := (ses ..).mpr

def chooseFunctor (C : PCat) [HasBinaryBiproducts C] : C ⥤ Twice C where
  obj c := ⟨c, _, .std ..⟩
  map i := ⟨i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def choose (C : PCat) [HasBinaryBiproducts C] : C ⟶ of (Twice C) :=
  ⟨chooseFunctor C, ⟨⟨rfl⟩, fun h => (ses ..).mpr h⟩⟩

lemma choose_left [HasBinaryBiproducts C] : choose C ≫ left C = 𝟙 C := rfl

lemma choose_right [HasBinaryBiproducts C] :
    (choose C ≫ right C).F = stdSum (𝟭 C) (𝟭 C) := rfl

def push (g : C ⟶ D) : Twice C ⥤ Twice D where
  obj s := ⟨_, _, s.b.push g.F⟩
  map i := ⟨g.F.map i.hom⟩
  map_id _ := (fst D).map_injective (g.F.map_id _)
  map_comp _ _ := (fst D).map_injective (g.F.map_comp _ _)

lemma exact_push (g : C ⟶ D) : IsExactFn (push g) where
  add := ⟨(fst D).map_injective g.F.map_add⟩
  map s := (ses ..).mpr (g.exact.map ((ses ..).mp s))

@[implicit_reducible] def functor : PCat ⥤ PCat where
  obj C := of (Twice C)
  map g := ⟨push g, exact_push g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma map_left (g : C ⟶ D) : functor.map g ≫ left D = left C ≫ g := rfl

lemma map_right (g : C ⟶ D) : functor.map g ≫ right D = right C ≫ g :=
  hom_hext (fun _ => rfl) fun s t i =>
    heq_of_eq (BiprodData.push_map s.b t.b i.hom i.hom g.F)

def cell (u : Cell C D) : Cell (functor.obj C) (functor.obj D) where
  src := functor.map u.src
  tgt := functor.map u.tgt
  iso :=
    { hom :=
        { app := fun s => ⟨u.iso.hom.app s.x⟩
          naturality := fun _ _ i => (fst D).map_injective (u.iso.hom.naturality i.hom) }
      inv :=
        { app := fun s => ⟨u.iso.inv.app s.x⟩
          naturality := fun _ _ i => (fst D).map_injective (u.iso.inv.naturality i.hom) }
      hom_inv_id := by ext s; apply (fst D).map_injective; exact u.iso.hom_inv_id_app s.x
      inv_hom_id := by ext s; apply (fst D).map_injective; exact u.iso.inv_hom_id_app s.x }

lemma cell_pre (u : Cell C D) (g : A ⟶ C) :
    cell (u.pre g) = (cell u).pre (functor.map g) := rfl

lemma cell_post (u : Cell C D) (g : D ⟶ E) :
    cell (u.post g) = (cell u).post (functor.map g) := rfl

lemma cell_left (u : Cell C D) :
    (cell u).post (left D) = u.pre (left C) := rfl

lemma cell_right (u : Cell C D) :
    (cell u).post (right D) = u.pre (right C) := by
  refine Cell.hext (map_right _) (map_right _) (fun s => heq_of_eq ?_)
  let b := s.b.push u.src.F
  let d := s.b.push u.tgt.F
  let a := u.iso.hom.app s.x
  change b.map d a a = u.iso.hom.app s.y
  apply d.ext_to
  · rw [BiprodData.map_fst]
    exact u.iso.hom.naturality s.b.fst
  · rw [BiprodData.map_snd]
    exact u.iso.hom.naturality s.b.snd

lemma embedding {g : C ⟶ D} (h : Embedding g) :
    Embedding (functor.map g) where
  full := by
    have := h.full
    exact ⟨fun i => ⟨⟨g.F.preimage i.hom⟩, (fst D).map_injective (g.F.map_preimage _)⟩⟩
  faithful := by
    have := h.faithful
    exact ⟨fun e => (fst C).map_injective (g.F.map_injective (congrArg (fst D).map e))⟩
  inj := by
    rintro ⟨x, y, b⟩ ⟨x', y', d⟩ e
    obtain rfl : x = x' := h.inj (congrArg Twice.x e)
    obtain rfl : y = y' := h.inj (congrArg Twice.y e)
    congr
    have := h.full
    have := h.faithful
    have : b.push g.F = d.push g.F := eq_of_heq (mk.inj e).2.2
    rw [← b.pull_push g.F, this, d.pull_push g.F]
  reflect s := (ses ..).mpr (h.reflect ((ses ..).mp s))

lemma wide (h : Wide f) : Wide (fun i => functor.map (f i)) := by
  refine h.map _ (fun i => embedding (h.emb i)) ?_
  rintro ⟨x, y, b⟩
  obtain ⟨i, w⟩ := h.cover_finite (fun t : Bool => if t then x else y)
  obtain ⟨x, rfl⟩ : x ∈ Set.range (f i).F.obj := w true
  obtain ⟨y, rfl⟩ : y ∈ Set.range (f i).F.obj := w false
  have := (h.emb i).full
  have := (h.emb i).faithful
  exact ⟨i, ⟨x, y, b.pull (f i).F⟩,
    congrArg (Twice.mk _ _) (b.push_pull (f i).F)⟩

end Twice

/-! ## Adjoining a zero object -/

/-- Allowing an extra, formal zero object. -/
inductive Adjoin (C : PCat)
  | star
  | old (x : C)

namespace Adjoin

def hom : Adjoin C → Adjoin C → AddCommGrpCat.{0}
  | old x, old y => .of (x ⟶ y)
  | _, _ => .of Unit

def id : (x : Adjoin C) → hom x x
  | old x => 𝟙 x
  | _ => 0

def comp : {x y z : Adjoin C} → hom x y → hom y z → hom x z
  | old _, old _, old _, f, g => (show _ ⟶ _ from f) ≫ g
  | _, _, _, _, _ => 0

instance : SmallCategory (Adjoin C) where
  Hom x y := hom x y
  id := id
  comp := comp
  id_comp := by
    rintro (_|x) (_|y) f <;> try rfl
    exact Category.id_comp (show x ⟶ y from f)
  comp_id := by
    rintro (_|x) (_|y) f <;> try rfl
    exact Category.comp_id (show x ⟶ y from f)
  assoc := by
    rintro (_|x) (_|y) (_|z) (_|w) f g h <;> try rfl
    · exact zero_comp ..
    · exact (comp_zero ..).symm
    · exact Category.assoc (show x ⟶ y from f) (show y ⟶ z from g) (show z ⟶ w from h)

instance : Preadditive (Adjoin C) where
  homGroup x y := (hom x y).str
  add_comp := by
    rintro (_|x) (_|y) (_|z) f g h <;> try rfl
    · exact (zero_add (0 : x ⟶ z)).symm
    · exact Preadditive.add_comp x y z f g h
  comp_add := by
    rintro (_|x) (_|y) (_|z) f g h <;> try rfl
    · exact (zero_add (0 : x ⟶ z)).symm
    · exact Preadditive.comp_add x y z f g h

def inc (C : PCat) : C ⥤ Adjoin C where
  obj := old
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (inc C).Additive := ⟨rfl⟩
instance : (inc C).Full := ⟨fun i => ⟨i, rfl⟩⟩
instance : (inc C).Faithful := ⟨fun e => e⟩

lemma zero (C : PCat) : IsZero (star (C := C)) := (IsZero.iff_id_eq_zero _).mpr rfl

instance : HasZeroObject (Adjoin C) := ⟨⟨star, zero C⟩⟩

section

variable {Y : Type*} [Category* Y] [Preadditive Y]
  (F : C ⥤ Y) [F.Additive]

def objects (z : Y) : Adjoin C → Y
  | star => z
  | old x => F.obj x

def homs (z : Y) : {x y : Adjoin C} → (x ⟶ y) → (objects F z x ⟶ objects F z y)
  | old _, old _, i => F.map i
  | _, _, _ => 0

def extend {z : Y} (h : IsZero z) : Adjoin C ⥤ Y where
  obj := objects F z
  map := homs F z
  map_id
    | star => h.eq_of_src ..
    | old x => F.map_id x
  map_comp := by
    rintro (_|x)
    · exact fun _ _ => h.eq_of_src ..
    intro v
    rintro (_|y)
    · exact fun _ _ => h.eq_of_tgt ..
    cases v
    · intro _ _
      exact F.map_zero (X := x) (Y := y) |>.trans (zero_comp ..).symm
    · exact fun i j => F.map_comp i j

instance {z : Y} (h : IsZero z) : (extend F h).Additive := by
  constructor
  rintro (_|x)
  · exact fun {_ _ _} => h.eq_of_src ..
  rintro (_|y) i j
  · exact h.eq_of_tgt ..
  · exact F.map_add (X := x) (Y := y) (f := i) (g := j)

end

lemma pointZero : IsZero (AddCommGrpCat.of Unit) :=
  (IsZero.iff_id_eq_zero _).mpr (by ext)

lemma faithful {x y : Adjoin C} {i j : x ⟶ y}
    (h : ∀ k a, (extend (probe k) pointZero).map i a = (extend (probe k) pointZero).map j a) :
    i = j := by
  cases x
  · exact (zero C).eq_of_src ..
  rename_i x
  cases y
  · exact (zero C).eq_of_tgt ..
  rename_i y
  exact probe_ext (f := show x ⟶ y from i) h

instance : Probes (Adjoin C) where
  Index := Probes.Index C
  probe k := extend (probe k) pointZero
  additive _ := inferInstance
  faithful := faithful
  lift := by
    intro x y z i j mono r
    cases y
    · exact ⟨0, (zero C).eq_of_tgt ..⟩
    cases z
    · exact ⟨0, (zero C).eq_of_src ..⟩
    rename_i y z
    cases x
    · exact ⟨0, faithful fun k a => by
        obtain ⟨_, e⟩ := r k a
        rw [← e, zero_comp, Functor.map_zero]
        rfl⟩
    rename_i x
    exact Probes.lift (show x ⟶ y from i) (show z ⟶ y from j) mono r
  descend := by
    intro x y z i j epi k
    cases x
    · exact ⟨0, (zero C).eq_of_src ..⟩
    cases z
    · exact ⟨0, (zero C).eq_of_tgt ..⟩
    rename_i x z
    cases y
    · exact ⟨0, faithful fun l a => by
        rw [k l a (by rfl), comp_zero, Functor.map_zero]
        rfl⟩
    rename_i y
    exact Probes.descend (show x ⟶ y from i) (show x ⟶ z from j) epi k

lemma ses_old {x y z : C} (i : x ⟶ y) (j : y ⟶ z) :
    SES ((inc C).map i) ((inc C).map j) ↔ SES i j :=
  ⟨fun s => ⟨s.inj, s.surj, s.exact⟩, fun s => ⟨s.inj, s.surj, s.exact⟩⟩

section
variable {T : Type} [SmallCategory T] [Preadditive T] [Probes T]
lemma ses_left {x y z : T} (i : x ⟶ y) (j : y ⟶ z) (h : IsZero x) :
    SES i j ↔ IsIso j :=
  ⟨fun s => s.isIso_snd h, fun _ => .of_zero_left h ..⟩

lemma ses_right {x y z : T} (i : x ⟶ y) (j : y ⟶ z) (h : IsZero z) :
    SES i j ↔ IsIso i :=
  ⟨fun s => s.isIso_fst h, fun _ => .of_zero_right h ..⟩

lemma ses_mid {x y z : T} (i : x ⟶ y) (j : y ⟶ z) (h : IsZero y) :
    SES i j ↔ IsIso i ∧ IsIso j := by
  constructor
  · intro s
    exact ⟨s.isIso_fst (s.surj.isZero h), s.isIso_snd (s.inj.isZero h)⟩
  · rintro ⟨_, _⟩
    exact .of_zero_left (h.of_iso (asIso i)) ..

end

def unit (C : PCat) : C ⟶ of (Adjoin C) :=
  ⟨inc C, ⟨inferInstance, (ses_old ..).mpr⟩⟩

def push (g : C ⟶ D) : Adjoin C ⥤ Adjoin D :=
  extend (g.F ⋙ inc D) (zero D)

instance (g : C ⟶ D) : (push g).Additive := by unfold push; infer_instance


lemma exact_push (g : C ⟶ D) : IsExactFn (push g) where
  add := inferInstance
  map {x y z i j} s := by
    have h : IsZero ((push g).obj star) := zero D
    cases x
    · rw [ses_left _ _ h]
      have := s.isIso_snd (zero C)
      infer_instance
    cases z
    · rw [ses_right _ _ h]
      have := s.isIso_fst (zero C)
      infer_instance
    rename_i x z
    cases y
    · rw [ses_mid _ _ h]
      obtain ⟨_, _⟩ := (ses_mid _ _ (zero C)).mp s
      constructor <;> infer_instance
    rename_i y
    exact (unit D).exact.map (g.exact.map
      ((ses_old (show x ⟶ y from i) (show y ⟶ z from j)).mp s))

@[implicit_reducible] def functor : PCat ⥤ PCat where
  obj C := of (Adjoin C)
  map g := ⟨push g, exact_push g⟩
  map_id _ := hom_hext (by rintro (_|_) <;> rfl) (by rintro (_|_) (_|_) i <;> rfl)
  map_comp _ _ := hom_hext (by rintro (_|_) <;> rfl) (by rintro (_|_) (_|_) i <;> rfl)

lemma unit_map (g : C ⟶ D) : unit C ≫ functor.map g = g ≫ unit D := rfl

lemma unit_equiv [HasZeroObject C] : IsExactEquiv (unit C).F where
  equiv := by
    change (inc C).IsEquivalence
    have : (inc C).EssSurj := by
      constructor
      rintro (_|x)
      · have h := (unit C).exact.map_zero (isZero_zero C)
        exact ⟨_, ⟨h.iso (zero C)⟩⟩
      · exact ⟨x, ⟨.refl _⟩⟩
    exact Functor.IsEquivalence.mk
  exact := (unit C).exact
  reflect := (ses_old ..).mp

lemma all_zero (g : C ⟶ D) (h : ∀ x, IsZero (g.F.obj x)) :
    ∀ x, IsZero ((functor.map g).F.obj x)
  | star => zero D
  | old x => (unit D).exact.map_zero (h x)

def pushHom {g h : C ⟶ D} (e : g.F ⟶ h.F) : push g ⟶ push h where
  app
    | star => 0
    | old x => (inc D).map (e.app x)
  naturality := by
    rintro (_|x)
    · exact fun _ _ => (zero D).eq_of_src ..
    rintro (_|y) i
    · exact (zero D).eq_of_tgt ..
    · exact e.naturality (show x ⟶ y from i)

def cell (u : Cell C D) : Cell (functor.obj C) (functor.obj D) where
  src := functor.map u.src
  tgt := functor.map u.tgt
  iso :=
    { hom := pushHom u.iso.hom
      inv := pushHom u.iso.inv
      hom_inv_id := by ext x; cases x; · rfl
                       rename_i x; exact u.iso.hom_inv_id_app x
      inv_hom_id := by ext x; cases x; · rfl
                       rename_i x; exact u.iso.inv_hom_id_app x }

lemma cell_unit (u : Cell C D) :
    (cell u).pre (unit C) = u.post (unit D) := rfl

lemma cell_pre (u : Cell C D) (g : A ⟶ C) :
    cell (u.pre g) = (cell u).pre (functor.map g) :=
  Cell.hext (functor.map_comp ..) (functor.map_comp ..) (by rintro (_|_) <;> rfl)

lemma cell_post (u : Cell C D) (g : D ⟶ E) :
    cell (u.post g) = (cell u).post (functor.map g) :=
  Cell.hext (functor.map_comp ..) (functor.map_comp ..) (by rintro (_|_) <;> rfl)

instance (g : C ⟶ D) [g.F.Full] : (push g).Full where
  map_surjective := by
    rintro (_|x)
    · exact fun {_} _ => ⟨0, (zero D).eq_of_src ..⟩
    rintro (_|y)
    · exact fun _ => ⟨0, (zero D).eq_of_tgt ..⟩
    · exact (g.F.map_surjective (X := x) (Y := y))

instance (g : C ⟶ D) [g.F.Faithful] : (push g).Faithful where
  map_injective := by
    rintro (_|x)
    · exact fun _ => (zero C).eq_of_src ..
    rintro (_|y)
    · exact fun _ _ _ => (zero C).eq_of_tgt ..
    · exact g.F.map_injective (X := x) (Y := y)

lemma embedding {g : C ⟶ D} (h : Embedding g) :
    Embedding (functor.map g) := by
  have := h.full
  have := h.faithful
  constructor
  · exact inferInstanceAs (push g).Full
  · exact inferInstanceAs (push g).Faithful
  · rintro (_|x) (_|y) e <;> try cases e <;> rfl
    exact congrArg old (h.inj (old.inj e))
  · intro x y z i j s
    change SES ((push g).map i) ((push g).map j) at s
    have hd : IsZero ((push g).obj star) := zero D
    cases x
    · have := s.isIso_snd hd
      exact (ses_left _ _ (zero C)).mpr (isIso_of_reflects_iso _ (push g))
    cases z
    · have := s.isIso_fst hd
      exact (ses_right _ _ (zero C)).mpr (isIso_of_reflects_iso _ (push g))
    rename_i x z
    cases y
    · obtain ⟨_, _⟩ := (ses_mid _ _ hd).mp s
      rw [ses_mid _ _ (zero C)]
      constructor <;> exact isIso_of_reflects_iso _ (push g)
    rename_i y
    exact (ses_old (show x ⟶ y from i) (show y ⟶ z from j)).mpr
      (h.reflect ((ses_old ..).mp s))

lemma wide (h : Wide f) : Wide (fun i => functor.map (f i)) := by
  refine h.map _ (fun i => embedding (h.emb i)) ?_
  rintro (_|x)
  · exact ⟨h.nonempty.some, star, rfl⟩
  · obtain ⟨i, y, rfl⟩ := h.cover x
    exact ⟨i, old y, rfl⟩

end Adjoin

end PCat
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
