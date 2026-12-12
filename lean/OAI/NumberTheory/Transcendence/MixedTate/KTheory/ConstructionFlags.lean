module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactFunctor
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactProduct
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.ChainImage

/-!
# Flags

The simplicial category of exact flags for our S construction.
We don't specify zero objects; the diagrams on the interval poset
provide all subquotients and diagonals. This is functorial (strictly)
in exact functors. The flag categories are again probed categories
and exact if the original category is.

Also treat low flags: the edge functor with a chosen zero and
triangles for SES as needed for the natural trace map.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory
open PCat

abbrev V (a : SimplexCategory) := Fin (a.len + 1)

/-- Interval poset for flag diagrams. -/
@[ext] structure Slot (a : SimplexCategory) where
  l : V a
  r : V a
  le : l ≤ r

variable {a b c : SimplexCategory} {i j k : V a}

abbrev slot (h : i ≤ j) : Slot a := ⟨i, j, h⟩

namespace Slot

instance : Preorder (Slot a) where
  le s t := s.l ≤ t.l ∧ s.r ≤ t.r
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨le_trans h.1 k.1, le_trans h.2 k.2⟩

instance : Finite (Slot a) := Finite.of_injective (fun s => (s.l, s.r)) fun _ _ h =>
  Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

abbrev diag (i : V a) := slot (le_refl i)
abbrev head (i : V a) := slot (Fin.zero_le i)
abbrev tail (i : V a) := slot (Fin.le_last i)
abbrev total (a) : Slot a := head (Fin.last a.len)


abbrev inArrow (ij : i ≤ j) (jk : j ≤ k) :
    slot ij ⟶ slot (ij.trans jk) := homOfLE ⟨le_rfl, jk⟩

abbrev outArrow (ij : i ≤ j) (jk : j ≤ k) :
    slot (ij.trans jk) ⟶ slot jk := homOfLE ⟨ij, le_rfl⟩

abbrev headMap (h : i ≤ j) : head i ⟶ head j := inArrow _ h
abbrev tailMap (h : i ≤ j) : tail i ⟶ tail j := outArrow h _

abbrev fromHead (s : Slot a) : head s.r ⟶ s := outArrow (Fin.zero_le _) s.le
abbrev toTail (s : Slot a) : s ⟶ tail s.l := inArrow s.le (Fin.le_last _)

abbrev map (α : a ⟶ b) (s : Slot a) : Slot b :=
  slot (α.toOrderHom.monotone s.le)

def functor (α : a ⟶ b) : Slot a ⥤ Slot b where
  obj := map α
  map f := homOfLE ⟨α.toOrderHom.monotone f.le.1, α.toOrderHom.monotone f.le.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma functor_id : functor (𝟙 a) = 𝟭 _ := rfl

lemma functor_comp (α : a ⟶ b) (β : b ⟶ c) :
    functor (α ≫ β) = functor α ⋙ functor β := rfl

end Slot

open Slot

variable {C D E : PCat}

lemma gap_zero {s t : Slot a} (X : Slot a ⥤ C)
    (hz : ∀ i, IsZero (X.obj (diag i)))
    (h : s.r ≤ t.l) (f : s ⟶ t) : X.map f = 0 := by
  let i : s ⟶ diag s.r := homOfLE ⟨s.le, le_rfl⟩
  let j : diag s.r ⟶ t := homOfLE ⟨h, h.trans t.le⟩
  rw [show f = i ≫ j from Subsingleton.elim .., X.map_comp, (hz _).eq_of_src (X.map j) 0]
  simp

/-- Short exactness on each triangle. -/
def IsFlag (X : Slot a ⥤ C) : Prop :=
  ∀ ⦃i j k : V a⦄ (ij : i ≤ j) (jk : j ≤ k),
    SES (X.map (inArrow ij jk)) (X.map (outArrow ij jk))

def flagProperty (a) (C : PCat) : ObjectProperty (Slot a ⥤ C) :=
  fun X => IsFlag X

namespace IsFlag

variable {X Y Z : Slot a ⥤ C}

lemma diag_zero (h : IsFlag X) (i) : IsZero (X.obj (diag i)) := by
  have w := (h (le_refl i) le_rfl).comp_zero
  change X.map (𝟙 _) ≫ X.map (𝟙 _) = 0 at w
  rw [X.map_id, Category.id_comp] at w
  exact (IsZero.iff_id_eq_zero _).mpr w

lemma res (α : b ⟶ a) (h : IsFlag X) : IsFlag (functor α ⋙ X) :=
  fun _ _ _ i j => h (α.toOrderHom.monotone i) (α.toOrderHom.monotone j)

lemma push (f : C ⟶ D) (h : IsFlag X) : IsFlag (X ⋙ f.F) :=
  fun _ _ _ i j => f.exact.map (h i j)

lemma reflect {f : C ⟶ D} (hf : Embedding f) (h : IsFlag (X ⋙ f.F)) :
    IsFlag X :=
  fun _ _ _ i j => hf.reflect (h i j)

lemma of_zero (hz : ∀ s, IsZero (X.obj s)) : IsFlag X := by
  intro _ _ _ _ _
  rw [Adjoin.ses_left _ _ (hz _)]
  exact ⟨0, (hz _).eq_of_src .., (hz _).eq_of_src ..⟩

variable {u : X ⟶ Y} {v : Y ⟶ Z} (t : SES u v)
include t

lemma left (hy : IsFlag Y) (hz : IsFlag Z) : IsFlag X :=
  fun _ _ _ i j => (t.app _).nineLeft (t.app _) (t.app _)
    (u.naturality _).symm (v.naturality _).symm (u.naturality _).symm (v.naturality _).symm
    (hy i j) (hz i j)

lemma right (hx : IsFlag X) (hy : IsFlag Y) : IsFlag Z :=
  fun _ _ _ i j => (t.app _).nineRight (t.app _) (t.app _)
    (u.naturality _).symm (v.naturality _).symm (u.naturality _).symm (v.naturality _).symm
    (hx i j) (hy i j)

lemma mid (hx : IsFlag X) (hz : IsFlag Z) : IsFlag Y := by
  intro _ _ _ i j
  refine (t.app _).nineMid (t.app _) (t.app _)
    (u.naturality _).symm (v.naturality _).symm (u.naturality _).symm (v.naturality _).symm
    (hx i j) (hz i j) ?_
  rw [← Y.map_comp]
  exact gap_zero Y (fun k => (t.app _).isZero (hx.diag_zero k) (hz.diag_zero k)) le_rfl _

end IsFlag

abbrev Flags (a) (C : PCat) := (flagProperty a C).FullSubcategory

namespace Flags

abbrev cat (a) (C : PCat) := PCat.of (Flags a C)

lemma closedExt : ClosedExt (flagProperty a C) where
  zero h := IsFlag.of_zero fun s => (IsExactFn.eval s).map_zero h
  middle := IsFlag.mid

instance [IsExact C] : IsExact (Flags a C) := closedExt.isExact

variable {X Y Z : Flags a C}

lemma isFlag (X : Flags a C) : IsFlag X.obj := X.property

lemma ses (X : Flags a C) (ij : i ≤ j) (jk : j ≤ k) :
    SES (X.obj.map (inArrow ij jk)) (X.obj.map (outArrow ij jk)) :=
  X.isFlag ij jk

lemma ses_head (X : Flags a C) (s : Slot a) :
    SES (X.obj.map (headMap s.le)) (X.obj.map (fromHead s)) := X.ses _ _

lemma ses_tail (X : Flags a C) (s : Slot a) :
    SES (X.obj.map (toTail s)) (X.obj.map (tailMap s.le)) := X.ses _ _

def eval (s : Slot a) : cat a C ⟶ C :=
  ⟨_, (IsExactFn.full_ι (flagProperty a C)).comp (.eval s)⟩

def evalMap {s t : Slot a} (f : s ⟶ t) :
    (eval (C := C) s).F ⟶ (eval t).F where
  app X := X.obj.map f
  naturality _ _ i := (i.hom.naturality _).symm

lemma zero_iff (X : Flags a C) : IsZero X ↔ ∀ s, IsZero (X.obj.obj s) :=
  ⟨fun h s => (eval s).exact.map_zero h,
    fun h => zero_full_iff.mpr ((IsZero.iff_id_eq_zero _).mpr (by ext s; exact (h s).eq_of_src ..))⟩

lemma ses_iff (u : X ⟶ Y) (v : Y ⟶ Z) :
    SES u v ↔ ∀ s, SES (u.hom.app s) (v.hom.app s) :=
  (ses_full_iff ..).trans (ses_app_iff ..)

lemma mono_iff (u : X ⟶ Y) : AdMono u ↔ ∀ s, AdMono (u.hom.app s) := by
  rw [← adMono_app_iff]
  refine ⟨fun h => h.map (.full_ι _), ?_⟩
  rintro ⟨_, _, s⟩
  exact .by_full s (IsFlag.right s X.isFlag Y.isFlag)

lemma epi_iff (v : X ⟶ Y) : AdEpi v ↔ ∀ s, AdEpi (v.hom.app s) := by
  rw [← adEpi_app_iff]
  refine ⟨fun h => h.map (.full_ι _), ?_⟩
  rintro ⟨_, _, s⟩
  exact .by_full s (IsFlag.left s X.isFlag Y.isFlag)

lemma iso_iff (f : X ⟶ Y) : IsIso f ↔ ∀ s, IsIso (f.hom.app s) :=
  ⟨fun _ s => inferInstanceAs (IsIso ((eval s).F.map f)), fun h => by
    have : IsIso ((flagProperty a C).ι.map f) := (NatTrans.isIso_iff_isIso_app _).mpr h
    exact isIso_of_reflects_iso _ (flagProperty a C).ι⟩

lemma hext (h : ∀ s, X.obj.obj s = Y.obj.obj s)
    (m : ∀ s t (f : s ⟶ t), X.obj.map f ≍ Y.obj.map f) : X = Y := by
  have e : X.obj = Y.obj := Functor.hext h m
  cases X; cases Y; cases e; rfl

lemma hom_ext {f g : X ⟶ Y} (h : ∀ s, f.hom.app s = g.hom.app s) : f = g := by
  ext s; exact h s

lemma hom_hext {X' Y' : Flags a C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (l : X = X') (r : Y = Y') (h : ∀ s, f.hom.app s ≍ g.hom.app s) :
    f ≍ g := by
  cases l; cases r
  exact heq_of_eq (hom_ext fun s => eq_of_heq (h s))

lemma fun_hext {J : Type} [SmallCategory J] {F G : J ⥤ Flags a C}
    (p : ∀ x, F.obj x = G.obj x)
    (m : ∀ x y (f : x ⟶ y) s, (F.map f).hom.app s ≍ (G.map f).hom.app s) :
    F = G :=
  Functor.hext p fun _ _ f => hom_hext (p _) (p _) (m _ _ f)

lemma exact_iff (F : D ⥤ Flags a C) :
    IsExactFn F ↔ ∀ s, IsExactFn (F ⋙ (eval s).F) :=
  ⟨fun h s => h.comp (eval s).exact,
    fun h => ⟨⟨hom_ext (fun s => (h s).add.map_add)⟩,
      fun t => (ses_iff ..).mpr fun s => (h s).map t⟩⟩

def res (C : PCat) (α : a ⟶ b) : cat b C ⟶ cat a C :=
  ⟨_, ((IsExactFn.full_ι _).comp (.before (functor α))).lift _
    (fun X => IsFlag.res α (isFlag X))⟩

lemma res_id : res C (𝟙 a) = 𝟙 _ := rfl

lemma res_comp (α : a ⟶ b) (β : b ⟶ c) :
    res C (α ≫ β) = res C β ≫ res C α := rfl

def push (a) (f : C ⟶ D) : cat a C ⟶ cat a D :=
  ⟨_, ((IsExactFn.full_ι _).comp f.exact.after).lift _
    (fun X => IsFlag.push f (isFlag X))⟩

lemma push_id : push a (𝟙 C) = 𝟙 _ := rfl

lemma push_comp (f : C ⟶ D) (g : D ⟶ E) :
    push a (f ≫ g) = push a f ≫ push a g := rfl

lemma push_res (f : C ⟶ D) (α : a ⟶ b) :
    push b f ≫ res D α = res C α ≫ push a f := rfl

def pushHom {f g : C ⟶ D} (e : f.F ⟶ g.F) :
    (push a f).F ⟶ (push a g).F where
  app X := ⟨Functor.whiskerLeft X.obj e⟩
  naturality _ _ i := hom_ext fun s => e.naturality (i.hom.app s)

def cell (a) (u : Cell C D) : Cell (cat a C) (cat a D) where
  src := push a u.src
  tgt := push a u.tgt
  iso :=
    { hom := pushHom u.iso.hom
      inv := pushHom u.iso.inv
      hom_inv_id := by ext X s; exact u.iso.hom_inv_id_app (X.obj.obj s)
      inv_hom_id := by ext X s; exact u.iso.inv_hom_id_app (X.obj.obj s) }

lemma cell_res (u : Cell C D) (α : a ⟶ b) :
    (cell b u).post (res D α) = (cell a u).pre (res C α) := rfl

lemma cell_pre (u : Cell C D) (f : E ⟶ C) :
    cell a (u.pre f) = (cell a u).pre (push a f) := rfl

lemma cell_post (u : Cell C D) (f : D ⟶ E) :
    cell a (u.post f) = (cell a u).post (push a f) := rfl

open CategoryTheory.Functor (whiskeringRight)

lemma embedding {f : C ⟶ D} (h : Embedding f) : Embedding (push a f) := by
  let P : PCat.of (Slot a ⥤ C) ⟶ PCat.of (Slot a ⥤ D) := ⟨_, f.exact.after⟩
  have hP : Embedding P := by
    have := h.full
    have := h.faithful
    exact
      ⟨inferInstanceAs (((whiskeringRight _ _ _).obj f.F).Full),
       inferInstanceAs (((whiskeringRight _ _ _).obj f.F).Faithful),
       SC.injective_comp f.F h.inj _,
       fun t => (ses_app_iff ..).mpr fun s => h.reflect (t.app s)⟩
  exact (emb_incl (C := PCat.of (Slot a ⥤ D)) (flagProperty a D)).of_comp
    ((emb_incl (C := PCat.of (Slot a ⥤ C)) (flagProperty a C)).comp hP)

@[implicit_reducible] def endo (a : SimplexCategory) : PCat ⥤ PCat where
  obj := cat a
  map := push a
  map_id _ := rfl
  map_comp _ _ := rfl

lemma wide {I : Type} {A : I → PCat} {f : ∀ i, A i ⟶ C} (h : Wide f) :
    Wide (fun i => push a (f i)) := by
  refine h.map (endo a) (fun i => embedding (h.emb i)) ?_
  rintro ⟨X, p⟩
  obtain ⟨i, w⟩ := h.cover_finite X.obj
  have := (h.emb i).full
  have := (h.emb i).faithful
  obtain ⟨Y, rfl⟩ := range_comp_functor (f i).F X w
  exact ⟨i, ⟨Y, IsFlag.reflect (h.emb i) p⟩, rfl⟩

end Flags

namespace PCat

abbrev pairCat (C D : PCat) := of (C × D)
def πL (C D : PCat) : pairCat C D ⟶ C := ⟨_, .fst⟩
def πR (C D : PCat) : pairCat C D ⟶ D := ⟨_, .snd⟩
def pair (f : E ⟶ C) (g : E ⟶ D) : E ⟶ pairCat C D :=
  ⟨_, f.exact.pair g.exact⟩

abbrev dia (J : Type) [SmallCategory J] (C : PCat) := of (J ⥤ C)
def atObj {J : Type} [SmallCategory J] (j : J) : dia J C ⟶ C := ⟨_, .eval j⟩

end PCat

namespace Flags

/-- Packing and unpacking flag pairs, strictly inverse. -/
def unpack : cat a (pairCat C D) ⟶ pairCat (cat a C) (cat a D) :=
  pair (push a (πL C D)) (push a (πR C D))

def packFun : Flags a C × Flags a D ⥤ Flags a (pairCat C D) where
  obj X := ⟨X.1.obj.prod' X.2.obj, fun _ _ _ i j =>
    (ses_prod_iff ..).mpr ⟨ses X.1 i j, ses X.2 i j⟩⟩
  map f := ⟨⟨fun s => (f.1.hom.app s, f.2.hom.app s),
    fun _ _ g => Prod.ext (f.1.hom.naturality g) (f.2.hom.naturality g)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def pack : pairCat (cat a C) (cat a D) ⟶ cat a (pairCat C D) :=
  ⟨packFun, (exact_iff (D := pairCat (cat a C) (cat a D)) _).mpr fun s =>
    (pair (πL _ _ ≫ eval s) (πR _ _ ≫ eval s)).exact⟩

lemma unpack_pack : unpack ≫ pack = 𝟙 (cat a (pairCat C D)) := rfl

lemma pack_unpack : pack ≫ unpack = 𝟙 (pairCat (cat a C) (cat a D)) := rfl

/-! ### Families of flags -/

variable {J : Type} [SmallCategory J]

/-- A flag in a diagram category is a diagram of flags. -/
def family (X : Flags a (dia J C)) : J ⥤ Flags a C :=
  (flagProperty a C).lift X.obj.flip fun j _ _ _ i k => (ses X i k).app j

def asFlag (X : J ⥤ Flags a C) : Flags a (dia J C) :=
  ⟨(X ⋙ (flagProperty a C).ι).flip, fun _ _ _ i k =>
    (ses_app_iff ..).mpr fun j => ses (X.obj j) i k⟩

lemma asFlag_family (X : Flags a (dia J C)) : asFlag (family X) = X := rfl
lemma family_asFlag (X : J ⥤ Flags a C) : family (asFlag X) = X := rfl

def familyFun : Flags a (dia J C) ⥤ J ⥤ Flags a C where
  obj := family
  map f :=
    { app := fun j => (push a (atObj j)).F.map f
      naturality := fun _ _ i => hom_ext (fun s => (f.hom.app s).naturality i) }
  map_id _ := rfl
  map_comp _ _ := rfl

def asFlagFun : (J ⥤ Flags a C) ⥤ Flags a (dia J C) where
  obj := asFlag
  map f := ⟨{
    app := fun s => Functor.whiskerRight f (eval s).F
    naturality := fun _ _ i => NatTrans.ext (funext fun j => (f.app j).hom.naturality i)
  }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma asFlagFun_familyFun :
    asFlagFun ⋙ familyFun = 𝟭 (J ⥤ Flags a C) := rfl

lemma familyFun_asFlagFun :
    familyFun ⋙ asFlagFun = 𝟭 (Flags a (dia J C)) := rfl

lemma exact_familyFun : IsExactFn (familyFun (a := a) (J := J) (C := C)) :=
  (isExactFn_eval_iff _).mpr fun j => (push a (atObj j)).exact

lemma exact_asFlagFun : IsExactFn (asFlagFun (a := a) (J := J) (C := C)) :=
  (exact_iff (D := dia J (cat a C)) _).mpr fun s => (eval s).exact.after

/-! ### Flags via filtrations -/

def left : Slot a ⥤ V a where
  obj := l
  map f := homOfLE f.le.1
  map_id _ := rfl
  map_comp _ _ := rfl

def right : Slot a ⥤ V a where
  obj := r
  map f := homOfLE f.le.2
  map_id _ := rfl
  map_comp _ _ := rfl

def inc (F : V a ⥤ C) : left ⋙ F ⟶ right ⋙ F where
  app s := F.map (homOfLE s.le)
  naturality s _ f := (F.map_comp (left.map f) _).symm.trans (F.map_comp (homOfLE s.le) (right.map f))

def headFun : V a ⥤ Slot a where
  obj := head
  map f := headMap f.le
  map_id _ := rfl
  map_comp _ _ := rfl

def filtFun : Flags a C ⥤ V a ⥤ C :=
  (flagProperty a C).ι ⋙ (Functor.whiskeringLeft _ _ _).obj headFun

abbrev filt (X : Flags a C) : V a ⥤ C := headFun ⋙ X.obj

lemma filt_zero (X : Flags a C) : IsZero (X.filt.obj 0) :=
  X.isFlag.diag_zero 0

lemma filt_adMono (X : Flags a C) (f : i ⟶ j) : AdMono (X.filt.map f) :=
  (X.ses_head (slot f.le)).adMono

def quotientMap (X : Flags a C) : right ⋙ X.filt ⟶ X.obj where
  app s := X.obj.map (fromHead s)
  naturality s _ f := (X.obj.map_comp (headMap f.le.2) _).symm.trans (X.obj.map_comp (fromHead s) f)

lemma ses_inc (X : Flags a C) : SES (inc X.filt) (quotientMap X) :=
  (ses_app_iff ..).mpr X.ses_head

variable {X Y : Flags a C}

lemma head_ext {u v : X ⟶ Y}
    (h : ∀ i, u.hom.app (head i) = v.hom.app (head i)) : u = v :=
  hom_ext fun s => (X.ses_head s).surj.cancel.mp (by rw [u.hom.naturality, v.hom.naturality, h])

instance : (filtFun (a := a) (C := C)).Faithful where
  map_injective h := head_ext (NatTrans.congr_app h)

instance : (filtFun (a := a) (C := C)).Full where
  map_surjective {X Y} u := by
    obtain ⟨f, e⟩ := X.ses_inc.fillRight Y.ses_inc
      (a := Functor.whiskerLeft left u) (b := Functor.whiskerLeft right u)
      (by ext s; exact u.naturality (homOfLE s.le))
    refine ⟨⟨f⟩, ?_⟩
    ext i
    have w := NatTrans.congr_app e (head i)
    change X.obj.map (𝟙 _) ≫ f.app _ = u.app i ≫ Y.obj.map (𝟙 _) at w
    rw [X.obj.map_id, Y.obj.map_id] at w
    exact (Category.id_comp _).symm.trans (w.trans (Category.comp_id _))

lemma iso_head (u : X ⟶ Y) (h : ∀ i, IsIso (u.hom.app (head i))) : IsIso u := by
  have : IsIso (filtFun.map u) := (NatTrans.isIso_iff_isIso_app _).mpr h
  exact isIso_of_reflects_iso _ filtFun

lemma ses_of_head {Z : Flags a C} (u : X ⟶ Y) (v : Y ⟶ Z)
    (h : ∀ i, SES (u.hom.app (head i)) (v.hom.app (head i))) :
    SES u v :=
  (ses_iff ..).mpr fun s =>
    (X.ses_head s).nineRight (Y.ses_head s) (Z.ses_head s)
      (u.hom.naturality _) (u.hom.naturality _) (v.hom.naturality _) (v.hom.naturality _)
      (h _) (h _)

abbrev ambient (X : Flags a C) := X.obj.obj (total a)

abbrev ambMap (u : X ⟶ Y) : X.ambient ⟶ Y.ambient :=
  u.hom.app (total a)

abbrev embed (X : Flags a C) (i : V a) : X.obj.obj (head i) ⟶ X.ambient :=
  X.obj.map (headMap (Fin.le_last i))

abbrev quo (X : Flags a C) (i : V a) : X.ambient ⟶ X.obj.obj (tail i) :=
  X.obj.map (fromHead (tail i))

lemma ses_ambient (X : Flags a C) (i : V a) : SES (embed X i) (quo X i) :=
  X.ses_head (tail i)

@[reassoc] lemma headMap_embed (X : Flags a C) (h : i ≤ j) :
    X.obj.map (headMap h) ≫ embed X j = embed X i :=
  (X.obj.map_comp ..).symm

@[reassoc] lemma quo_tailMap (X : Flags a C) (h : i ≤ j) :
    quo X i ≫ X.obj.map (tailMap h) = quo X j :=
  (X.obj.map_comp ..).symm

@[reassoc] lemma app_embed (u : X ⟶ Y) (i : V a) :
    u.hom.app (head i) ≫ Y.embed i = X.embed i ≫ ambMap u :=
  (u.hom.naturality _).symm

@[reassoc] lemma quo_app (u : X ⟶ Y) (i : V a) :
    X.quo i ≫ u.hom.app (tail i) = ambMap u ≫ Y.quo i :=
  u.hom.naturality _

lemma embed_last (X : Flags a C) : X.embed (Fin.last _) = 𝟙 _ :=
  X.obj.map_id _

lemma ambient_ext {u v : X ⟶ Y} (h : ambMap u = ambMap v) : u = v :=
  head_ext fun i => (Y.ses_ambient i).inj.cancel.mp (by rw [app_embed, app_embed, h])

lemma faithful_eval_total : ((eval (total a) (C := C)).F).Faithful := ⟨ambient_ext⟩

lemma lift_heads (f : X.ambient ⟶ Y.ambient)
    (h : ∀ i, ∃ g, g ≫ Y.embed i = X.embed i ≫ f) :
    ∃ u : X ⟶ Y, ambMap u = f := by
  choose g e using h
  let v : X.filt ⟶ Y.filt := {
    app := g
    naturality := by
      intro i j t
      change X.obj.map (headMap t.le) ≫ _ = _ ≫ Y.obj.map (headMap t.le)
      exact (Y.ses_ambient j).inj.cancel.mp (by simp [headMap_embed, e, headMap_embed_assoc]) }
  obtain ⟨u, hu⟩ := filtFun.map_surjective (X := X) (Y := Y) v
  refine ⟨u, (NatTrans.congr_app hu (Fin.last _)).trans ?_⟩
  have w := e (Fin.last _)
  rw [embed_last, embed_last] at w
  exact (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))

lemma lift_ambient (f : X.ambient ⟶ Y.ambient)
    (h : ∀ i, X.embed i ≫ f ≫ Y.quo i = 0) :
    ∃ u : X ⟶ Y, ambMap u = f :=
  lift_heads f fun i => (Y.ses_ambient i).lift _ (by rw [Category.assoc, h])

/-- A criterion for strict equality of flags. -/
lemma ext_slots (p : ∀ s, X.obj.obj s = Y.obj.obj s)
    (inclusions : ∀ i, X.embed i ≍ Y.embed i)
    (quotients : ∀ s, X.obj.map (fromHead s) ≍ Y.obj.map (fromHead s)) :
    X = Y := by
  have w (i : V a) : X.embed i ≫ eqToHom (p _) = eqToHom (p _) ≫ Y.embed i := by
    apply eq_of_heq
    rw [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff]
    exact inclusions i
  obtain ⟨u, h⟩ := lift_heads (X := X) (Y := Y) (eqToHom (p _))
    (fun i => ⟨_, (w i).symm⟩)
  have heads (i : V a) : u.hom.app (head i) = eqToHom (p _) :=
    (Y.ses_ambient i).inj.cancel.mp (by rw [app_embed, h, w])
  have apps (s : Slot a) : u.hom.app s = eqToHom (p _) := by
    rw [← (X.ses_head s).surj.cancel, u.hom.naturality, heads]
    symm; apply eq_of_heq
    rw [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff]
    exact quotients s
  refine hext p fun _ _ f => ?_
  have e := heq_of_eq (u.hom.naturality f)
  rw [apps, apps, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff] at e
  exact e

section

variable {F : V a ⥤ C} {Q : Slot a ⥤ C} {q : right ⋙ F ⟶ Q}
  (h : SES (inc F) q)
include h

lemma flag_of_quotient : IsFlag Q := by
  intro i j k u v
  have hcomp : SES (F.map (homOfLE u) ≫ F.map (homOfLE v))
      (q.app (slot (u.trans v))) := by
    rw [← F.map_comp]
    exact h.app (slot (u.trans v))
  obtain ⟨b, c, x, y, t⟩ := (h.app (slot u)).cok_comp (h.app (slot v)) hcomp
  have bx : b = Q.map (inArrow u v) :=
    (h.app (slot u)).surj.cancel.mp (x.trans (q.naturality (inArrow u v)))
  have cy : c = Q.map (outArrow u v) := by
    refine hcomp.surj.cancel.mp (y.trans ?_)
    refine Eq.trans ?_ (q.naturality (outArrow u v))
    exact ((Category.id_comp _).symm.trans
      (congrArg (fun f => f ≫ q.app _) (F.map_id k).symm))
  rw [← bx, ← cy]
  exact t

end

lemma of_filt (F : V a ⥤ C) (hz : IsZero (F.obj 0))
    (hf : ∀ ⦃i j⦄ (f : i ⟶ j), AdMono (F.map f)) :
    ∃ X : Flags a C, Nonempty (F ≅ X.filt) := by
  obtain ⟨Q, q, h⟩ := (adMono_app_iff (inc F)).mpr fun s => hf (homOfLE s.le)
  have : IsIso (Functor.whiskerLeft headFun q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun j => (h.app (head j)).isIso_snd hz
  -- (head ⋙ right) ⋙ F is definitionally F
  let e := asIso (Functor.whiskerLeft headFun q)
  exact ⟨⟨_, flag_of_quotient h⟩, ⟨e⟩⟩

variable {F : V a ⥤ C} {Y : Slot a → C}
    (q : ∀ s : Slot a, F.obj s.r ⟶ Y s)
    (h : ∀ s : Slot a, SES (F.map (homOfLE s.le)) (q s))

/-- Build from specified quotient objects. -/
def build : Flags a C :=
  let w := StableQuot.of_cokernel (X := right ⋙ F) (Y := Y) (q := q) (inc F) h
  ⟨w.diagram, flag_of_quotient (q := w.proj) ((ses_app_iff ..).mpr h)⟩

lemma build_map {s t : Slot a} (f : s ⟶ t) :
    q s ≫ (build q h).obj.map f = F.map (homOfLE f.le.2) ≫ q t :=
  (StableQuot.of_cokernel (X := right ⋙ F) (Y := Y) (q := q) (inc F) h).q_map f


end Flags
end OAI.NumberTheory.Transcendence.MixedTate.KTheory

/-! ## Low dimensions -/

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Flags
open PCat Slot

variable {C D : PCat}

lemma zero (X : Flags ⦋0⦌ C) : IsZero X :=
  (X.zero_iff).mpr fun s => by
    have e : s = diag s.l := Slot.ext rfl (Subsingleton.elim (α := Fin 1) ..)
    rw [e]
    exact X.isFlag.diag_zero _

instance : ((eval (total ⦋1⦌) (C := C)).F).Full where
  map_surjective {X Y} f := by
    refine lift_heads f fun i => ?_
    fin_cases i
    · exact ⟨0, (X.isFlag.diag_zero 0).eq_of_src ..⟩
    · change ∃ _, _ ≫ Y.embed (Fin.last _) = _
      rw [embed_last]
      exact ⟨_, Category.comp_id _⟩

/-! ## Rigidity in low degrees -/

lemma ext_strict {a : SimplexCategory} {X Y : Flags a C}
    (p : ∀ s, X.obj.obj s = Y.obj.obj s)
    (m : ∀ i, 0 < i → i < Fin.last _ → X.embed i ≍ Y.embed i)
    (q : ∀ s : Slot a, 0 < s.l → s.l < s.r →
      X.obj.map (fromHead s) ≍ Y.obj.map (fromHead s)) : X = Y := by
  refine ext_slots p (fun i => ?_) ?_
  · rcases (Fin.zero_le i).eq_or_lt with (rfl|hi)
    · rw [← conj_eqToHom_iff_heq _ _ (p _) (p _)]
      exact (X.isFlag.diag_zero 0).eq_of_src ..
    rcases (Fin.le_last i).eq_or_lt with (rfl|hi')
    · rw [embed_last, embed_last]
      change 𝟙 (X.obj.obj (total a)) ≍ 𝟙 (Y.obj.obj (total a))
      rw [p]
    exact m i hi hi'
  · rintro ⟨l,r,h⟩
    rcases (Fin.zero_le l).eq_or_lt with (rfl|hl)
    · change X.obj.map (𝟙 (head r)) ≍ Y.obj.map (𝟙 (head r))
      rw [X.obj.map_id, Y.obj.map_id, p]
    rcases h.eq_or_lt with (rfl|h')
    · rw [← conj_eqToHom_iff_heq _ _ (p _) (p _)]
      exact (X.isFlag.diag_zero _).eq_of_tgt ..
    exact q _ hl h'

lemma ext0 {X Y : Flags ⦋0⦌ C} (h : X.ambient = Y.ambient) : X = Y := by
  apply ext_strict
  · intro s
    have e : s = total _ := Slot.ext (Subsingleton.elim (α := Fin 1) ..)
      (Subsingleton.elim (α := Fin 1) ..)
    rw [e]; exact h
  · intro i hi; fin_cases i; contradiction
  · rintro ⟨(i : Fin 1), _, _⟩ (hi : 0 < i); omega

lemma ext1 {X Y : Flags ⦋1⦌ C}
    (h : ∀ i, X.obj.obj (diag i) = Y.obj.obj (diag i))
    (t : X.ambient = Y.ambient) : X = Y := by
  apply ext_strict
  · rintro ⟨i, j, p⟩
    rcases p.eq_or_lt with (rfl|lt)
    · exact h i
    · fin_cases i <;> fin_cases j <;> first | exact t | contradiction
  · intro i hi hj; fin_cases i <;> contradiction
  · rintro ⟨i, j, _⟩ hi hj; fin_cases i <;> fin_cases j <;> contradiction

lemma ext2 {X Y : Flags ⦋2⦌ C}
    (h : ∀ i, X.obj.obj (diag i) = Y.obj.obj (diag i))
    (l : X.obj.obj (head 1) = Y.obj.obj (head 1))
    (t : X.ambient = Y.ambient)
    (r : X.obj.obj (tail 1) = Y.obj.obj (tail 1))
    (m : X.embed 1 ≍ Y.embed 1) (q : X.quo 1 ≍ Y.quo 1) : X = Y := by
  apply ext_strict
  · rintro ⟨i, j, p⟩
    rcases p.eq_or_lt with (rfl|lt)
    · exact h i
    · fin_cases i <;> fin_cases j <;> first | contradiction | exact t | exact l | exact r
  · intro i hi hj; fin_cases i <;> first | contradiction | exact m
  · rintro ⟨i, j, _⟩ hi hj; fin_cases i <;> fin_cases j <;> first | contradiction | exact q

/-! ## Triangle from a SES -/

namespace Triangle

def objects (z x y w : C) (s : Slot ⦋2⦌) : C :=
  match s.l.val, s.r.val with
  | 0, 1 => x
  | 0, 2 => y
  | 1, 2 => w
  | _, _ => z

abbrev fil (z : C) {x y : C} (u : x ⟶ y) : V ⦋2⦌ ⥤ C :=
  ComposableArrows.mk₂ (0 : z ⟶ x) u

def q (z : C) {x y w : C} (u : x ⟶ y) (v : y ⟶ w) :
    (s : Slot ⦋2⦌) → ((fil z u).obj s.r ⟶ objects z x y w s)
  | ⟨⟨0,_⟩,⟨1,_⟩,_⟩ => 𝟙 x
  | ⟨⟨0,_⟩,⟨2,_⟩,_⟩ => 𝟙 y
  | ⟨⟨1,_⟩,⟨2,_⟩,_⟩ => v
  | _ => 0

lemma ses {z x y w : C} (hz : IsZero z)
    {u : x ⟶ y} {v : y ⟶ w} (h : SES u v) (s : Slot ⦋2⦌) :
    SES ((fil z u).map (homOfLE s.le)) (q z u v s) := by
  rcases s with ⟨i, j, p⟩
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact SES.of_zero_right hz (𝟙 z) _
  · exact SES.of_zero_left hz 0 (𝟙 x)
  · exact SES.of_zero_left hz (0 ≫ u) (𝟙 y)
  · exact SES.of_zero_right hz (𝟙 x) _
  · exact h
  · exact SES.of_zero_right hz (𝟙 y) _

end Triangle

section

variable {z x y w : C} (hz : IsZero z) {u : x ⟶ y} {v : y ⟶ w}

def triangle (hz : IsZero z) (h : SES u v) : Flags ⦋2⦌ C :=
  build _ (Triangle.ses hz h)

lemma triangle_embed (h : SES u v) : (triangle hz h).embed 1 = u := by
  have e := build_map _ (Triangle.ses hz h) (headMap (Fin.le_last 1))
  change (𝟙 x ≫ (triangle hz h).embed 1 : x ⟶ y) = u ≫ 𝟙 y at e
  exact (Category.id_comp _).symm.trans (e.trans (Category.comp_id _))

lemma triangle_quo (h : SES u v) : (triangle hz h).quo 1 = v := by
  have e := build_map _ (Triangle.ses hz h) (fromHead (tail 1))
  change (𝟙 y ≫ (triangle hz h).quo 1 : y ⟶ w) = 𝟙 y ≫ v at e
  exact (Category.id_comp _).symm.trans (e.trans (Category.id_comp _))

lemma triangle_diag (h : SES u v) (i) :
    (triangle hz h).obj.obj (diag i) = z := by
  fin_cases i <;> rfl

lemma triangle_push (f : C ⟶ D) (h : SES u v)
    {z' : D} (hz' : IsZero z') (p : f.F.obj z = z') :
    (push _ f).F.obj (triangle hz h) = triangle hz' (f.exact.map h) := by
  refine ext2 ?_ rfl rfl rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · intro i
    change f.F.obj ((triangle hz h).obj.obj (diag i)) = _
    rw [triangle_diag, triangle_diag, p]
  · exact (congrArg f.F.map (triangle_embed hz h)).trans (triangle_embed ..).symm
  · exact (congrArg f.F.map (triangle_quo hz h)).trans (triangle_quo ..).symm

end

variable {z : C}
variable {I J : Type} [SmallCategory I] [SmallCategory J]

lemma dz (hz : IsZero z) : IsZero ((Functor.const J).obj z) :=
  IsExactFn.const.map_zero hz

/-- A family of triangles. -/
def triangles (hz : IsZero z) {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H}
    (h : SES u v) : J ⥤ Flags ⦋2⦌ C :=
  family (triangle (C := dia J C) (dz hz) h)

lemma triangles_diag (hz : IsZero z) {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H}
    (h : SES u v) (i) :
    triangles hz h ⋙ (eval (diag i)).F = (Functor.const J).obj z :=
  triangle_diag (C := dia J C) (dz hz) h i

lemma triangles_pre (hz : IsZero z) (L : I ⥤ J)
    {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (h : SES u v) :
    L ⋙ triangles hz h = triangles hz ((IsExactFn.before L).map h) :=
  congrArg family (triangle_push (dz hz)
    (show dia J C ⟶ dia I C from ⟨_, IsExactFn.before L⟩) h (dz hz) rfl)

lemma const_post (f : C ⟶ D) {z' : D} (p : f.F.obj z = z') :
    (Functor.const J).obj z ⋙ f.F = (Functor.const J).obj z' := by
  subst z'
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (f.F.map_id _))

lemma triangles_post (hz : IsZero z) (f : C ⟶ D)
    {z' : D} (hz' : IsZero z') (p : f.F.obj z = z')
    {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (h : SES u v) :
    triangles hz h ⋙ (push _ f).F = triangles hz' (f.exact.after.map h) :=
  congrArg family (triangle_push (dz hz)
    (show dia J C ⟶ dia J D from ⟨_, f.exact.after⟩) h (dz hz') (const_post f p))

/-! ## Edge functor -/

variable (hz : IsZero z)
open SimplexCategory (δ)

lemma fam1_ext {F G : J ⥤ Flags ⦋1⦌ C}
    (h : ∀ i, F ⋙ (eval (diag i)).F = G ⋙ (eval (diag i)).F)
    (t : F ⋙ (eval (total _)).F = G ⋙ (eval (total _)).F) :
    F = G :=
  congrArg family (ext1 (X := asFlag F) (Y := asFlag G) h t)

def edge (hz : IsZero z) : C ⥤ Flags ⦋1⦌ C :=
  triangles hz (SES.of_zero_right (dz hz) (𝟙 (𝟭 C)) 0) ⋙ (res C (δ 1)).F

lemma edge_total : edge hz ⋙ (eval (total _)).F = 𝟭 C := rfl

lemma edge_diag (i) : edge hz ⋙ (eval (diag i)).F = (Functor.const C).obj z := by
  fin_cases i <;> rfl

lemma edge_post (f : C ⟶ D) {z' : D} (hz' : IsZero z') (p : f.F.obj z = z') :
    edge hz ⋙ (push _ f).F = f.F ⋙ edge hz' := by
  refine fam1_ext ?_ rfl
  intro i
  change (edge hz ⋙ (eval (diag i)).F) ⋙ f.F = f.F ⋙ edge hz' ⋙ (eval (diag i)).F
  rw [edge_diag, edge_diag, const_post f p]
  rfl

lemma edge_faces :
    edge hz ⋙ (res C (δ 0)).F = edge hz ⋙ (res C (δ 1)).F :=
  congrArg family (ext0
    (X := asFlag (edge hz ⋙ (res C (δ 0)).F))
    (Y := asFlag (edge hz ⋙ (res C (δ 1)).F)) rfl)

section

variable {F G H : J ⥤ C} {u : F ⟶ G} {v : G ⟶ H} (h : SES u v)

lemma triangles_δ₀ : triangles hz h ⋙ (res C (δ 0)).F = H ⋙ edge hz :=
  fam1_ext (fun i => by fin_cases i <;> rfl) rfl

lemma triangles_δ₁ : triangles hz h ⋙ (res C (δ 1)).F = G ⋙ edge hz :=
  fam1_ext (fun i => by fin_cases i <;> rfl) rfl

lemma triangles_δ₂ : triangles hz h ⋙ (res C (δ 2)).F = F ⋙ edge hz :=
  fam1_ext (fun i => by fin_cases i <;> rfl) rfl

end

lemma reflect_total {X Y Z : Flags ⦋1⦌ C} {u : X ⟶ Y} {v : Y ⟶ Z}
    (h : SES (ambMap u) (ambMap v)) : SES u v := by
  refine ses_of_head u v fun i => ?_
  fin_cases i
  · change SES (u.hom.app (diag 0)) (v.hom.app (diag 0))
    rw [Adjoin.ses_left _ _ (X.isFlag.diag_zero 0)]
    exact ⟨0, (Y.isFlag.diag_zero 0).eq_of_src .., (Z.isFlag.diag_zero 0).eq_of_src ..⟩
  · exact h

lemma exact_edge : IsExactFn (edge hz) where
  add := ⟨ambient_ext rfl⟩
  map h := reflect_total h

def edgeHom (hz : IsZero z) : C ⟶ cat ⦋1⦌ C := ⟨_, exact_edge hz⟩

include hz in
lemma equiv_total : IsExactEquiv ((eval (total ⦋1⦌) (C := C)).F) where
  exact := (eval _).exact
  reflect := reflect_total
  equiv := by
    have : ((eval (total ⦋1⦌) (C := C)).F).EssSurj :=
      ⟨fun x => ⟨(edge hz).obj x, ⟨.refl _⟩⟩⟩
    exact Functor.IsEquivalence.mk (faithful := faithful_eval_total)

instance : (edge hz).IsEquivalence := by
  have := (equiv_total hz).equiv
  have : (edge hz ⋙ (eval (total _)).F).IsEquivalence := by rw [edge_total]; infer_instance
  exact Functor.isEquivalence_of_comp_right _ (eval (total _)).F

lemma cell_post_inj {E : PCat} {u v : Cell C D} (f : D ⟶ E) (h : f.F.Faithful)
    (l : u.src = v.src) (r : u.tgt = v.tgt) (w : u.post f = v.post f) :
    u = v := by
  rcases u with ⟨_, _, a⟩
  rcases v with ⟨_, _, b⟩
  cases l; cases r
  have e : Functor.isoWhiskerRight a f.F = Functor.isoWhiskerRight b f.F :=
    eq_of_heq (Cell.mk.inj w).2.2
  have : a = b := by
    ext x
    exact f.F.map_injective (congrArg (fun t => t.hom.app x) e)
  rw [this]

lemma edge_cell (u : Cell C D) {z' : D} (hz' : IsZero z')
    (l : u.src.F.obj z = z') (r : u.tgt.F.obj z = z') :
    (cell ⦋1⦌ u).pre (edgeHom hz) = u.post (edgeHom hz') :=
  cell_post_inj (eval (total _)) faithful_eval_total
    (PCat.hom_ext (edge_post hz _ hz' l)) (PCat.hom_ext (edge_post hz _ hz' r)) rfl

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Flags
