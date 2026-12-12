module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionRealize

/-!
# Realization over strings

A system of moves in a category C is a predicate on arrows, containing
isos and stable under post-composition with isos (we state only what we
need). We do *not* assume composition closure. Use:

* `Paths`: simplicial set of paths, i.e. strings with all arrows
  (including composites) moves.
* `system`: simplicial probed category of strings (when C is probed).
* `flags`: moves on flags, defined slotwise.

We give a criterion for a map between such systems to induce a qiso on
realized k: suffice that it induces a homology equivalence on Paths
of flag categories. We deduce this from `Realize.k_qiso` by comparing
a column to Paths on flags. The extra direction of isos in the column
is redundant up to simplicial homotopy.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open SC

structure Moves (C : Type) [SmallCategory C] where
  ok : MorphismProperty C
  iso {X Y : C} (f : X ⟶ Y) [IsIso f] : ok f
  post {X Y Z : C} {f : X ⟶ Y} (h : ok f) (g : Y ⟶ Z) [IsIso g] : ok (f ≫ g)

namespace Moves

variable {a b : SimplexCategory}

section
variable {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
variable (M : Moves C) (N : Moves D) (O : Moves E)

def isos (C : Type) [SmallCategory C] : Moves C where
  ok _ _ := IsIso
  iso _ h := h
  post h _ := by infer_instance

def allOf {I : Type} (F : I → (D ⥤ C)) : Moves D where
  ok _ _ f := ∀ i, M.ok ((F i).map f)
  iso _ _ i := M.iso _
  post h g _ i := by rw [Functor.map_comp]; exact M.post (h i) _

def Maps (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ ⦃f : X ⟶ Y⦄, M.ok f → N.ok (F.map f)

lemma maps_id : M.Maps M (𝟭 C) := fun _ _ _ h => h
lemma maps_const (x : D) : M.Maps N ((Functor.const C).obj x) :=
  fun _ _ _ _ => N.iso (𝟙 _)

def property (a : SimplexCategory) : ObjectProperty (V a ⥤ C) :=
  fun X => ∀ ⦃i j⦄ (f : i ⟶ j), M.ok (X.map f)

abbrev StringCat (a : SimplexCategory) := (M.property a).FullSubcategory

lemma good (X : M.StringCat a) {i j} (f : i ⟶ j) :
    M.ok (X.obj.map f) := X.property f

def constFun (a : SimplexCategory) : C ⥤ M.StringCat a :=
  (M.property a).lift (Functor.const _) fun _ _ _ _ => M.iso (𝟙 _)

def pull (α : a ⟶ b) : M.StringCat b ⥤ M.StringCat a :=
  (M.property a).lift
    ((M.property b).ι ⋙ (Functor.whiskeringLeft _ _ _).obj (Raw.vertexFun α))
    fun X _ _ f => M.good X ((Raw.vertexFun α).map f)

@[implicit_reducible] def Paths : SSet where
  obj a := M.StringCat a.unop
  map α := ↾(M.pull α.unop).obj
  map_id _ := rfl
  map_comp _ _ := rfl

def Contracts : Prop := (aug ℚ M.Paths).Qiso

lemma obj_ext {X Y : M.StringCat a} (h : X.obj = Y.obj) : X = Y := by
  cases X; cases Y; cases h; rfl

variable {M N O} {F G : C ⥤ D}

lemma Maps.comp (p : M.Maps N F) {H : D ⥤ E} (q : N.Maps O H) : M.Maps O (F ⋙ H) :=
  fun _ _ _ h => q (p h)

def push (p : M.Maps N F) (a) : M.StringCat a ⥤ N.StringCat a :=
  (N.property a).lift ((M.property a).ι ⋙ (Functor.whiskeringRight _ _ _).obj F)
    fun X _ _ f => p (M.good X f)

def pathsMap (p : M.Maps N F) : M.Paths ⟶ N.Paths where
  app a := ↾(push p a.unop).obj
  naturality _ _ _ := rfl

abbrev chainsMap (p : M.Maps N F) := chainMap ℚ (pathsMap p)

lemma chains_id (M : Moves C) : chainsMap M.maps_id = Cx.Hom.id _ := chainMap_id _

lemma chains_comp (p : M.Maps N F) {H : D ⥤ E} (q : N.Maps O H) :
    chainsMap (p.comp q) = (chainsMap q).comp (chainsMap p) :=
  chainMap_comp _ (pathsMap p) (pathsMap q)

lemma Contracts.qiso (m : M.Contracts) (n : N.Contracts) (p : M.Maps N F) :
    (chainsMap p).Qiso := by
  unfold Contracts at *
  apply n.cancel_left
  rw [chainsMap, aug_map]; exact m

lemma contracts_iff (p : M.Maps N F) (h : (chainsMap p).Qiso) :
    M.Contracts ↔ N.Contracts := by
  unfold Contracts
  rw [← aug_map ℚ (pathsMap p)]
  exact ⟨fun k => h.cancel_right k, fun k => k.comp h⟩

lemma contracts (x : C) (h : ∀ i, (chainsMap (M.maps_const M x)).H i =
      (chainsMap M.maps_id).H i) : M.Contracts :=
  aug_qiso ℚ (X := M.Paths) ((M.constFun _).obj x) fun i => by
    change (chainsMap (M.maps_const M x)).H i = _
    rw [h, chains_id, Cx.Hom.id_H]

section
variable (p : M.Maps N F) (q : M.Maps N G) (η : F ⟶ G)
  (w : ∀ ⦃X Y⦄ ⦃f : X ⟶ Y⦄, M.ok f → N.ok (F.map f ≫ η.app Y))

abbrev span : V ⦋1⦌ ⥤ C ⥤ D := ComposableArrows.mk₁ η

include p q w in
lemma span_good {X Y : C} {f : X ⟶ Y} (hf : M.ok f)
    {i j} (g : i ⟶ j) :
    N.ok (((span η).map g).app X ≫ ((span η).obj j).map f) := by
  rcases eq_or_ne i j with rfl|h
  · rw [show g = 𝟙 i from Subsingleton.elim .., (span η).map_id]
    simp only [NatTrans.id_app, Category.id_comp]
    fin_cases i; exact p hf; exact q hf
  · have hlt : (i : Fin 2) < j := lt_of_le_of_ne g.le h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 :=
      (by decide : ∀ r s : Fin 2, r < s → r = 0 ∧ s = 1) i j hlt
    rw [← NatTrans.naturality]
    exact w hf

include w
lemma slide (i : ℤ) :
    (chainsMap p).H i = (chainsMap q).H i := by
  let s (a) (θ : a ⟶ ⦋1⦌) (X : M.StringCat a) : N.StringCat a :=
    ⟨(Raw.vertexFun θ).prod' X.obj ⋙ Functor.uncurry.obj (span η),
      fun _ _ f => span_good p q η w (M.good X f) ((Raw.vertexFun θ).map f)⟩
  refine family_eq_H ℚ _ _ s (fun _ _ _ => rfl) ?_ ?_ i
  · intro a X
    refine N.obj_ext (Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (Category.id_comp (F.map (X.obj.map f))))
  · intro a X
    refine N.obj_ext (Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (Category.id_comp (G.map (X.obj.map f))))

end

lemma slide_iso (p : M.Maps N F) (q : M.Maps N G) (e : F ≅ G) :
    ∀ i, (chainsMap p).H i = (chainsMap q).H i :=
  slide p q e.hom fun _ _ _ h => N.post (p h) _

lemma chains_equiv (p : M.Maps N F) {H : D ⥤ C} (q : N.Maps M H)
    (l : F ⋙ H ≅ 𝟭 C) (r : H ⋙ F ≅ 𝟭 D) : (chainsMap p).Qiso := by
  refine qiso_of_inverse _ (chainsMap q) ?_ ?_
  · intro i; rw [← chains_comp, slide_iso _ M.maps_id l, chains_id, Cx.Hom.id_H]
  · intro i; rw [← chains_comp, slide_iso _ N.maps_id r, chains_id, Cx.Hom.id_H]

variable (M N)

def eval (i : V a) : M.StringCat a ⥤ C :=
  (M.property a).ι ⋙ (evaluation _ _).obj i

lemma iso_iff {X Y : M.StringCat a} (f : X ⟶ Y) :
    IsIso f ↔ ∀ i, IsIso (f.hom.app i) :=
  ⟨fun _ i => inferInstanceAs (IsIso ((M.eval i).map f)), fun h => by
    have : IsIso ((M.property a).ι.map f) := (NatTrans.isIso_iff_isIso_app _).mpr h
    exact isIso_of_reflects_iso _ (M.property a).ι⟩

def fromFirst : M.eval (0 : V a) ⋙ M.constFun a ⟶ 𝟭 _ where
  app X := ⟨{
    app := fun i => X.obj.map (homOfLE (Fin.zero_le i))
    naturality := fun i j f => (Category.id_comp _).trans (X.obj.map_comp (homOfLE (Fin.zero_le i)) f)
  }⟩
  naturality _ _ g := by ext i; exact (g.hom.naturality _).symm

def toLast : 𝟭 _ ⟶ M.eval (Fin.last a.len) ⋙ M.constFun a where
  app X := ⟨{
    app := fun i => X.obj.map (homOfLE (Fin.le_last i))
    naturality := fun _ j f =>
      (X.obj.map_comp f (homOfLE (Fin.le_last j))).symm.trans (Category.comp_id _).symm
  }⟩
  naturality _ _ g := by ext i; exact (g.hom.naturality _).symm

abbrev IsoFam (a : SimplexCategory) (C : Type) [SmallCategory C] := (isos C).StringCat a

def firstIso :
    (isos C).eval (0 : V a) ⋙ (isos C).constFun a ≅ 𝟭 _ := by
  have : IsIso ((isos C).fromFirst (a := a)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun X =>
      ((isos C).iso_iff _).mpr fun _ => X.property _
  exact asIso (isos C).fromFirst

def families (a) : Moves (IsoFam a C) := M.allOf fun i => (isos C).eval i

lemma maps_first (a) : (M.families a).Maps M ((isos C).eval 0) :=
  fun _ _ _ h => h 0

lemma first_qiso (a) : (chainsMap (M.maps_first a)).Qiso :=
  chains_equiv _ (H := (isos C).constFun a) (fun _ _ _ h _ => h) firstIso (.refl _)

/-! ## Interchanging directions -/

def forgetCore (X : V a ⥤ Core C) : IsoFam a C :=
  ⟨X ⋙ Core.inclusion C, fun _ _ f => inferInstanceAs (IsIso (X.map f).iso.hom)⟩

def restoreCore (X : IsoFam a C) : V a ⥤ Core C where
  obj i := ⟨X.obj.obj i⟩
  map f :=
    have : IsIso (X.obj.map f) := X.property f
    ⟨asIso (X.obj.map f)⟩
  map_id _ := Core.hom_ext (X.obj.map_id _)
  map_comp _ _ := Core.hom_ext (X.obj.map_comp ..)

lemma bijective_forgetCore : Function.Bijective (forgetCore (C := C) (a := a)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨restoreCore,
      fun _ => Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (Core.hom_ext rfl)),
      fun _ => rfl⟩

def turn (X : IsoFam a (M.StringCat b)) : (M.families a).StringCat b :=
  ⟨((isos C).property a).lift (X.obj ⋙ (M.property b).ι).flip
    (fun j _ _ f => (M.iso_iff _).mp (X.property f) j),
    fun _ _ g i => M.good (X.obj.obj i) g⟩

def unturn (X : (M.families a).StringCat b) : IsoFam a (M.StringCat b) :=
  ⟨(M.property b).lift (X.obj ⋙ ((isos C).property a).ι).flip
    (fun i _ _ g => X.property g i),
    fun _ _ f => (M.iso_iff _).mpr fun j => (X.obj.obj j).property f⟩

lemma bijective_turn : Function.Bijective (M.turn (a := a) (b := b)) :=
  Function.bijective_iff_has_inverse.mpr ⟨M.unturn, fun _ => rfl, fun _ => rfl⟩

end

/-! ## String systems -/

open PCat Realize
variable {C D E : PCat} (M : Moves C) (N : Moves D)

abbrev strings (a) := PCat.of (M.StringCat a)

def forget (a) : M.strings a ⟶ dia (V a) C := incl (C := dia (V a) C) (M.property a)
lemma emb_forget (a) : Embedding (M.forget a) := emb_incl (C := dia (V a) C) (M.property a)

def atVertex (i : V a) : M.strings a ⟶ C := M.forget a ≫ atObj i

lemma zero_iff (X : M.StringCat a) : IsZero X ↔ ∀ i, IsZero (X.obj.obj i) :=
  ⟨fun h i => (M.atVertex i).exact.map_zero h,
    fun h => (IsZero.iff_id_eq_zero _).mpr (by ext i; exact (h i).eq_of_src ..)⟩

lemma ses_iff {X Y Z : M.StringCat a} (u : X ⟶ Y) (v : Y ⟶ Z) :
    SES u v ↔ ∀ i, SES (u.hom.app i) (v.hom.app i) :=
  (ses_full_iff ..).trans (ses_app_iff ..)

lemma exact_iff (F : D ⥤ M.StringCat a) :
    IsExactFn F ↔ ∀ i, IsExactFn (F ⋙ M.eval i) :=
  ⟨fun h i => h.comp (M.atVertex i).exact,
    fun h => ⟨⟨by intros; ext i; exact (h i).add.map_add⟩,
      fun s => (M.ses_iff ..).mpr fun i => (h i).map s⟩⟩

def constants (a) : C ⟶ M.strings a :=
  ⟨M.constFun a, (M.exact_iff _).mpr fun _ => .id⟩

@[implicit_reducible] def system : Input where
  obj a := M.strings a.unop
  map α := ⟨M.pull α.unop, (M.exact_iff (D := M.strings _) (M.pull α.unop)).mpr
    fun i => (M.atVertex (α.unop.toOrderHom i)).exact⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def unit : constant C ⟶ M.system where
  app _ := M.constants _
  naturality _ _ _ := rfl

variable {M N}

def act (f : C ⟶ D) (h : M.Maps N f.F) (a) : M.strings a ⟶ N.strings a :=
  ⟨push h a, (N.exact_iff (D := M.strings _) (push h a)).mpr fun i => (M.atVertex i ≫ f).exact⟩

lemma emb_act (f : C ⟶ D) (h : M.Maps N f.F) (e : Embedding f) (a) :
    Embedding (act f h a) :=
  (N.emb_forget a).of_comp ((M.emb_forget a).comp (Relative.after_emb (V a) e))

def compare (f : C ⟶ D) (h : M.Maps N f.F) : M.system ⟶ N.system where
  app _ := act f h _
  naturality _ _ _ := rfl

lemma constants_act (f : C ⟶ D) (h : M.Maps N f.F) (a) :
    M.constants a ≫ act f h a = f ≫ N.constants a := by
  refine hom_ext (CategoryTheory.Functor.ext (fun X => N.obj_ext (Functor.hext (fun _ => rfl)
    (fun _ _ _ => heq_of_eq (f.F.map_id _)))) ?_)
  intro X Y g
  ext i
  simp
  change f.F.map g = 𝟙 _ ≫ f.F.map g ≫ 𝟙 _
  simp

lemma unit_compare (f : C ⟶ D) (h : M.Maps N f.F) :
    M.unit ≫ compare f h = constMap f ≫ N.unit :=
  NatTrans.ext (funext fun _ => constants_act f h _)

variable (M)

def flags (a) : Moves (Flags.cat a C) :=
  M.allOf fun s => (Flags.eval s).F

variable {M}

lemma maps_flag (f : C ⟶ D) (h : M.Maps N f.F) (a) :
    (M.flags a).Maps (N.flags a) (Flags.push a f).F :=
  fun _ _ _ p s => h (p s)

/-! ## Exchanging flags and strings -/

variable (M)

/-- Flip flags of strings into strings of flags. -/
def rotate (a b) : Flags a (M.strings b) ⥤ (M.flags a).StringCat b :=
  ((M.flags a).property b).lift
    ((Flags.push a (M.forget b)).F ⋙ Flags.familyFun)
    fun X _ _ f s => M.good (X.obj.obj s) f

def assemble (X : (M.flags a).StringCat b) : Slot a ⥤ M.StringCat b :=
  (M.property b).lift (Flags.asFlag (C := C) X.obj).obj
    fun s _ _ f => X.property f s

def unrotate (a b) : (M.flags a).StringCat b ⥤ Flags a (M.strings b) where
  obj X := ⟨M.assemble X, fun _ _ _ i j => (M.ses_iff ..).mpr fun p => Flags.ses (X.obj.obj p) i j⟩
  map f := ⟨{
    app := fun s => ⟨Functor.whiskerRight f.hom (Flags.eval s).F⟩
    naturality := fun _ _ g => by ext p; exact (f.hom.app p).hom.naturality g
  }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma rotate_unrotate :
    M.rotate a b ⋙ M.unrotate a b = 𝟭 _ := rfl

lemma unrotate_rotate :
    M.unrotate a b ⋙ M.rotate a b = 𝟭 _ := rfl

def rotateCore (a b) (x : V a ⥤ Core (Flags a (M.strings b))) :
    V a ⥤ Core ((M.flags a).StringCat b) :=
  x ⋙ (M.rotate a b).core

lemma rotateCore_bijective : Function.Bijective (M.rotateCore a b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => y ⋙ (M.unrotate a b).core, ?_, ?_⟩
  · intro x
    change x ⋙ (M.rotate a b ⋙ M.unrotate a b).core = x
    rw [rotate_unrotate]; rfl
  · intro y
    change y ⋙ (M.unrotate a b ⋙ M.rotate a b).core = y
    rw [unrotate_rotate]; rfl

lemma rotate_pull {d} (α : d ⟶ b) :
    (Flags.push a (M.system.map α.op)).F ⋙ M.rotate a d =
      M.rotate a b ⋙ (M.flags a).pull α := rfl

lemma column_pull (X : Input) {n} (α : a ⟶ b)
    (x : (column X n).obj (Opposite.op b)) :
    (column X n).map α.op x =
      x ⋙ (Flags.push ⦋n⦌ (X.map α.op)).F.core := rfl

section
variable {I A B S T : Type}
  [SmallCategory I] [SmallCategory A] [SmallCategory B] [SmallCategory S] [SmallCategory T]

lemma core_square {t : A ⥤ B} {l : A ⥤ S} {r : B ⥤ T} {b : S ⥤ T}
    (e : t ⋙ r = l ⋙ b) (x : I ⥤ Core A) :
    (x ⋙ t.core) ⋙ r.core = (x ⋙ l.core) ⋙ b.core :=
  congrArg (fun F : A ⥤ T => x ⋙ F.core) e

lemma turn_pull (L : Moves A) {d} (α : d ⟶ b)
    (x : V a ⥤ Core (L.StringCat b)) :
    L.turn (forgetCore (x ⋙ (L.pull α).core)) =
      (L.families a).Paths.map α.op (L.turn (forgetCore x)) := rfl
end

open Opposite

lemma rotateCore_pull {n} (α : a ⟶ b)
    (x : (column M.system n).obj (op b)) :
    M.rotateCore ⦋n⦌ a ((column M.system n).map α.op x) =
      M.rotateCore ⦋n⦌ b x ⋙ ((M.flags ⦋n⦌).pull α).core := by
  rw [column_pull]
  exact core_square (M.rotate_pull (a := ⦋n⦌) α) x

/-- Identify column with paths of iso families on flags. -/
def identify (n : ℕ) :
    column M.system n ⟶ ((M.flags ⦋n⦌).families ⦋n⦌).Paths where
  app b := ↾fun x => (M.flags ⦋n⦌).turn (forgetCore (M.rotateCore ⦋n⦌ b.unop x))
  naturality _ _ α := by
    ext x
    exact (congrArg (fun y => (M.flags ⦋n⦌).turn (forgetCore y))
      (M.rotateCore_pull α.unop x)).trans (turn_pull _ α.unop _)

lemma identify_bijective (n : ℕ) (b) : Function.Bijective ((M.identify n).app b) :=
  (bijective_turn (M.flags ⦋n⦌)).comp
    (bijective_forgetCore.comp (M.rotateCore_bijective (a := ⦋n⦌) (b := b.unop)))

def project (n : ℕ) : column M.system n ⟶ (M.flags ⦋n⦌).Paths :=
  M.identify n ≫ pathsMap ((M.flags ⦋n⦌).maps_first ⦋n⦌)

lemma project_qiso (n : ℕ) : (chainMap ℚ (M.project n)).Qiso := by
  rw [project, chainMap_comp]
  exact ((M.flags ⦋n⦌).first_qiso ⦋n⦌).comp
    (qiso_chainMap ℚ (M.identify n) (fun _ => M.identify_bijective n _))

variable {M}

lemma rotate_push (f : C ⟶ D) (h : M.Maps N f.F)
    (x : Flags a (M.strings b)) :
    (N.rotate a b).obj ((Flags.push a (act f h b)).F.obj x) =
      (push (maps_flag f h a) b).obj ((M.rotate a b).obj x) := rfl

lemma project_natural (f : C ⟶ D) (h : M.Maps N f.F) (n : ℕ) :
    columnMap (compare f h) n ≫ N.project n =
      M.project n ≫ pathsMap (maps_flag f h ⦋n⦌) := by
  ext p x
  exact rotate_push f h (x.obj 0).of

lemma criterion (f : C ⟶ D) (h : M.Maps N f.F)
    (m : Additive M.system) (n : Additive N.system)
    (s : ∀ a, (chainsMap (maps_flag f h a)).Qiso) :
    (Realize.map k.toFunctor (compare f h)).Qiso := by
  refine k_qiso _ m n fun r => (N.project_qiso r).cancel_left ?_
  rw [← chainMap_comp, project_natural, chainMap_comp]
  exact (s _).comp (M.project_qiso _)

/-! ## Isomorphism strings -/

open scoped ZeroObject

def ExactStrings (M : Moves C) : Prop := ∀ a, IsExact (M.strings a)

lemma ExactStrings.additive (m : ExactStrings M) : Additive M.system where
  zero a := by have := m a.unop; exact inferInstanceAs (HasZeroObject (M.strings a.unop))
  binary a := by have := m a.unop; exact inferInstanceAs (HasBinaryBiproducts (M.strings a.unop))

lemma closed_iso : ClosedExt ((isos C).property a) where
  zero h i j _ :=
    have hz (i) := (IsExactFn.eval i).map_zero h
    show IsIso _ from ⟨0, (hz _).eq_of_src .., (hz _).eq_of_src ..⟩
  middle {X Y Z u v} s p q i j f := by
    have : IsIso (X.map f) := p f
    have : IsIso (Z.map f) := q f
    exact (s.app i).isIsoMid (s.app j) (u.naturality f).symm (v.naturality f).symm

lemma exact_iso [IsExact C] : ExactStrings (isos C) :=
  fun _ => closed_iso.isExact

lemma equiv_constants :
    IsExactEquiv ((isos C).constants a).F where
  equiv := Functor.IsEquivalence.mk' ((isos C).eval 0) (.refl _) firstIso
  exact := ((isos C).constants a).exact
  reflect s := ((isos C).atVertex (0 : V a)).exact.map s

/-! ## Relative criterion -/

open Cx

abbrev target (M : Moves C) := obj k.toFunctor M.system
def projection (M : Moves C) : k.obj C ⟶ M.target :=
  includeMap k.toFunctor M.unit

lemma projection_iso : (projection (isos C)).Qiso :=
  include_qiso _ _ fun a => k.qiso (equiv_constants (C := C) (a := a.unop))

def targetMap (f : C ⟶ D) (p : M.Maps N f.F) :
    M.target ⟶ N.target :=
  Realize.map k.toFunctor (compare f p)

lemma target_square (f : C ⟶ D) (p : M.Maps N f.F) :
    M.projection ≫ targetMap f p = k.map f ≫ N.projection :=
  include_natural _ (unit_compare f p)

lemma target_comp {O : Moves E}
    (f : C ⟶ D) (g : D ⟶ E)
    (p : M.Maps N f.F) (q : N.Maps O g.F) :
    targetMap (f ≫ g) (p.comp q) = targetMap f p ≫ targetMap g q :=
  Realize.map_comp _ (compare f p) (compare g q)

lemma target_zero (f : C ⟶ D) (p : M.Maps N f.F) (z : ∀ x, IsZero (f.F.obj x)) :
    targetMap f p = 0 :=
  map_vanish _ _ fun a =>
    k_pointed.zero (f := act f p a.unop)
      (fun _ => (N.zero_iff _).mpr fun _ => z _)

def ContractibleFlags (M : Moves C) : Prop :=
  ∀ a, (M.flags a).Contracts

lemma acyclic [HasZeroObject C] (m : ExactStrings M) (c : ContractibleFlags M) :
    M.target.Acyclic := by
  let f : C ⟶ C := nullFn C (isZero_zero C)
  have p : M.Maps M f.F := M.maps_const M 0
  have h : (targetMap f p).Qiso :=
    criterion f p m.additive m.additive fun a => (c a).qiso (c a) _
  rw [target_zero f p (fun _ => isZero_zero C)] at h
  exact fun i => ⟨fun _ _ => (h i).1 (by simp)⟩

open Relative

variable {A : PCat}

/-- Data to compute the relative K of t via the moves M. -/
structure RelativeData (L : Moves A) (M : Moves C) (t : A ⟶ C) : Prop where
  emb : Embedding t
  source : ExactStrings L
  target : ExactStrings M
  maps : L.Maps M t.F
  empty : ContractibleFlags L
  pieces (a : SimplexCategory) :
    ∃ i : V a, ∃ w : M.strings a ⟶ L.strings a,
      Pieces (𝟙 (M.strings a))
        (M.atVertex i ≫ M.constants a) (w ≫ act t maps a)

namespace RelativeData

variable {L : Moves A} {t : A ⟶ C} (r : RelativeData L M t)

lemma cart :
    IsCart (k.map t) L.projection M.projection (targetMap t r.maps) := by
  refine include_cart _ _ _ _ (compare t r.maps) fun a => ?_
  let : IsExact (L.system.obj a).carrier := r.source a.unop
  let : IsExact (M.system.obj a).carrier := r.target a.unop
  obtain ⟨i,h⟩ := r.pieces a.unop
  exact cart_k (constants_act t r.maps _).symm
    (emb_act t r.maps r.emb _)
    (L.atVertex i) (M.atVertex i) rfl rfl rfl h

variable [HasZeroObject A]
include r

lemma qiso [HasZeroObject C] (h : ContractibleFlags M) : (k.map t).Qiso :=
  r.cart.horiz_iff.mpr (qiso_acyclic (acyclic r.source r.empty) (acyclic r.target h))

omit r [HasZeroObject A] in
lemma composite_zero (f : C ⟶ D) (z : ∀ x, IsZero ((t ≫ f).F.obj x)) :
    k.map t ≫ k.map f = 0 := by
  rw [← k.map_comp, k_pointed.zero z]

lemma loc [IsExact D] (f : C ⟶ D)
    (p : M.Maps (isos D) f.F) (z : ∀ x, IsZero ((t ≫ f).F.obj x))
    (s : ∀ a, (chainsMap (maps_flag f p a)).Qiso) :
    FiberSeq (k.map t) (k.map f) (.ofEq (composite_zero (t := t) f z)) := by
  refine fiber_of_cart r.cart (acyclic r.source r.empty) _
    (targetMap f p) (projection (isos D))
    (criterion f p r.target.additive exact_iso.additive s) projection_iso
    (target_square f p) _ ?_
  rw [← target_comp, target_zero _ _ z]

end RelativeData
end Moves
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
