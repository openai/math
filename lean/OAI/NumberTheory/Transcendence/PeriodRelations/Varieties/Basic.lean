module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.Tactic.FunProp
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Quasi-projective varieties over qbar as sets

Pointwise-notation convenience API. A type with a variety structure is
identified with the rational points of a chosen model scheme. Fresh types
please (or instances here), to avoid instance diamonds.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Varieties

/-- Quasi-projective variety structure over qbar (not necessarily irreducible). -/
class Var (X : Type) where
  model : SchFT qbar
  [qp : IsQuasiProjective model.π]
  [red : IsReduced model.X]
  rat : X ≃ model.ratPt

export Var (model rat)
attribute [instance] Var.qp Var.red

abbrev sch (X : Type) [Var X] := (model X).X

variable {X Y Z W : Type} [Var X] [Var Y] [Var Z] [Var W]

/-- Support. -/
def supp (x : X) : sch X := (rat x).val.support

lemma supp_injective : Function.Injective (supp (X := X)) :=
  (model X).support_injective.comp rat.injective

@[fun_prop] def Regular (f : X → Y) : Prop :=
  ∃ f' : model X ⟶ model Y, ∀ x, f'.pt (rat x) = rat (f x)

namespace Regular

variable {f : X → Y} {g : Y → Z}

/-- Arrow of models. -/
def arrow (hf : Regular f) : model X ⟶ model Y := hf.choose

/-- Arrow of schemes. -/
abbrev hom (hf : Regular f) : sch X ⟶ sch Y := hf.arrow.hom

@[simp] lemma arrow_rat (hf : Regular f) (x : X) :
    hf.arrow.pt (rat x) = rat (f x) := hf.choose_spec x

@[simp] lemma hom_supp (hf : Regular f) (x : X) :
    hf.hom (supp x) = supp (f x) :=
  congrArg (fun z => z.val.support) (hf.arrow_rat x)

lemma arrow_eq (hf : Regular f) (f' : model X ⟶ model Y)
    (h : ∀ x, f'.pt (rat x) = rat (f x)) :
    hf.arrow = f' := by
  apply SFT.Hom.ext_ratPt
  intro x
  obtain ⟨x,rfl⟩ := rat.surjective x
  rw [hf.arrow_rat, h]

@[fun_prop] theorem id : Regular (fun x : X => x) := ⟨𝟙 _, fun _ => SFT.pt_id _⟩

@[fun_prop] theorem const (y : Y) : Regular (fun _ : X => y) :=
  ⟨(model X).toBase ≫ (model Y).sectionEquiv (rat y), fun _ => by simp⟩

@[fun_prop] lemma comp (hg : Regular g) (hf : Regular f) : Regular (fun x => g (f x)) :=
  ⟨hf.arrow ≫ hg.arrow, fun _ => by rw [SFT.pt_comp, arrow_rat, arrow_rat]⟩

lemma congr (hf : Regular f) {f' : X → Y} (h : ∀ x, f x = f' x) : Regular f' :=
  funext h ▸ hf

lemma of_subsingleton [Subsingleton Y] (f : X → Y) [Nonempty Y] : Regular f :=
  (const (Classical.ofNonempty : Y) (X := X)).congr fun _ => Subsingleton.elim ..

end Regular

/-- Bundled regular map of varieties. -/
structure RegHom (X Y : Type) [Var X] [Var Y] where
  toFun : X → Y
  regular' : Regular toFun

namespace RegHom

instance : FunLike (RegHom X Y) X Y := ⟨toFun, by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl⟩

@[ext] lemma ext {f g : RegHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] lemma coe_mk (f : X → Y) (h : Regular f) : ⇑(mk f h) = f := rfl

@[fun_prop] lemma regular (f : RegHom X Y) : Regular f := f.regular'

abbrev arrow (f : RegHom X Y) := f.regular.arrow

abbrev hom (f : RegHom X Y) := f.regular.hom

def id (X : Type) [Var X] : RegHom X X := ⟨_, Regular.id⟩

def comp (g : RegHom Y Z) (f : RegHom X Y) : RegHom X Z := ⟨_, g.regular.comp f.regular⟩

def const (X : Type) [Var X] (y : Y) : RegHom X Y := ⟨_, Regular.const y⟩

variable (h : RegHom Z W) (g : RegHom Y Z) (f : RegHom X Y)

@[simp] lemma id_apply (x : X) : id X x = x := rfl

@[simp] lemma comp_apply (x : X) : g.comp f x = g (f x) := rfl

@[simp] lemma const_apply (y : Y) (x : X) : const X y x = y := rfl

@[simp] lemma id_comp : (id _).comp f = f := rfl
@[simp] lemma comp_id : f.comp (id _) = f := rfl
lemma comp_assoc : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma arrow_rat (x : X) : f.arrow.pt (rat x) = rat (f x) := f.regular.arrow_rat x
@[simp] lemma hom_supp (x : X) : f.hom (supp x) = supp (f x) := f.regular.hom_supp x

@[reassoc (attr := simp)] lemma over : f.hom ≫ (model Y).π = (model X).π := f.arrow.over

@[simp] lemma id_arrow : (id X).arrow = 𝟙 _ :=
  Regular.arrow_eq _ _ fun _ => SFT.pt_id _

@[simp] lemma comp_arrow : (g.comp f).arrow = f.arrow ≫ g.arrow :=
  Regular.arrow_eq _ _ fun _ => by rw [SFT.pt_comp, arrow_rat, arrow_rat]; rfl

@[simp] lemma id_hom : (id X).hom = 𝟙 _ := congrArg SFT.Hom.hom id_arrow

@[simp] lemma comp_hom : (g.comp f).hom = f.hom ≫ g.hom := congrArg SFT.Hom.hom (comp_arrow ..)

@[simp] lemma arrow_hom : f.arrow.hom = f.hom := rfl

lemma hom_injective : Function.Injective (hom (X := X) (Y := Y)) :=
  fun _ _ e => ext fun _ => supp_injective (by rw [← hom_supp, e, hom_supp])

lemma arrow_injective : Function.Injective (arrow (X := X) (Y := Y)) :=
  fun _ _ e => hom_injective (congrArg SFT.Hom.hom e)

/-- Bundle a model arrow. -/
def ofArrow (F : model X ⟶ model Y) : RegHom X Y :=
  ⟨fun x => rat.symm (F.pt (rat x)), F, fun _ => (rat.apply_symm_apply _).symm⟩

@[simp] lemma ofArrow_arrow (F : model X ⟶ model Y) : (ofArrow F).arrow = F :=
  Regular.arrow_eq _ _ fun _ => (rat.apply_symm_apply _).symm

@[simp] lemma ofArrow_hom (F : model X ⟶ model Y) : (ofArrow F).hom = F.hom :=
  congrArg SFT.Hom.hom (ofArrow_arrow F)

@[simp] lemma ofArrow_arrow' : ofArrow f.arrow = f := arrow_injective (ofArrow_arrow _)

end RegHom

structure RegEquiv (X Y : Type) [Var X] [Var Y] extends X ≃ Y where
  regular' : Regular toFun
  regular_inv' : Regular invFun

namespace RegEquiv

instance : EquivLike (RegEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' := by rintro ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩ rfl rfl; rfl

@[ext] lemma ext {e f : RegEquiv X Y} (h : ∀ x, e x = f x) : e = f := DFunLike.ext _ _ h

def refl (X : Type) [Var X] : RegEquiv X X := ⟨.refl _, .id, .id⟩

variable (e : RegEquiv X Y)

@[fun_prop] lemma regular : Regular e := e.regular'

def symm : RegEquiv Y X := ⟨e.toEquiv.symm, e.regular_inv', e.regular'⟩

def trans (f : RegEquiv Y Z) : RegEquiv X Z :=
  ⟨e.toEquiv.trans f.toEquiv, f.regular.comp e.regular, e.symm.regular.comp f.symm.regular⟩

def toHom : RegHom X Y := ⟨e, e.regular⟩

@[simp] lemma coe_mk (e : X ≃ Y) (he he') : ⇑(mk e he he') = e := rfl
@[simp] lemma coe_symm_mk (e : X ≃ Y) (he he') : ⇑(mk e he he').symm = e.symm := rfl

@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma coe_toEquiv : ⇑e.toEquiv = e := rfl
@[simp] lemma coe_toEquiv_symm : ⇑e.toEquiv.symm = e.symm := rfl
@[simp] lemma coe_toHom : ⇑e.toHom = e := rfl
@[simp] lemma refl_apply (x : X) : refl X x = x := rfl
@[simp] lemma symm_refl : (refl X).symm = refl X := rfl
@[simp] lemma trans_apply (f : RegEquiv Y Z) (x : X) : e.trans f x = f (e x) := rfl
@[simp] lemma symm_trans (f : RegEquiv Y Z) : (e.trans f).symm = f.symm.trans e.symm := rfl

@[simp] lemma apply_symm_apply (y : Y) : e (e.symm y) = y := e.right_inv _
@[simp] lemma symm_apply_apply (x : X) : e.symm (e x) = x := e.left_inv _

lemma bijective : Function.Bijective e := e.toEquiv.bijective
lemma injective : Function.Injective e := e.bijective.injective
lemma surjective : Function.Surjective e := e.bijective.surjective

@[simp] lemma toHom_comp_symm : e.toHom.comp e.symm.toHom = .id Y := RegHom.ext e.apply_symm_apply
@[simp] lemma symm_comp_toHom : e.symm.toHom.comp e.toHom = .id X := RegHom.ext e.symm_apply_apply

def arrowIso : model X ≅ model Y where
  hom := e.toHom.arrow
  inv := e.symm.toHom.arrow
  hom_inv_id := by rw [← RegHom.comp_arrow, symm_comp_toHom, RegHom.id_arrow]
  inv_hom_id := by rw [← RegHom.comp_arrow, toHom_comp_symm, RegHom.id_arrow]

instance : IsIso e.toHom.arrow := e.arrowIso.isIso_hom
instance : IsIso e.toHom.hom := inferInstanceAs (IsIso e.toHom.arrow.hom)

end RegEquiv

section OfEquiv

variable {V : Type}

/-- Transport along an equivalence. -/
@[implicit_reducible] def Var.ofEquiv (e : V ≃ X) : Var V := ⟨model X, e.trans rat⟩

def RegEquiv.ofEquiv (e : V ≃ X) : letI := Var.ofEquiv e; RegEquiv V X := by
  letI := Var.ofEquiv e
  exact ⟨e, ⟨𝟙 _, fun _ => SFT.pt_id _⟩, ⟨𝟙 _, fun y =>
    (SFT.pt_id _).trans (congrArg rat (e.apply_symm_apply y)).symm⟩⟩

end OfEquiv

/-- Zariski open. -/
def ZOpen (s : Set X) : Prop := ∃ t : Set (sch X), IsOpen t ∧ supp ⁻¹' t = s

/-- Zariski closed. -/
def ZClosed (s : Set X) : Prop := ∃ t : Set (sch X), IsClosed t ∧ supp ⁻¹' t = s

/-- Zariski locally closed. Typeclass to enable variety structure inference on `↥s`.
Use `↥s` or `Subtype` notation? See `Varieties.Subtype`. -/
class ZLoc (s : Set X) : Prop where
  exists_lc : ∃ t : Set (sch X), IsLocallyClosed t ∧ supp ⁻¹' t = s

section
variable {s t : Set X}

theorem ZOpen.loc (h : ZOpen s) : ZLoc s := by
  rcases h with ⟨_,h,rfl⟩; exact ⟨⟨_, h.isLocallyClosed, rfl⟩⟩

theorem ZClosed.loc (h : ZClosed s) : ZLoc s := by
  rcases h with ⟨_,h,rfl⟩; exact ⟨⟨_, h.isLocallyClosed, rfl⟩⟩

theorem ZOpen.compl (h : ZOpen s) : ZClosed sᶜ := by
  rcases h with ⟨_,h,rfl⟩; exact ⟨_, h.isClosed_compl, rfl⟩

theorem ZClosed.compl (h : ZClosed s) : ZOpen sᶜ := by
  rcases h with ⟨_,h,rfl⟩; exact ⟨_, h.isOpen_compl, rfl⟩

namespace ZOpen

theorem univ : ZOpen (Set.univ : Set X) := ⟨_, isOpen_univ, rfl⟩

theorem empty : ZOpen (∅ : Set X) := ⟨_, isOpen_empty, rfl⟩

theorem union (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∪ t) := by
  rcases hs with ⟨_,hs,rfl⟩
  rcases ht with ⟨_,ht,rfl⟩
  exact ⟨_, hs.union ht, rfl⟩

theorem inter (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ∩ t) := by
  rcases hs with ⟨_,hs,rfl⟩
  rcases ht with ⟨_,ht,rfl⟩
  exact ⟨_, hs.inter ht, rfl⟩

theorem preimage (hs : ZOpen s) {f : Y → X} (hf : Regular f) : ZOpen (f ⁻¹' s) := by
  rcases hs with ⟨_,hs,rfl⟩
  refine ⟨_, hs.preimage hf.hom.continuous, ?_⟩
  ext y
  simp only [Set.mem_preimage, Regular.hom_supp]

end ZOpen

namespace ZClosed

theorem univ : ZClosed (Set.univ : Set X) := ⟨_, isClosed_univ, rfl⟩

theorem empty : ZClosed (∅ : Set X) := ⟨_, isClosed_empty, rfl⟩

theorem union (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∪ t) := by
  rcases hs with ⟨_,hs,rfl⟩
  rcases ht with ⟨_,ht,rfl⟩
  exact ⟨_, hs.union ht, rfl⟩

theorem inter (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∩ t) := by
  rcases hs with ⟨_,hs,rfl⟩
  rcases ht with ⟨_,ht,rfl⟩
  exact ⟨_, hs.inter ht, rfl⟩

theorem preimage (hs : ZClosed s) {f : Y → X} (hf : Regular f) : ZClosed (f ⁻¹' s) := by
  rcases hs with ⟨_,hs,rfl⟩
  refine ⟨_, hs.preimage hf.hom.continuous, ?_⟩
  ext y
  simp only [Set.mem_preimage, Regular.hom_supp]

end ZClosed

theorem ZOpen.iUnion {ι : Sort*} {s : ι → Set X}
    (h : ∀ i, ZOpen (s i)) : ZOpen (⋃ i, s i) := by
  choose t ht e using h
  exact ⟨_, isOpen_iUnion ht, by simp_rw [Set.preimage_iUnion, e]⟩

theorem ZOpen.iInter {ι : Sort*} [Finite ι] {s : ι → Set X}
    (h : ∀ i, ZOpen (s i)) : ZOpen (⋂ i, s i) := by
  choose t ht e using h
  exact ⟨_, isOpen_iInter_of_finite ht, by simp_rw [Set.preimage_iInter, e]⟩

theorem ZClosed.iInter {ι : Sort*} {s : ι → Set X}
    (h : ∀ i, ZClosed (s i)) : ZClosed (⋂ i, s i) := by
  choose t ht e using h
  exact ⟨_, isClosed_iInter ht, by simp_rw [Set.preimage_iInter, e]⟩

theorem ZClosed.iUnion {ι : Sort*} [Finite ι] {s : ι → Set X}
    (h : ∀ i, ZClosed (s i)) : ZClosed (⋃ i, s i) := by
  choose t ht e using h
  exact ⟨_, isClosed_iUnion_of_finite ht, by simp_rw [Set.preimage_iUnion, e]⟩

theorem ZClosed.singleton (x : X) : ZClosed ({x} : Set X) :=
  ⟨_, SFT.ratPt_closed (rat x), Set.ext fun _ => supp_injective.eq_iff⟩

theorem ZClosed.finite (h : s.Finite) : ZClosed s := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact .empty
  | @insert a s _ _ ih => exact (singleton a).union ih

theorem ZLoc.inter (hs : ZLoc s) (ht : ZLoc t) : ZLoc (s ∩ t) := by
  rcases hs with ⟨_,hs,rfl⟩
  rcases ht with ⟨_,ht,rfl⟩
  exact ⟨⟨_, hs.inter ht, rfl⟩⟩

theorem ZLoc.preimage (hs : ZLoc s) {f : Y → X} (hf : Regular f) : ZLoc (f ⁻¹' s) := by
  rcases hs with ⟨_,hs,rfl⟩
  refine ⟨⟨_, hs.preimage hf.hom.continuous, ?_⟩⟩
  ext y
  simp only [Set.mem_preimage, Regular.hom_supp]

end

open CategoryTheory.Limits

lemma separated (X : Type) [Var X] : (sch X).IsSeparated := by
  constructor
  rw [← terminal.comp_from (model X).π]
  infer_instance

theorem ZClosed.equal {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    ZClosed {x | f x = g x} := by
  have := separated Y
  refine ⟨_, (equalizer.ι hf.hom hg.hom).isClosedEmbedding.isClosed_range, ?_⟩
  ext x
  constructor
  · rintro ⟨y,hy⟩
    apply supp_injective
    rw [← hf.hom_supp, ← hg.hom_supp, ← hy, ← Scheme.Hom.comp_apply, equalizer.condition,
      Scheme.Hom.comp_apply]
  · intro (h : f x = g x)
    have e : (rat x).val.hom ≫ hf.hom = (rat x).val.hom ≫ hg.hom :=
      congrArg (fun z => z.val.hom) <| show hf.arrow.pt (rat x) = hg.arrow.pt (rat x) by
        rw [hf.arrow_rat, hg.arrow_rat, h]
    refine ⟨equalizer.lift (rat x).val.hom e default, ?_⟩
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
    exact congrArg (rat x).val.hom (Subsingleton.elim ..)

theorem ZOpen.ne {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    ZOpen {x | f x ≠ g x} :=
  (ZClosed.equal hf hg).compl

section
theorem base_qp : IsQuasiProjective (𝟙 (Sp qbar)) := .of_isImmersion _

instance instVarUnit : Var Unit :=
  have : IsQuasiProjective (SFT.base (Sp qbar)).π :=
    base_qp
  have : IsReduced (SFT.base (Sp qbar)).X := inferInstanceAs (AlgebraicGeometry.IsReduced (Sp qbar))
  letI : Unique (SFT.base (Sp qbar) ⟶ SFT.base (Sp qbar)) := ⟨⟨𝟙 _⟩,fun _ => Subsingleton.elim ..⟩
  ⟨SFT.base (Sp qbar),
    (Equiv.equivPUnit _).symm.trans (SFT.sectionEquiv _).symm⟩

theorem model_unit : model Unit = SFT.base (Sp qbar) := rfl

theorem unit_hom (f : RegHom X Unit) : f.hom = (model X).π :=
  (Category.comp_id f.hom).symm.trans f.over

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Varieties
