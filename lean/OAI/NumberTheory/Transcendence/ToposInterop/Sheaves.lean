module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Push
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Equivalence with Mathlib site sheaves

* `Site.topology`, `mem_topology_iff`: jointly surjective on our chosen points.
* `Sh.presheaf`: chart sections with their restriction maps. Always a sheaf.
* `Sh.toSheaf h` also allows giving any topology equal to the above.
* `Site.shFunctor`: fully faithful, equivalence when stalk universe ≥ site.
* `Site.unitAssocSh`: natural transformation to germ chart sections, locally
  bijective; this exhibits our concrete associated sheaf as sheafification.

Category typeclass instances under scope `OAI.NumberTheory.Transcendence.ToposInterop`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v

namespace Site

variable (S : Site)

def topology : GrothendieckTopology S.Obj where
  sieves U := {R | ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i}
  top_mem' U _ x := ⟨U,x,𝟙 U,S.map_id ..,trivial⟩
  pullback_stable' {_ _ R} f h p x := by
    obtain ⟨V,y,g,e,hg⟩ := h p (S.map f p x)
    obtain ⟨W,z,i,j,ei,_,sq⟩ := S.refine_square f g x y e.symm
    refine ⟨W,z,i,ei,show R.arrows (i ≫ f) from ?_⟩
    rw [sq]
    exact R.downward_closed hg j
  transitive' _ _ h _ k p x := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    obtain ⟨W,z,g,rfl,hg⟩ := k hf p y
    exact ⟨W,z,g ≫ f,S.map_comp ..,hg⟩

lemma mem_topology_iff {U : S.Obj} (R : Sieve U) :
    R ∈ S.topology U ↔ ∀ p (x : S.ptOver U p),
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i :=
  Iff.rfl

end Site

namespace ToposInterop

scoped instance (S : Site.{u}) : Category (Sh.{u,v} S) where
  Hom := Sh.Hom
  id A := A.sheets.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {C : Type u} [Category.{0} C]

scoped instance hasSheafifyType (J : GrothendieckTopology C) :
    HasSheafify J (Type (max u v)) :=
  hasSheafifyEssentiallySmallSite.{_,_,_,_,max u v} J _

scoped instance wType (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective (Type (max u v)) :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_,_,_,_,max u v} J

end ToposInterop

open scoped ToposInterop

variable {S : Site.{u}}

namespace Sh

@[implicit_reducible]
def presheaf (A : Sh.{u,v} S) : S.Objᵒᵖ ⥤ Type (max u v) where
  obj U := A.sheets.Sec U.unop
  map f := ↾(fun s => s.res f.unop)
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

theorem isSheaf (A : Sh S) : Presheaf.IsSheaf S.topology A.presheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R h s hs
  rw [S.mem_topology_iff] at h
  have step (p : S.pt) (x : S.ptOver U p) :
      ∃ a : A p, ∀ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) hf,
        S.map f p y = x → a = (s f hf : A.sheets.Sec V).app p y := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    refine ⟨(s f hf : A.sheets.Sec V).app p y, fun W z g hg e => ?_⟩
    obtain ⟨Z,w,i,j,rfl,rfl,sq⟩ := S.refine_square f g y z e.symm
    exact congrArg (fun t : A.sheets.Sec Z => t p w) (hs i j hf hg sq)
  choose a ha using step
  have good : A.sheets.Good a := by
    apply A.sheets.locality
    intro p x
    obtain ⟨V,y,f,e,hf⟩ := h p x
    refine ⟨V,y,f,e,(s f hf : A.sheets.Sec V).good.congr fun q z => ?_⟩
    exact (ha _ _ _ z f hf rfl).symm
  refine ⟨A.sheets.mkSec a good, ?_, fun t ht => ?_⟩
  · intro V f hf
    exact Sheets.Hom.ext (funext fun p => funext fun y => ha p _ _ y f hf rfl)
  · refine Sheets.Hom.ext (funext fun p => funext fun x => ?_)
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    exact (congrArg (fun z : A.sheets.Sec V => z p y) (ht f hf)).trans
      (ha p _ _ y f hf rfl).symm

@[implicit_reducible]
def toSheaf (A : Sh.{u,v} S) {J : GrothendieckTopology S.Obj}
    (h : S.topology = J) : Sheaf J (Type (max u v)) :=
  ⟨A.presheaf, h ▸ A.isSheaf⟩

variable {A B : Sh.{u,v} S}

def onPresheaf (f : A.Hom B) : A.presheaf ⟶ B.presheaf where
  app _ := ↾(fun s => f.comp s)
  naturality _ _ _ := rfl

theorem bijective_onPresheaf : Function.Bijective (onPresheaf : A.Hom B → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U,y,s,rfl⟩ := A.sheets.exists_sec x
    exact congrArg (fun k : A.presheaf ⟶ B.presheaf =>
      (k.app (op U) s).app p y) h
  · intro k
    refine ⟨Sheets.ofCharts (fun U => k.app (op U))
      (fun _ _ i s => k.naturality_apply i.op s), ?_⟩
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ ?_)
    intro s
    exact Sheets.ofCharts_comp ..

end Sh

namespace Site

variable (S : Site.{u}) {J : GrothendieckTopology S.Obj}

@[implicit_reducible]
def shFunctor (h : S.topology = J) : Sh.{u,v} S ⥤ Sheaf J (Type (max u v)) where
  obj A := A.toSheaf h
  map f := ⟨Sh.onPresheaf f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma bijective_shFunctor_map (h : S.topology = J) (A B : Sh.{u,v} S) :
    Function.Bijective ((S.shFunctor h).map : (A ⟶ B) → _) :=
  Sheaf.homEquiv.symm.bijective.comp Sh.bijective_onPresheaf

instance (h : S.topology = J) : (S.shFunctor h).Full where
  map_surjective := (S.bijective_shFunctor_map h _ _).surjective

instance (h : S.topology = J) : (S.shFunctor h).Faithful where
  map_injective := fun e => (S.bijective_shFunctor_map h _ _).injective e

variable (P : S.Objᵒᵖ ⥤ Type (max u v))

def unitAssocSh : P ⟶ (S.assocSh P).presheaf where
  app _ := ↾(fun s => Sheets.mkSec _ _ (S.germ_good P s))
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ ?_
    intro s
    exact Sheets.Hom.ext (funext fun _ => funext fun y => S.germ_map P f.unop y s)

instance : Presheaf.IsLocallyInjective S.topology (S.unitAssocSh P) where
  equalizerSieve_mem {U} s t e := by
    rw [S.mem_topology_iff]
    intro p x
    exact (S.germ_eq P x s t).mp
      (congrArg (fun a : (S.assocSheets P).Sec U.unop => a p x) e)

instance : Presheaf.IsLocallySurjective S.topology (S.unitAssocSh P) where
  imageSieve_mem {U} s := by
    rw [S.mem_topology_iff]
    intro p x
    change (S.assocSheets P).Sec U at s
    obtain ⟨V,y,f,e,t,h⟩ := s.good p x
    exact ⟨V,y,f,e,t, Sheets.Hom.ext h⟩

theorem w_unitAssocSh (h : S.topology = J) : J.W (S.unitAssocSh P) := by
  subst J
  exact S.topology.W_of_isLocallyBijective _

def eqvAssocSh (h : S.topology = J) (X : Sheaf J (Type (max u v))) :
    X ≅ (S.assocSh X.obj).toSheaf h :=
  let f : X ⟶ (S.assocSh X.obj).toSheaf h := ⟨S.unitAssocSh X.obj⟩
  have := (J.W_sheafToPresheaf_map_iff_isIso f).mp (S.w_unitAssocSh _ h)
  asIso f

instance (h : S.topology = J) : (shFunctor.{u,max u v} S h).EssSurj where
  mem_essImage X := ⟨_, ⟨(S.eqvAssocSh h X).symm⟩⟩

instance (h : S.topology = J) : (shFunctor.{u,max u v} S h).IsEquivalence := { }

def shEquivSheaf (h : S.topology = J) : Sh.{u,max u v} S ≌ Sheaf J (Type (max u v)) :=
  (S.shFunctor h).asEquivalence

end Site

namespace ToposInterop

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
variable {J : GrothendieckTopology C} [HasWeakSheafify J D]
variable {P : Cᵒᵖ ⥤ D}

def associatedIso (X : Sheaf J D) (η : P ⟶ X.obj) (h : J.W η) :
    (presheafToSheaf J D).obj P ≅ X := by
  have : IsIso (((sheafificationAdjunction J D).homEquiv P X).symm η) := by
    refine (J.W_sheafToPresheaf_map_iff_isIso _).mp ?_
    change J.W (sheafifyLift J η X.property)
    refine J.W.of_precomp _ _ (J.W_toSheafify P) ?_
    rw [toSheafify_sheafifyLift]
    exact h
  exact asIso (((sheafificationAdjunction J D).homEquiv P X).symm η)

lemma unit_associatedIso (X : Sheaf J D) (η : P ⟶ X.obj) (h : J.W η) :
    toSheafify J P ≫ (associatedIso X η h).hom.hom = η :=
  toSheafify_sheafifyLift J η X.property

end ToposInterop

namespace Site

variable (S : Site.{u}) {J : GrothendieckTopology S.Obj}
variable (h : S.topology = J) (P : S.Objᵒᵖ ⥤ Type (max u v))

def assocShIso :
    (presheafToSheaf J _).obj P ≅ (S.assocSh P).toSheaf h :=
  ToposInterop.associatedIso _ _ (S.w_unitAssocSh P h)

lemma unit_assocShIso :
    toSheafify J P ≫ (S.assocShIso h P).hom.hom = S.unitAssocSh P :=
  ToposInterop.unit_associatedIso ..

end Site

end OAI.NumberTheory.Transcendence
