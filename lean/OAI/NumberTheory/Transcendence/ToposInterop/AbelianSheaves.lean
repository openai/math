module

public import OAI.NumberTheory.Transcendence.ToposInterop.Sheaves
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Equivalence with Mathlib sheaves of abelian groups

As for sets in Interop. `Site.abFunctor h` is induced by taking sections
on charts; fully faithful additive, equivalence in the stable universe range.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u v

variable {S : Site.{u}}

namespace ToposInterop

scoped instance (S : Site.{u}) : Category (AbSh.{u,v} S) where
  Hom := AbSh.Hom
  id := AbSh.Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

scoped instance (S : Site.{u}) : Preadditive (AbSh.{u,v} S) where
  homGroup A B := (inferInstance : AddCommGroup (A.Hom B))
  add_comp A B C f g h := by
    refine AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x => ?_)
    exact map_add (h.app p) _ _
  comp_add _ _ _ _ _ _ := rfl

variable {C : Type u} [Category.{0} C]

scoped instance hasSheafifyAb (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{max u v} :=
  hasSheafifyEssentiallySmallSite.{_,_,_,_,max u v} J _

scoped instance wAb (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_,_,_,_,max u v} J

end ToposInterop

open scoped ToposInterop

namespace AbSh

@[implicit_reducible]
def presheaf (A : AbSh.{u,v} S) : S.Objᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj U := AddCommGrpCat.of (A.Sec U.unop)
  map f := AddCommGrpCat.ofHom (A.res (S.yonMap f.unop))
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

theorem isSheaf (A : AbSh S) : Presheaf.IsSheaf S.topology A.presheaf :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget _) A.toSh.isSheaf

@[implicit_reducible]
def toSheaf (A : AbSh.{u,v} S) {J : GrothendieckTopology S.Obj}
    (h : S.topology = J) : Sheaf J AddCommGrpCat.{max u v} :=
  ⟨A.presheaf, h ▸ A.isSheaf⟩

variable {A B : AbSh.{u,v} S}

def Hom.onPresheaf (f : A.Hom B) : A.presheaf ⟶ B.presheaf where
  app U := AddCommGrpCat.ofHom (f.onSection (S.yon U.unop))
  naturality _ _ _ := rfl

lemma Hom.bijective_onPresheaf : Function.Bijective (onPresheaf : A.Hom B → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U,y,s,rfl⟩ := A.sheets.exists_sec x
    exact congrArg (fun k : A.presheaf ⟶ B.presheaf =>
      (k.app (op U) s).app p y) h
  · intro k
    obtain ⟨f,hf⟩ := (Sh.bijective_onPresheaf (A := A.toSh)
      (B := B.toSh)).surjective (Functor.whiskerRight k (forget _))
    have hf' (U : S.Obj) (s : A.Sec U) :
        f.comp s = k.app (op U) s :=
      congrArg (fun g => g.app (op U) s) hf
    have h (p : S.pt) (a b : A.stalk p) : f p (a + b) = f p a + f p b := by
      obtain ⟨U,x,s,rfl⟩ := A.sheets.exists_sec a
      obtain ⟨V,y,i,rfl,t,rfl⟩ := A.sheets.exists_sec_over x b
      have e : f.comp (s.res i + t) = f.comp (s.res i) + f.comp t := by
        rw [hf', hf', hf']
        exact map_add (k.app (op V)).hom _ _
      exact congrArg (fun z : B.Sec V => z p y) e
    exact ⟨⟨fun p => AddMonoidHom.mk' (f p) (h p), f.map⟩,
      NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ (hf' U.unop))⟩

end AbSh

namespace Site

variable (S : Site.{u}) {J : GrothendieckTopology S.Obj}

@[implicit_reducible]
def abFunctor (h : S.topology = J) : AbSh.{u,v} S ⥤ Sheaf J AddCommGrpCat.{max u v} where
  obj A := A.toSheaf h
  map f := ⟨AbSh.Hom.onPresheaf f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma bijective_abFunctor_map (h : S.topology = J) (A B : AbSh.{u,v} S) :
    Function.Bijective ((S.abFunctor h).map : (A ⟶ B) → _) :=
  Sheaf.homEquiv.symm.bijective.comp AbSh.Hom.bijective_onPresheaf

instance (h : S.topology = J) : (S.abFunctor h).Full where
  map_surjective := (S.bijective_abFunctor_map h _ _).surjective

instance (h : S.topology = J) : (S.abFunctor h).Faithful where
  map_injective := fun e => (S.bijective_abFunctor_map h _ _).injective e

instance (h : S.topology = J) : (S.abFunctor h).Additive where
  map_add := rfl

variable (P : S.Objᵒᵖ ⥤ AddCommGrpCat.{max u v})

def unitAssocAb : P ⟶ (S.assocAb P).presheaf where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun s => Sheets.mkSec _ _ (S.abGerm_good P s))
    (fun s t => Sheets.Hom.ext (funext fun _ => funext fun x => map_add (S.abGerm P x) s t)))
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ ?_
    intro s
    exact Sheets.Hom.ext (funext fun _ => funext fun y => S.abGerm_map P f.unop y s)

instance : Presheaf.IsLocallyInjective S.topology (S.unitAssocAb P) where
  equalizerSieve_mem {U} s t e := by
    rw [S.mem_topology_iff]
    intro p x
    exact (S.abGerm_eq P x s t).mp
      (congrArg (fun a : (S.assocAb P).Sec U.unop => a p x) e)

instance : Presheaf.IsLocallySurjective S.topology (S.unitAssocAb P) where
  imageSieve_mem {U} s := by
    rw [S.mem_topology_iff]
    intro p x
    change (S.assocAb P).Sec U at s
    obtain ⟨V,y,f,e,t,h⟩ := s.good p x
    exact ⟨V,y,f,e,t, Sheets.Hom.ext h⟩

theorem w_unitAssocAb (h : S.topology = J) : J.W (S.unitAssocAb P) := by
  subst J
  exact S.topology.W_of_isLocallyBijective _

def eqvAssocAb (h : S.topology = J) (X : Sheaf J AddCommGrpCat.{max u v}) :
    X ≅ (S.assocAb X.obj).toSheaf h :=
  let f : X ⟶ (S.assocAb X.obj).toSheaf h := ⟨S.unitAssocAb X.obj⟩
  have := (J.W_sheafToPresheaf_map_iff_isIso f).mp (S.w_unitAssocAb _ h)
  asIso f

instance (h : S.topology = J) : (abFunctor.{u,max u v} S h).EssSurj where
  mem_essImage X := ⟨_, ⟨(S.eqvAssocAb h X).symm⟩⟩

instance (h : S.topology = J) : (abFunctor.{u,max u v} S h).IsEquivalence := { }

def abEquivSheaf (h : S.topology = J) : AbSh.{u,max u v} S ≌ Sheaf J AddCommGrpCat.{max u v} :=
  (S.abFunctor h).asEquivalence

end Site

namespace Site

variable (S : Site.{u}) {J : GrothendieckTopology S.Obj}
variable (h : S.topology = J) (P : S.Objᵒᵖ ⥤ AddCommGrpCat.{max u v})

def assocAbIso :
    (presheafToSheaf J _).obj P ≅ (S.assocAb P).toSheaf h :=
  ToposInterop.associatedIso _ _ (S.w_unitAssocAb P h)

lemma unit_assocAbIso :
    toSheafify J P ≫ (S.assocAbIso h P).hom.hom = S.unitAssocAb P :=
  ToposInterop.unit_associatedIso ..

end Site

end OAI.NumberTheory.Transcendence
