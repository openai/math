module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-!
# The site of smooth schemes

We work on the site of smooth separated schemes of finite type
over a field. For simplicity we use fields in universe 0.

`SmFT k`: objects `A` have `A.toSFT : SchFT k`, `A.X`, `A.π`;
morphisms `f` have `f.base` the SFT map. Use the latter, e.g.
`f.base.hom`, `f.base.over` for scheme-level operations.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Smooth, separated schemes of finite type over k. -/
structure SmFT (k : Type) [Field k] extends SFT (Sp k) where
  [smooth : Smooth π]

namespace SmFT

attribute [instance] smooth

variable {k : Type} [Field k] {A B C D : SmFT k}

structure Hom (A B : SmFT k) where
  base : A.toSFT ⟶ B.toSFT

lemma Hom.base_injective : Function.Injective (base : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl

instance : Category (SmFT k) where
  Hom := Hom
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.base ≫ g.base⟩
  id_comp _ := Hom.base_injective (Category.id_comp _)
  comp_id _ := Hom.base_injective (Category.comp_id _)
  assoc _ _ _ := Hom.base_injective (Category.assoc _ _ _)

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : f.base = g.base) : f = g :=
  Hom.base_injective h

@[simp] lemma id_base : (𝟙 A : A ⟶ A).base = 𝟙 _ := rfl

@[simp] lemma comp_base (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).base = f.base ≫ g.base := rfl

@[implicit_reducible] def forget (k : Type) [Field k] : SmFT k ⥤ SchFT k where
  obj := toSFT
  map := Hom.base
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma forget_obj : (forget k).obj A = A.toSFT := rfl
@[simp] lemma forget_map (f : A ⟶ B) : (forget k).map f = f.base := rfl

instance : (forget k).Faithful where
  map_injective h := Hom.ext h

instance : (forget k).Full where
  map_surjective := fun f => ⟨⟨f⟩, rfl⟩

instance (f : A ⟶ B) [IsIso f] : IsIso f.base :=
  inferInstanceAs (IsIso ((forget k).map f))

@[simp] lemma inv_base (f : A ⟶ B) [IsIso f] : (inv f).base = inv f.base :=
  (forget k).map_inv f

@[reassoc (attr := simp)] lemma hom_inv_base (e : A ≅ B) :
    e.hom.base ≫ e.inv.base = 𝟙 _ := congrArg Hom.base e.hom_inv_id
@[reassoc (attr := simp)] lemma inv_hom_base (e : A ≅ B) :
    e.inv.base ≫ e.hom.base = 𝟙 _ := congrArg Hom.base e.inv_hom_id

lemma isIso_of_base (f : A ⟶ B) [IsIso f.base] : IsIso f :=
  ⟨⟨⟨inv f.base⟩, Hom.ext (IsIso.hom_inv_id _), Hom.ext (IsIso.inv_hom_id _)⟩⟩

def isoMk (e : A.toSFT ≅ B.toSFT) : A ≅ B where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

@[simp] lemma isoMk_hom_base (e : A.toSFT ≅ B.toSFT) :
    (isoMk e).hom.base = e.hom := rfl
@[simp] lemma isoMk_inv_base (e : A.toSFT ≅ B.toSFT) :
    (isoMk e).inv.base = e.inv := rfl

/-! ## Terminal and product -/

@[implicit_reducible] def base (k : Type) [Field k] : SmFT k where
  toSFT := SFT.base _
  smooth := inferInstanceAs (Smooth (𝟙 _))

def toBase (A : SmFT k) : A ⟶ base k := ⟨A.toSFT.toBase⟩

@[simp] lemma base_toSFT : (base k).toSFT = SFT.base _ := rfl
@[simp] lemma toBase_base : A.toBase.base = A.toSFT.toBase := rfl

instance : Subsingleton (A ⟶ base k) :=
  ⟨fun _ _ => Hom.ext ((SFT.hom_base _).trans (SFT.hom_base _).symm)⟩

@[reassoc (attr := simp)] lemma comp_toBase (f : A ⟶ B) :
    f ≫ B.toBase = A.toBase := Subsingleton.elim _ _

def isTerminal (k : Type) [Field k] : IsTerminal (base k) :=
  .ofUniqueHom toBase (fun _ _ => Subsingleton.elim _ _)

@[implicit_reducible] def prod (A B : SmFT k) : SmFT k where
  toSFT := A.toSFT.prod B.toSFT
  smooth := inferInstanceAs (Smooth (pullback.fst A.π B.π ≫ A.π))

@[simp] lemma prod_toSFT : (A.prod B).toSFT = A.toSFT.prod B.toSFT := rfl

def fst (A B : SmFT k) : A.prod B ⟶ A := ⟨SFT.fst _ _⟩
def snd (A B : SmFT k) : A.prod B ⟶ B := ⟨SFT.snd _ _⟩
def pair (f : A ⟶ B) (g : A ⟶ C) : A ⟶ B.prod C := ⟨SFT.pair f.base g.base⟩
def prodMap (f : A ⟶ B) (g : C ⟶ D) : A.prod C ⟶ B.prod D :=
  ⟨SFT.prodMap f.base g.base⟩

@[simp] lemma fst_base : (fst A B).base = SFT.fst A.toSFT B.toSFT := rfl
@[simp] lemma snd_base : (snd A B).base = SFT.snd A.toSFT B.toSFT := rfl
@[simp] lemma pair_base (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).base = SFT.pair f.base g.base := rfl
@[simp] lemma prodMap_base (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).base = SFT.prodMap f.base g.base := rfl

lemma prod_ext {f g : A ⟶ B.prod C} (h₁ : f ≫ fst _ _ = g ≫ fst _ _)
    (h₂ : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
  Hom.ext <| SFT.prod_ext (congrArg Hom.base h₁) (congrArg Hom.base h₂)

variable {E : SmFT k}

@[reassoc (attr := simp)] theorem pair_fst (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ fst _ _ = f :=
  Hom.ext (SFT.pair_fst ..)

@[reassoc (attr := simp)] theorem pair_snd (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ snd _ _ = g :=
  Hom.ext (SFT.pair_snd ..)

@[simp] theorem pair_fst_snd (A B : SmFT k) : pair (fst A B) (snd A B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem comp_pair (f : A ⟶ B) (g : B ⟶ C) (h : B ⟶ D) :
    f ≫ pair g h = pair (f ≫ g) (f ≫ h) := by
  apply prod_ext <;> simp

def prodIsLimit (A B : SmFT k) :
    IsLimit (BinaryFan.mk (fst A B) (snd A B)) :=
  BinaryFan.IsLimit.mk _ pair pair_fst pair_snd
    (fun _ _ _ h k => prod_ext (h.trans (pair_fst _ _).symm) (k.trans (pair_snd _ _).symm))

@[reassoc (attr := simp)] theorem prodMap_fst (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ fst _ _ = fst _ _ ≫ f := pair_fst _ _

@[reassoc (attr := simp)] theorem prodMap_snd (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ snd _ _ = snd _ _ ≫ g := pair_snd _ _

@[simp] theorem prodMap_id (A B : SmFT k) : prodMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem prodMap_comp {F : SmFT k} (f : A ⟶ B) (f' : B ⟶ C)
    (g : D ⟶ E) (g' : E ⟶ F) :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' := by
  apply prod_ext <;> simp

@[implicit_reducible] def prodFunctor (k : Type) [Field k] : SmFT k × SmFT k ⥤ SmFT k where
  obj A := A.1.prod A.2
  map f := prodMap f.1 f.2
  map_id _ := prodMap_id _ _
  map_comp _ _ := prodMap_comp _ _ _ _

@[simp] lemma prodFunctor_obj (A : SmFT k × SmFT k) :
    (prodFunctor k).obj A = A.1.prod A.2 := rfl

@[simp] lemma prodFunctor_map {A B : SmFT k × SmFT k} (f : A ⟶ B) :
    (prodFunctor k).map f = prodMap f.1 f.2 := rfl

@[simps hom inv] def prodIso (e : A ≅ B) (d : C ≅ D) : A.prod C ≅ B.prod D where
  hom := prodMap e.hom d.hom
  inv := prodMap e.inv d.inv
  hom_inv_id := by rw [← prodMap_comp, e.hom_inv_id, d.hom_inv_id, prodMap_id]
  inv_hom_id := by rw [← prodMap_comp, e.inv_hom_id, d.inv_hom_id, prodMap_id]

instance (f : A ⟶ B) (g : C ⟶ D) [IsIso f] [IsIso g] : IsIso (prodMap f g) :=
  (prodIso (asIso f) (asIso g)).isIso_hom

/-! ## Base change -/

variable {L M : Type} [Field L] [Field M]
  (u : Sp L ⟶ Sp k)

@[implicit_reducible] def baseChange (A : SmFT k) (u : Sp L ⟶ Sp k) : SmFT L where
  toSFT := A.toSFT.baseChange u
  smooth := inferInstanceAs (Smooth (pullback.snd A.π u))

@[simp] lemma baseChange_toSFT : (A.baseChange u).toSFT = A.toSFT.baseChange u := rfl

def Hom.baseChange (f : A ⟶ B) (u : Sp L ⟶ Sp k) : A.baseChange u ⟶ B.baseChange u :=
  ⟨f.base.baseChange u⟩

@[simp] lemma baseChange_base (f : A ⟶ B) : (f.baseChange u).base = f.base.baseChange u := rfl

@[simp] lemma baseChange_id : Hom.baseChange (𝟙 A) u = 𝟙 _ := Hom.ext SFT.baseChange_id

@[simp] lemma baseChange_comp (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).baseChange u = f.baseChange u ≫ g.baseChange u :=
  Hom.ext (SFT.baseChange_comp ..)

@[implicit_reducible] def baseChangeFunctor : SmFT k ⥤ SmFT L where
  obj A := A.baseChange u
  map f := f.baseChange u
  map_id _ := baseChange_id u
  map_comp _ _ := baseChange_comp ..

@[simp] lemma baseChangeFunctor_obj : (baseChangeFunctor u).obj A = A.baseChange u := rfl
@[simp] lemma baseChangeFunctor_map (f : A ⟶ B) :
    (baseChangeFunctor u).map f = f.baseChange u := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (f.baseChange u) :=
  inferInstanceAs (IsIso ((baseChangeFunctor u).map f))

def baseChangeBaseIso : (base k).baseChange u ≅ base L := isoMk (SFT.baseChangeBaseIso u)

@[simp] lemma baseChangeBaseIso_hom_base :
    (baseChangeBaseIso u).hom.base = (SFT.baseChangeBaseIso u).hom := rfl
@[simp] lemma baseChangeBaseIso_inv_base :
    (baseChangeBaseIso u).inv.base = (SFT.baseChangeBaseIso u).inv := rfl

def baseChangeProdIso (A B : SmFT k) (u : Sp L ⟶ Sp k) :
    (A.prod B).baseChange u ≅ (A.baseChange u).prod (B.baseChange u) :=
  isoMk (SFT.baseChangeProdIso A.toSFT B.toSFT u)

@[simp] lemma baseChangeProdIso_hom_base :
    (baseChangeProdIso A B u).hom.base = (SFT.baseChangeProdIso A.toSFT B.toSFT u).hom := rfl
@[simp] lemma baseChangeProdIso_inv_base :
    (baseChangeProdIso A B u).inv.base = (SFT.baseChangeProdIso A.toSFT B.toSFT u).inv := rfl

@[reassoc (attr := simp)] lemma baseChangeProdIso_hom_fst (A B : SmFT k) (u : Sp L ⟶ Sp k) :
    (baseChangeProdIso A B u).hom ≫ fst _ _ = (fst A B).baseChange u := by apply Hom.ext; simp

@[reassoc (attr := simp)] lemma baseChangeProdIso_hom_snd (A B : SmFT k) (u : Sp L ⟶ Sp k) :
    (baseChangeProdIso A B u).hom ≫ snd _ _ = (snd A B).baseChange u := by apply Hom.ext; simp

@[reassoc (attr := simp)] lemma baseChangeProdIso_inv_fst (A B : SmFT k) (u : Sp L ⟶ Sp k) :
    (baseChangeProdIso A B u).inv ≫ (fst A B).baseChange u = fst _ _ := by apply Hom.ext; simp

@[reassoc (attr := simp)] lemma baseChangeProdIso_inv_snd (A B : SmFT k) (u : Sp L ⟶ Sp k) :
    (baseChangeProdIso A B u).inv ≫ (snd A B).baseChange u = snd _ _ := by apply Hom.ext; simp

lemma baseChangeProdIso_naturality (f : A ⟶ B) (g : C ⟶ D) (u : Sp L ⟶ Sp k) :
    (prodMap f g).baseChange u ≫ (baseChangeProdIso _ _ _).hom =
    (baseChangeProdIso _ _ _).hom ≫ prodMap (f.baseChange u) (g.baseChange u) :=
  Hom.ext (SFT.baseChangeProdIso_naturality ..)

def baseChangeIdIso (k : Type) [Field k] :
    baseChangeFunctor (𝟙 (Sp k)) ≅ 𝟭 (SmFT k) :=
  NatIso.ofComponents (fun A => isoMk (SFT.baseChangeIdIso A.toSFT))
    (fun f => Hom.ext (SFT.baseChangeIdIso_naturality f.base))

@[simp] lemma baseChangeIdIso_hom_base :
    ((baseChangeIdIso k).hom.app A).base = (SFT.baseChangeIdIso A.toSFT).hom := rfl
@[simp] lemma baseChangeIdIso_inv_base :
    ((baseChangeIdIso k).inv.app A).base = (SFT.baseChangeIdIso A.toSFT).inv := rfl

variable (v : Sp M ⟶ Sp L) (w : Sp M ⟶ Sp k)

/-- Arguments in order of applying base change (u then v). -/
def baseChangeCompIso (h : v ≫ u = w) :
    baseChangeFunctor u ⋙ baseChangeFunctor v ≅ baseChangeFunctor w :=
  NatIso.ofComponents (fun A => isoMk (SFT.baseChangeCompIso A.toSFT v u w h))
    (fun f => Hom.ext (SFT.baseChangeCompIso_naturality _ _ _ h f.base))

@[simp] lemma baseChangeCompIso_hom_base (h) :
    ((baseChangeCompIso u v w h).hom.app A).base =
      (SFT.baseChangeCompIso A.toSFT v u w h).hom := rfl
@[simp] lemma baseChangeCompIso_inv_base (h) :
    ((baseChangeCompIso u v w h).inv.app A).base =
      (SFT.baseChangeCompIso A.toSFT v u w h).inv := rfl


end SmFT
end OAI.NumberTheory.Transcendence
