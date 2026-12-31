module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Limits.Final.Type

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


/-!
# Comparison maps of displays across bases

Needed only in intrinsic recovery, rather than developing the ordinary theory
with cross-base generality. Includes dense subsite criterion.
-/

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]

/-- Like a DisplayMap, allowing base change of name. -/
structure View (e : Retag k l) (D : Display k) (E : Display l) where
  data (X : D.Test) : E.Obj (e.obj X.base)
  map' {X Y : D.Test} (f : X ⟶ Y) :
    (⟨_, data X⟩ : E.Test) ⟶ (⟨_, data Y⟩ : E.Test)
  id' (X : D.Test) : map' (𝟙 X) = 𝟙 _
  comp' {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) : map' (f ≫ g) = map' f ≫ map' g
  base' {X Y : D.Test} (f : X ⟶ Y) : baseMap (map' f) = e.map (baseMap f)

variable {e : Retag k l} {e' : Retag l m}
  {D : Display k} {E : Display l} {E' : Display m} {X Y Z : D.Test}

namespace View
variable (F : View e D E)

abbrev obj (X : D.Test) : E.Test := ⟨_, F.data X⟩

abbrev map (f : X ⟶ Y) : F.obj X ⟶ F.obj Y := F.map' f

@[simp] theorem map_id (X : D.Test) : F.map (𝟙 X) = 𝟙 _ := F.id' X

@[simp] theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g := F.comp' ..

@[simp] theorem base_map (f : X ⟶ Y) : baseMap (F.map f) = e.map (baseMap f) := F.base' f

def functor : D.Test ⥤ E.Test where
  obj := F.obj
  map := F.map

def comp (G : View e' E E') : View (e.trans e') D E' where
  data X := G.data (F.obj X)
  map' f := G.map (F.map f)
  id' _ := by simp
  comp' _ _ := by simp
  base' _ := by rw [G.base_map, F.base_map, e.trans_map]

end View

class IsSiteView (F : View e D E) : Prop where
  vflat {X Y : D.Test} {f : X ⟶ Y} : VFlat f → VFlat (F.map f)

instance (priority := low) (F : View e D E) [IsPrest E] : IsSiteView F where
  vflat h := ⟨IsPrest.cartesian _, by rw [F.base_map]; exact h.flat⟩

namespace View
variable (F : View e D E) [IsSite D] [IsSite E]

theorem pull_mem {S : Sieve (F.obj X)} (hs : S ∈ E.J (F.obj X)) :
    S.functorPullback F.functor ∈ D.J X := by
  refine pull_mem_of_basic F.functor ?_ hs
  intro X c
  have lift : ∀ (U : c.ι → Aff l) (g : ∀ i, U i ⟶ e.obj X.base), AffBasic g →
      ∃ (T : c.ι → Aff k) (p : ∀ i, T i ⟶ X.base), AffBasic p ∧
        ∀ i, ∃ q, e.map (p i) = q ≫ g i := by
    intro U
    obtain ⟨T, rfl⟩ : ∃ T, U = fun i => e.obj (T i) :=
      ⟨fun i => e.symm.obj (U i), (funext fun _ => e.obj_symm_obj _).symm⟩
    intro g h
    exact ⟨T, fun i => e.pull (g i), h, fun i => ⟨𝟙 _, by rw [e.map_pull, Category.id_comp]⟩⟩
  obtain ⟨T,p,h,hg⟩ := lift _ _ c.basic
  let d := BasicCover.lift X h
  apply d.covering.sieve
  intro i
  change Sieve.ofArrows c.Y c.f (F.map _)
  obtain ⟨q,hq⟩ := hg i
  have eq : baseMap (F.map (d.f i)) = q ≫ baseMap (c.f i) := by
    erw [F.base_map, ← hq, BasicCover.base_lift]
    rfl
  obtain ⟨_,eq,_⟩ := (c.cartesian i).exists_lift _ _ eq
  exact (Sieve.mem_ofArrows_iff ..).mpr ⟨i, _, eq.symm⟩

instance : F.functor.IsCocontinuous D.J E.J := ⟨F.pull_mem⟩

theorem comapLocally {Q : ∀ ⦃Y⦄, (Y ⟶ F.obj X) → Prop} (h : Locally (F.obj X) Q) :
    Locally X (fun _ f => Q (F.map f)) :=
  Locally.of_sieve (F.pull_mem h) (fun _ _ hf => Locally.holds hf)

end View

namespace View
variable (F : View e D E) [IsSiteView F]

theorem vflat {f : X ⟶ Y} (h : VFlat f) : VFlat (F.map f) := IsSiteView.vflat h

instance (G : View e' E E') [IsSiteView G] : IsSiteView (F.comp G) where
  vflat h := G.vflat (F.vflat h)

variable [IsSite D]

def mapBasic (c : BasicCover X) : BasicCover (F.obj X) where
  ι := c.ι
  Y i := F.obj (c.Y i)
  f i := F.map (c.f i)
  cartesian i := (F.vflat (c.vflat i)).cartesian
  basic := by simp only [F.base_map]; exact c.basic

instance : F.functor.IsContinuous D.J E.J := by
  refine continuous_of_basic _ (fun _ c => (F.mapBasic c).covering) ?_
  intro _ _ _ _ p q f g _ hg h
  change IsPullback (F.map p) (F.map q) (F.map f) (F.map g)
  apply isPullback_cartesian (F.vflat hg).cartesian
    (F.vflat (hg.baseChange h)).cartesian
  · rw [← F.map_comp, ← F.map_comp, h.w]
  · simp only [F.base_map]
    exact (hg.base_square h).map e.functor

theorem push_mem {S : Sieve X} (hs : S ∈ D.J X) :
    S.functorPushforward F.functor ∈ E.J (F.obj X) :=
  push_mem_of_basic F.functor (fun _ c => (F.mapBasic c).covering) hs

theorem mapLocally {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (h : Locally X P)
    {Q : ∀ ⦃Y⦄, (Y ⟶ F.obj X) → Prop}
    (h' : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → ∀ ⦃Z⦄ (g : Z ⟶ F.obj Y), Q (g ≫ F.map f)) :
    Locally (F.obj X) Q := by
  refine Locally.of_sieve (F.push_mem h) ?_
  rintro Z f ⟨Y,g,a,hg,rfl⟩
  exact h' _ (Locally.holds hg) a

theorem isSheaf {A : Type*} [Category* A] {G : E.Testᵒᵖ ⥤ A}
    (hG : Presheaf.IsSheaf E.J G) :
    Presheaf.IsSheaf D.J (F.functor.op ⋙ G) :=
  F.functor.op_comp_isSheaf D.J E.J ⟨G, hG⟩

abbrev restrictSheaf (A : Type*) [Category* A] : Sheaf E.J A ⥤ Sheaf D.J A :=
  F.functor.sheafPushforwardContinuous A D.J E.J

end View

/-- Local equivalence criterion: any target test covered by maps from the image,
maps between images locally from source maps, equality reflected locally. -/
class IsDenseView (F : View e D E) : Prop extends IsSiteView F where
  cover (Y : E.Test) : Locally Y (fun Z f => ∃ (X : D.Test)
      (g : Z ⟶ F.obj X) (h : F.obj X ⟶ Y), g ≫ h = f)
  full {X Y : D.Test} (f : F.obj X ⟶ F.obj Y) :
    Locally X (fun Z g => ∃ h : Z ⟶ Y, F.map h = F.map g ≫ f)
  faithful {X Y : D.Test} (f g : X ⟶ Y) :
    F.map f = F.map g → Locally X (fun _ h => h ≫ f = h ≫ g)

namespace View

variable (F : View e D E) [IsDenseView F]

theorem hit (Y : E.Test) : Locally Y (fun Z f => ∃ (X : D.Test)
    (g : Z ⟶ F.obj X) (h : F.obj X ⟶ Y), g ≫ h = f) :=
  IsDenseView.cover (F := F) _

variable [IsSite D] [IsSite E]

instance : F.functor.IsDenseSubsite D.J E.J where
  isCoverDense' := by
    constructor
    intro Y
    refine E.J.superset_covering ?_ (F.hit Y)
    intro Z f hf
    obtain ⟨X, g, h, e⟩ := Locally.holds hf
    exact ⟨⟨X, g, h, e⟩⟩
  isLocallyFull' := by
    constructor
    intro X Y f
    apply F.push_mem
    exact D.J.superset_covering (fun _ _ h => Locally.holds h) (IsDenseView.full (F := F) f)
  isLocallyFaithful' := by
    constructor
    intro X Y f g e
    apply F.push_mem
    exact D.J.superset_covering (fun _ _ h => Locally.holds h)
      (IsDenseView.faithful (F := F) f g e)
  functorPushforward_mem_iff := by
    intro X S
    refine ⟨fun hs => D.J.transitive (F.pull_mem hs) _ ?_, F.push_mem⟩
    rintro Y f ⟨Z, g, h, hg, (e : F.map f = h ≫ F.map g)⟩
    refine D.J.transitive (IsDenseView.full (F := F) h) _ ?_
    intro W i hi
    obtain ⟨j, ej⟩ := Locally.holds hi
    have eq : F.map (i ≫ f) = F.map (j ≫ g) := by
      erw [F.map_comp, F.map_comp, ej, e, Category.assoc]
      rfl
    refine D.J.superset_covering ?_ (IsDenseView.faithful _ _ eq)
    intro V v hv
    change S ((v ≫ i) ≫ f)
    rw [Category.assoc, Locally.holds hv]
    exact S.downward_closed (S.downward_closed hg j) v

theorem restrictSheaf_isEquivalence (A : Type*) [Category* A]
    [Limits.HasLimitsOfSize.{1,1} A] : (F.restrictSheaf A).IsEquivalence := by
  unfold restrictSheaf
  infer_instance

instance [IsSite E'] (G : View e' E E') [IsDenseView G] : IsDenseView (F.comp G) where
  cover Y := by
    refine (G.hit Y).bind ?_
    rintro Z f ⟨X, g, h, rfl⟩
    have hh : Locally (G.obj X) (fun Z f => ∃ (T : D.Test) (i : Z ⟶ G.obj (F.obj T))
        (j : G.obj (F.obj T) ⟶ G.obj X), i ≫ j = f) := by
      refine G.mapLocally (F.hit X) ?_
      rintro W p ⟨T, i, j, rfl⟩ V v
      exact ⟨T, v ≫ G.map i, G.map j, by rw [G.map_comp, Category.assoc]⟩
    refine (hh.pull g).mono ?_
    rintro W p ⟨T, i, j, e⟩
    have e' : i ≫ j ≫ h = p ≫ g ≫ h := by rw [← Category.assoc, e, Category.assoc]
    exact ⟨T, i, j ≫ h, e'⟩
  full := by
    intro X Y f
    change G.obj (F.obj X) ⟶ G.obj (F.obj Y) at f
    refine (F.comapLocally (IsDenseView.full f)).bind ?_
    rintro Z g ⟨h, e⟩
    refine (IsDenseView.full h).mono ?_
    rintro W i ⟨j, ej⟩
    refine ⟨j, ?_⟩
    change G.map (F.map j) = G.map (F.map (i ≫ g)) ≫ f
    rw [ej, G.map_comp, e, F.map_comp, G.map_comp, Category.assoc]
  faithful := by
    intro X Y f g e
    refine (F.comapLocally (IsDenseView.faithful (F := G) (F.map f) (F.map g) e)).bind ?_
    intro Z h e'
    rw [← F.map_comp, ← F.map_comp] at e'
    exact (IsDenseView.faithful _ _ e').mono (fun _ _ q => by rw [Category.assoc, q, Category.assoc])

theorem whiskerLeft_bijective {A : Type*} [Category* A] (P Q : E.Testᵒᵖ ⥤ A)
    (h : Presheaf.IsSheaf E.J Q) :
    Function.Bijective (Functor.whiskerLeft F.functor.op : (P ⟶ Q) → _) := by
  have := Functor.IsDenseSubsite.isCoverDense D.J E.J F.functor
  have := Functor.IsDenseSubsite.isLocallyFull D.J E.J F.functor
  exact F.functor.whiskerLeft_obj_map_bijective_of_isCoverDense E.J _ _ h

theorem sections_bijective (P : E.Testᵒᵖ ⥤ Type*) (h : Presheaf.IsSheaf E.J P) :
    Function.Bijective (F.functor.op.sectionsPrecomp (P := P)) :=
  ((F.functor.op ⋙ P).sectionsEquivHom PUnit).symm.bijective.comp
    ((F.whiskerLeft_bijective ((Functor.const E.Testᵒᵖ).obj PUnit) _ h).comp
      (P.sectionsEquivHom PUnit).bijective)

end View
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
