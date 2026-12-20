module

public import OAI.NumberTheory.Transcendence.ToposInterop.Godement
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbExactOn
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import OAI.NumberTheory.Transcendence.ToposInterop.ShortExactSequences
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits Abelian
open scoped ToposInterop

universe u v w z

namespace ToposInterop.Standard

/-! ## A δ-functor argument -/

variable {C : Type*} [Category* C] [Abelian C]

/-- Data and properties for δ-functor comparison in the presence of
enough injectives. We only require exactness in a very limited way,
and don't even need the composition law. -/
structure Delta (C : Type*) [Category* C] [Abelian C] where
  H (n : ℕ) (A : C) : AddCommGrpCat.{u}
  map (n : ℕ) {A B} (f : A ⟶ B) : H n A → H n B
  id (n : ℕ) (A : C) (x) : map n (𝟙 A) x = x
  δ (n : ℕ) {S : ShortComplex C} (s : S.ShortExact) : H n S.X₃ →+ H (n+1) S.X₁
  natural (n : ℕ) {S T : ShortComplex C} (s : S.ShortExact) (t : T.ShortExact) (f : S ⟶ T) (x) :
    map (n+1) f.τ₁ (δ n s x) = δ n t (map n f.τ₃ x)
  exact (n : ℕ) {S : ShortComplex C} (s : S.ShortExact) : Function.Exact (map n S.g) (δ n s)
  surj (n : ℕ) {S : ShortComplex C} (s : S.ShortExact) [Injective S.X₂] : Function.Surjective (δ n s)

namespace Delta

variable (F : Delta C) (G : Delta C)

structure Comparison (n : ℕ) where
  iso (A : C) : F.H n A ≃+ G.H n A
  natural {A B : C} (f : A ⟶ B) (x) : iso B (F.map n f x) = G.map n f (iso A x)

variable [EnoughInjectives C]

abbrev ses (A : C) : ShortComplex C :=
  ShortComplex.mk _ _ (cokernel.condition (Injective.ι A))

lemma exact_ses (A : C) : (ses A).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

lemma lift {S : ShortComplex C} (s : S.ShortExact) {A : C} (f : S.X₁ ⟶ A) :
    ∃ g : S ⟶ ses A, g.τ₁ = f := by
  have := s.mono_f
  obtain ⟨i,hi⟩ := Injective.factors (f ≫ Injective.ι A) S.f
  have := s.epi_g
  have eq : S.f ≫ i ≫ cokernel.π (Injective.ι A) = 0 := by
    rw [← Category.assoc, hi, Category.assoc, cokernel.condition, comp_zero]
  exact ⟨ShortComplex.homMk f i (s.exact.desc _ eq) hi.symm (by simp [ses]),rfl⟩

lemma factor {X Y Z : Type*} [AddGroup X] [AddGroup Y] [AddGroup Z]
    (f : X →+ Y) (g : X →+ Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ i : Y ≃+ Z, ∀ x, i (f x) = g x := by
  let a := f.liftOfSurjective hf ⟨g,fun {x} => (h x).mp⟩
  have ha (x) : a (f x) = g x := f.liftOfRightInverse_comp_apply ..
  refine ⟨.ofBijective a ⟨(injective_iff_map_eq_zero a).mpr ?_,?_⟩,ha⟩
  · rintro y
    obtain ⟨x,rfl⟩ := hf y
    rw [ha,h]
    exact fun a => a
  · rintro z
    obtain ⟨x,rfl⟩ := hg z
    exact ⟨_,ha x⟩

variable {F G}

lemma step {n : ℕ} (e : Comparison F G n) :
    ∃ e' : Comparison F G (n+1), ∀ {S : ShortComplex C} (s : S.ShortExact) (x),
      e'.iso _ (F.δ n s x) = G.δ n s (e.iso _ x) := by
  have aux (A : C) := factor (F.δ n (exact_ses A))
    ((G.δ n (exact_ses A)).comp (e.iso _).toAddMonoidHom) (F.surj _ (exact_ses _))
    ((G.surj _ (exact_ses _)).comp (e.iso _).surjective) (fun x => by
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, G.exact, F.exact]
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨_,(e.natural _ y).symm⟩
      · rintro ⟨y,hy⟩
        obtain ⟨y,rfl⟩ := (e.iso _).surjective y
        exact ⟨y, (e.iso _).injective ((e.natural _ y).trans hy)⟩)
  choose i hi using aux
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hi
  have hn {S : ShortComplex C} (s : S.ShortExact) {A} (f : S.X₁ ⟶ A) (x) :
      i A (F.map _ f (F.δ n s x)) = G.map _ f (G.δ n s (e.iso _ x)) := by
    obtain ⟨g,rfl⟩ := lift s f
    rw [F.natural _ s (exact_ses _), hi, e.natural, G.natural _ s (exact_ses _)]
  have hδ {S : ShortComplex C} (s : S.ShortExact) (x) :
      i S.X₁ (F.δ n s x) = G.δ n s (e.iso _ x) := by
    simpa only [F.id, G.id] using hn s (𝟙 _) x
  refine ⟨⟨i, ?_⟩,hδ⟩
  intro A B f x
  obtain ⟨x,rfl⟩ := F.surj _ (exact_ses A) x
  rw [hi]
  exact hn _ f x

def compare (e : Comparison F G 0) : (n : ℕ) → Comparison F G n :=
  Nat.rec e (fun _ c => (step c).choose)

lemma compare_δ (e : Comparison F G 0) (n : ℕ) {S : ShortComplex C} (s : S.ShortExact) (x) :
    (compare e (n+1)).iso _ (F.δ n s x) = G.δ n s ((compare e n).iso _ x) :=
  (step (compare e n)).choose_spec s x

end Delta

/-! ## Ext side -/

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D]

lemma δ_nat {S T : ShortComplex D} (s : S.ShortExact) (t : T.ShortExact)
    (f : S ⟶ T) {Z : D} {n : ℕ} (x : Ext Z S.X₃ n) :
    (x.comp s.extClass rfl).comp (Ext.mk₀ f.τ₁) (add_zero _) =
      (x.comp (Ext.mk₀ f.τ₃) (add_zero _)).comp t.extClass rfl := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    s.extClass_naturality t f]

@[implicit_reducible]
def extDelta (E : C ≌ D) (Z : D) : Delta C where
  H n A := AddCommGrpCat.of (Ext Z (E.functor.obj A) n)
  map n _ _ f x := Ext.comp x (Ext.mk₀ (E.functor.map f)) (add_zero n)
  id _ _ _ := by rw [E.functor.map_id, Ext.comp_mk₀_id]
  δ n _ s := (s.map_of_exact E.functor).extClass.postcomp Z rfl
  natural _ _ _ s t f x := δ_nat (s.map_of_exact E.functor) (t.map_of_exact E.functor)
    (E.functor.mapShortComplex.map f) x
  exact n _ s := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' Z (s.map_of_exact E.functor) n (n+1) rfl)
  surj _ S s h x :=
    have : Injective (S.map E.functor).X₂ := (E.map_injective_iff _).mpr h
    Ext.covariant_sequence_exact₁ Z (s.map_of_exact E.functor) x
      (Ext.eq_zero_of_injective _) rfl

end ToposInterop.Standard

namespace AbSh

open ToposInterop.Standard

variable {S : Site.{u}}

lemma ofExact {s : ShortComplex (AbSh S)} (h : s.ShortExact) : ShortExact s.f s.g :=
  (shortExact_iff _).mp h

@[implicit_reducible]
def hDelta (S : Site.{u}) : Delta (AbSh.{u,u} S) where
  H n A := A.H n
  map n _ _ f := f.H n
  id n A x := congrArg (· x) (Hom.id_H (A := A) n)
  δ n _ s := (ofExact s).conn (Nat.cast_succ n).symm
  natural n _ _ s t f x := ((ofExact s).conn_natural (ofExact t) f.τ₁ f.τ₂ f.τ₃
    f.comm₁₂ f.comm₂₃ (Nat.cast_succ n).symm x).symm
  exact n _ s := (ofExact s).les.right (Nat.cast_succ n).symm
  surj n R s _ x := ((ofExact s).les.left (Nat.cast_succ n).symm x).mp
    ((R.X₂.skySplit_of_injective.acyclic _ (by omega)).allEq _ _)

/-- The free abelian sheaf on 1 (the terminal object). -/
abbrev intSh (S : Site.{u}) : AbSh.{u,u} S := AbSh.const S (ULift ℤ)

/-- Evaluation on 1. -/
def intSection (A : AbSh.{u,u} S) : (intSh S ⟶ A) ≃+ A.Sections :=
  ((constantGlobalAdj.{u,0} S).homAddEquiv (AddCommGrpCat.of (ULift ℤ)) A).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

lemma intSection_app (A : AbSh.{u,u} S) (f : intSh S ⟶ A) (p) :
    (A.intSection f).app p () = f.app p (ULift.up 1) := rfl

def intClass (A : AbSh.{u,u} S) : (intSh S ⟶ A) ≃+ A.H 0 :=
  A.intSection.trans A.hZero

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D]
variable (E : AbSh.{u,u} S ≌ D) {Z : D} (i : Z ≅ E.functor.obj (intSh S))
variable {A B C : AbSh.{u,u} S}

lemma intClass_natural (g : intSh S ⟶ A) (f : A.Hom B) :
    f.H 0 (A.intClass g) = B.intClass (g ≫ f) :=
  f.H_hZero _

def intHomCompare (A : AbSh.{u,u} S) :
    (intSh S ⟶ A) ≃+ (Z ⟶ E.functor.obj A) where
  __ := E.fullyFaithfulFunctor.homEquiv.trans i.symm.homFromEquiv
  map_add' f g := show i.hom ≫ E.functor.map (f+g) = _ by
    have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
    rw [E.functor.map_add, Preadditive.comp_add]; rfl

def compareZero (A : AbSh.{u,u} S) :
    A.H 0 ≃+ Ext Z (E.functor.obj A) 0 :=
  A.intClass.symm.trans ((intHomCompare E i A).trans Ext.addEquiv₀.symm)

lemma compareZero_intClass (f : intSh S ⟶ A) :
    compareZero E i A (A.intClass f) = Ext.mk₀ (i.hom ≫ E.functor.map f) := by
  rw [compareZero, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

def compareInitial : (hDelta S).Comparison (extDelta E Z) 0 where
  iso := compareZero E i
  natural {A B} f x := by
    obtain ⟨g,rfl⟩ := A.intClass.surjective x
    change compareZero _ _ _ (f.H 0 _) =
      Ext.comp (compareZero _ _ _ _) (Ext.mk₀ _) rfl
    rw [intClass_natural, compareZero_intClass, compareZero_intClass,
      Ext.mk₀_comp_mk₀, Category.assoc, E.functor.map_comp]

/-- Canonical comparison via derived functor uniqueness.
`E` can be any equivalence. Normalize using `i`, an identification
with the constant ℤ. -/
def compareExt (A : AbSh.{u,u} S) (n : ℕ) :
    A.H n ≃+ Ext Z (E.functor.obj A) n :=
  (Delta.compare (compareInitial E i) n).iso A

lemma compareExt_intClass (f : intSh S ⟶ A) :
    A.compareExt E i 0 (A.intClass f) = Ext.mk₀ (i.hom ≫ E.functor.map f) :=
  compareZero_intClass E i f

lemma compareExt_natural (f : A.Hom B) (n : ℕ) (x) :
    B.compareExt E i n (f.H n x) =
      (A.compareExt E i n x).comp (Ext.mk₀ (E.functor.map f)) (add_zero _) :=
  (Delta.compare (compareInitial E i) n).natural f x

lemma compareExt_conn {R : ShortComplex (AbSh.{u,u} S)} (s : R.ShortExact) (n : ℕ) (x) :
    R.X₁.compareExt E i (n+1) ((ofExact s).conn (Nat.cast_succ n).symm x) =
      (R.X₃.compareExt E i n x).comp (s.map_of_exact E.functor).extClass rfl :=
  Delta.compare_δ (compareInitial E i) n s x

/-- Induction by effacement. -/
lemma conn_induction
    (P : (A : AbSh.{u,u} S) → (n : ℕ) → A.H n → Prop)
    (h₀ : ∀ A f, P A 0 (A.intClass f))
    (h : ∀ {R : ShortComplex _} (s : R.ShortExact) (n : ℕ) (x),
      P R.X₃ n x → P R.X₁ (n+1) ((ofExact s).conn (Nat.cast_succ n).symm x)) :
    ∀ A n x, P A n x := by
  intro A n x
  induction n generalizing A with
  | zero =>
    obtain ⟨f,rfl⟩ := A.intClass.surjective x
    exact h₀ A f
  | succ n ih =>
    obtain ⟨y,rfl⟩ := (hDelta S).surj n (Delta.exact_ses A) x
    exact h (Delta.exact_ses A) n y (ih _ _)

lemma compareExt_unique
    (c : (A : AbSh.{u,u} S) → (n : ℕ) → A.H n → Ext Z (E.functor.obj A) n)
    (h₀ : ∀ A f, c A 0 (A.intClass f) = Ext.mk₀ (i.hom ≫ E.functor.map f))
    (h : ∀ {R : ShortComplex _} (s : R.ShortExact) (n : ℕ) (x),
      c R.X₁ (n+1) ((ofExact s).conn (Nat.cast_succ n).symm x) =
        (c R.X₃ n x).comp (s.map_of_exact E.functor).extClass rfl) :
    ∀ A n x, c A n x = A.compareExt E i n x := by
  refine conn_induction _ ?_ ?_
  · intro A f
    rw [h₀, compareExt_intClass]
  · intro R s n x ih
    rw [h s, ih, compareExt_conn _ _ s]

end AbSh

/-! ## Naturality along geometric morphisms -/
namespace ToposInterop.Standard

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D]
variable {D' : Type*} [Category* D'] [Abelian D'] [HasExt.{z} D']
variable (L : D ⥤ D') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable {Z : D} {Z' : D'}

section
variable (z : Z' ⟶ L.obj Z)

/-- Pullback on Ext. -/
def pullExt {X : D} {X' : D'} (g : L.obj X ⟶ X') {n : ℕ} (x : Ext Z X n) :
    Ext Z' X' n :=
  (Ext.mk₀ z).comp ((x.mapExactFunctor L).comp (Ext.mk₀ g) (add_zero n)) (zero_add n)

lemma pullExt_mk₀ {X : D} {X' : D'} (g : L.obj X ⟶ X') (f : Z ⟶ X) :
    pullExt L z g (Ext.mk₀ f) = Ext.mk₀ (z ≫ L.map f ≫ g) := by
  rw [pullExt, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

lemma pullExt_comp {X : D} {X' Y' : D'} (g : L.obj X ⟶ X') (f : X' ⟶ Y')
    {n : ℕ} (x : Ext Z X n) :
    (pullExt L z g x).comp (Ext.mk₀ f) (add_zero _) = pullExt L z (g ≫ f) x := by
  rw [pullExt, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, pullExt]


lemma pullExt_conn {R : ShortComplex D} {R' : ShortComplex D'}
    (s : R.ShortExact) (s' : R'.ShortExact) (f : R.map L ⟶ R')
    {n : ℕ} (x : Ext Z R.X₃ n) :
    pullExt L z f.τ₁ (x.comp s.extClass rfl) =
      (pullExt L z f.τ₃ x).comp s'.extClass rfl := by
  rw [pullExt, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    δ_nat (s.map_of_exact L) s', pullExt,
    Ext.comp_assoc _ _ _ _ (show n+1 = _ from rfl) (by omega)]

end

open AbSh
variable {S S' : Site.{u}} (f : Geom S' S)

def pullConstant (M : AddCommGrpCat.{u}) :
    f.pullAbFunctor.obj (AbSh.const S M) ≅ AbSh.const S' M where
  hom := (AbSh.Arrow.const f (.id M)).hom
  inv := ⟨fun _ => .id M, by
    show (Sheets.const _ M).Map (f.pullSheets (Sheets.const _ M)) (fun _ x => x)
    rw [f.pull_const]
    exact Sheets.Map.id _⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

abbrev pullInt : f.pullAbFunctor.obj (intSh S) ≅ intSh S' :=
  pullConstant f (AddCommGrpCat.of (ULift ℤ))

def arrow (A : AbSh S) : A.Arrow (f.pullAbFunctor.obj A) :=
  .ofHom f (.id _)

lemma arrow_intClass {A : AbSh S} (a : intSh S ⟶ A) :
    (arrow f A).H 0 (A.intClass a) =
      (f.pullAbFunctor.obj A).intClass ((pullInt f).inv ≫ f.pullAbFunctor.map a) :=
  (arrow f A).H_hZero _

lemma arrow_natural {A B : AbSh.{u,u} S} (a : A.Hom B) :
    (AbSh.Hom.arrow (f.pullAbFunctor.map a)).comp (arrow f A) =
      (arrow f B).comp a.arrow := by
  exact Arrow.ext_apply ((Geom.comp_id f).trans (Geom.id_comp f).symm) (fun _ _ _ => rfl)

lemma arrow_conn {R : ShortComplex (AbSh.{u,u} S)}
    (s : R.ShortExact) {i j : ℤ} (h : i + 1 = j) (x) :
    (arrow f R.X₁).H _ ((ofExact s).conn h x) =
      (ofExact (s.map_of_exact f.pullAbFunctor)).conn h ((arrow f R.X₃).H _ x) :=
  ((ofExact s).conn_arrow (ofExact (s.map_of_exact f.pullAbFunctor))
    (arrow f R.X₁) (arrow f R.X₂) (arrow f R.X₃)
    (arrow_natural f R.f) (arrow_natural f R.g) h x).symm

section Transport
variable {E : AbSh.{u,u} S ≌ D} {E' : AbSh.{u,u} S' ≌ D'}
variable {L} (e : E.functor ⋙ L ≅ f.pullAbFunctor ⋙ E'.functor)

omit [HasExt D] [HasExt D'] [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] in
/-- If we know how the equivalences act on the constant `M`, we can
identify the image of the constant `M` under `L`. -/
def pullConstantIso (M : AddCommGrpCat.{u})
    (i : Z ≅ E.functor.obj (AbSh.const S M))
    (i' : Z' ≅ E'.functor.obj (AbSh.const S' M)) :
    L.obj Z ≅ Z' :=
  L.mapIso i ≪≫ e.app _ ≪≫ E'.functor.mapIso (pullConstant f M) ≪≫ i'.symm

variable (i : Z ≅ E.functor.obj (intSh S)) (i' : Z' ≅ E'.functor.obj (intSh S'))

abbrev pullIntIso : L.obj Z ≅ Z' :=
  pullConstantIso f e (AddCommGrpCat.of (ULift ℤ)) i i'


lemma pull_mk₀ {A : AbSh S} (a : intSh S ⟶ A) :
    pullExt L (pullIntIso f e i i').inv (e.hom.app A)
      (Ext.mk₀ (i.hom ≫ E.functor.map a)) =
    Ext.mk₀ (i'.hom ≫ E'.functor.map ((pullInt f).inv ≫ f.pullAbFunctor.map a)) := by
  rw [pullExt_mk₀]
  simp [pullIntIso,pullConstantIso,pullInt]
  rw [dsimp% e.hom.naturality a, Iso.inv_hom_id_app_assoc]

lemma compare_arrow :
    ∀ (A : AbSh S) (n : ℕ) (x),
      (f.pullAbFunctor.obj A).compareExt E' i' n ((arrow f A).H n x) =
        pullExt L (pullIntIso f e i i').inv (e.hom.app A) (A.compareExt E i n x) := by
  refine conn_induction _ ?_ ?_
  · intro A a
    rw [compareExt_intClass, pull_mk₀]
    exact (congrArg ((f.pullAbFunctor.obj A).compareExt E' i' 0) (arrow_intClass f a)).trans
      (compareExt_intClass ..)
  · intro R s n x ih
    rw [arrow_conn _ s, compareExt_conn E i s]
    refine (compareExt_conn E' i' (s.map_of_exact f.pullAbFunctor) n
      ((arrow f R.X₃).H n x)).trans ?_
    refine (congrArg (fun y : Ext Z' (E'.functor.obj (f.pullAbFunctor.obj R.X₃)) n =>
      y.comp ((s.map_of_exact f.pullAbFunctor).map_of_exact E'.functor).extClass rfl) ih).trans ?_
    exact (pullExt_conn L (pullIntIso f e i i').inv (s.map_of_exact E.functor)
      ((s.map_of_exact f.pullAbFunctor).map_of_exact E'.functor)
      (R.mapNatTrans e.hom) (R.X₃.compareExt E i n x)).symm

/-- Compatibility of `compareExt` with pullback on Ext. The parameters are:
* equivalences with two abelian categories, and objects there modeling constant ℤ;
* a geometric morphism and a natural isomorphism identifying its inverse
  image with the supplied exact functor on the two categories;
* a map `g` from the pulled-back sheaf (defining a pullback on cohomology).

To pull back on Ext we use this isomorphism to transport `g`. To
identify the constants we use the same isomorphism (and the canonical
identification over `Geom`, identity on the constant stalks).
-/
lemma compare_pull {A : AbSh S} {B : AbSh S'}
    (g : (f.pullAbFunctor.obj A).Hom B) (n : ℕ) (x) :
    B.compareExt E' i' n ((AbSh.Arrow.ofHom f g).H n x) =
      pullExt L (pullIntIso f e i i').inv (e.hom.app A ≫ E'.functor.map g)
        (A.compareExt E i n x) := by
  have eq : AbSh.Arrow.ofHom f g = g.arrow.comp (arrow f A) :=
    Arrow.ext_apply (Geom.comp_id f).symm (fun _ _ _ => rfl)
  rw [eq, Arrow.comp_H, AddMonoidHom.comp_apply, Hom.arrow_H, compareExt_natural,
    compare_arrow f e i i', pullExt_comp]

end Transport
end ToposInterop.Standard
end OAI.NumberTheory.Transcendence
