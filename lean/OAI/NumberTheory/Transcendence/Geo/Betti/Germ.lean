module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Test
public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocCx
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Diagram
public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

/-!
# Sheaf complex of test cochains

Sheafify the complex of test cochains on a test space. Every germ
has a representative which is a cochain defined on the whole space.
Prove functoriality, and compatibility of passage to germs with
augmentation, pullback, and change of coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial TopologicalSpace Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti

namespace Test

variable {X Y Z : Test} {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable {i : ℤ}

abbrev subopens (X : Test) : Opens X ⥤ Test where
  obj U := X.sub U
  map i := inclusion i.le
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Test cochains, on open subspaces. -/
@[implicit_reducible]
def presheaf (X : Test) (A : Type) [AddCommGroup A] :
    (TopSite X).Objᵒᵖ ⥤ Cx where
  obj U := (X.sub U.unop).cochain A
  map i := pull A (inclusion i.unop.le)
  map_id _ := pull_id
  map_comp i j := pull_comp (inclusion j.unop.le) (inclusion i.unop.le)

/-- Sheaf of germs of test cochains. -/
def sheaf (X : Test) (A : Type) [AddCommGroup A] :
    CxSh (TopSite X) :=
  (TopSite X).assocCx (X.presheaf A)

variable {U V : Opens X} {x : X}

/-- Germ of a local cochain. -/
def germAt (hx : x ∈ U) :
    (X.sub U).cochain A ⟶ₖ (X.sheaf A).stalk x :=
  (TopSite X).cxGerm (X.presheaf A) ⟨hx⟩

theorem germAt_inclusion (hx : x ∈ U) (h : U ≤ V) :
    (germAt hx).comp (pull A (inclusion h)) = germAt (h hx) :=
  Cx.Hom.ext fun i c => (TopSite X).cxGerm_map (X.presheaf A) h.hom ⟨hx⟩ i c

theorem good_germAt (c : ((X.sub U).cochain A).E i) :
    ((X.sheaf A).sheets i).Good (U := U) (fun _ hx => (germAt hx.down).f i c) :=
  (TopSite X).cxGerm_good (X.presheaf A) i c

/-- Germ of a cochain. -/
def germ (X : Test) (x : X) :
    X.cochain A ⟶ₖ (X.sheaf A).stalk x :=
  (germAt (show x ∈ (⊤ : Opens X) from trivial)).comp (res _)

theorem germAt_res (hx : x ∈ U) :
    (germAt hx).comp (res (X := X) U (A := A)) = X.germ x := by
  rw [← pull_inclusion_res (show U ≤ (⊤ : Opens X) from le_top),
    ← Cx.Hom.comp_assoc, germAt_inclusion hx le_top]
  rfl

theorem germAt_res_apply (hx : x ∈ U) (c : (X.cochain A).E i) :
    (germAt hx).f i ((res U).f i c) = (X.germ x).f i c :=
  congrArg (fun f => f.f i c) (germAt_res hx)

theorem global_germ (c : (X.cochain A).E i) :
    ((X.sheaf A).sheets i).Global (fun x => (X.germ x).f i c) :=
  fun U => (good_germAt ((res U).f i c)).congr fun _ hx => germAt_res_apply hx.down c

theorem surjective_germ :
    Function.Surjective ((X.germ (A := A) x).f i) := by
  intro t
  obtain ⟨U, hx, s, rfl⟩ := (TopSite X).cxGerm_surj (X.presheaf A) i t
  obtain ⟨c, rfl⟩ := res_surjective s
  exact ⟨c, (germAt_res_apply hx.down c).symm⟩

theorem germ_eq {c d : (X.cochain A).E i} :
    (X.germ x).f i c = (X.germ x).f i d ↔
      ∃ U : Opens X, x ∈ U ∧ (res U).f i c = (res U).f i d := by
  constructor
  · intro e
    let hx : (TopSite X).ptOver (⊤ : Opens X) x := ⟨trivial⟩
    obtain ⟨V, hy, j, -, e'⟩ := ((TopSite X).cxGerm_eq (X.presheaf A) hx i _ _).mp e
    refine ⟨V, hy.down, ?_⟩
    rw [← pull_inclusion_res j.le]; exact e'
  · rintro ⟨U, hx, e⟩
    rw [← germAt_res_apply hx c, ← germAt_res_apply hx d, e]

theorem germ_zero {c : (X.cochain A).E i} :
    (X.germ x).f i c = 0 ↔ ∃ U : Opens X, x ∈ U ∧ (res U).f i c = 0 := by
  simpa using germ_eq (x := x) (c := c) (d := 0)

theorem isGE_stalk : ((X.sheaf A).stalk x).IsGE 0 := by
  intro i hi
  let : Subsingleton ((X.cochain A).E i) := SS.isGE i hi
  exact surjective_germ.subsingleton

theorem map_germ :
    (Sheets.const (TopSite X) ((X.cochain A).E i)).Map ((X.sheaf A).sheets i)
      (fun x => (X.germ x).f i) :=
  Sheets.map_from_const global_germ

def toGlobal (X : Test) (A : Type) [AddCommGroup A] :
    X.cochain A ⟶ₖ (X.sheaf A).globalCx :=
  CxSh.toSection _ _ (fun x _ => X.germ x)
    (fun _ c => Sheets.map_from_const fun _ => global_germ c)

theorem eval_toGlobal (c : (X.cochain A).E i) (x : X) :
    ((X.sheaf A).sectionEval _ x ()).f i ((X.toGlobal A).f i c) =
      (X.germ x).f i c := rfl

/-! ### Pullback -/

abbrev comap (f : X ⟶ Y) (U : Opens Y) : Opens X := Opens.comap f.map U

abbrev onOpen (f : X ⟶ Y) (U : Opens Y) :
    X.sub (comap f U) ⟶ Y.sub U :=
  f.restrict fun _ h => h

/-- Map on stalks. -/
def stalkMap (A : Type) [AddCommGroup A] (f : X ⟶ Y) (x : X) :
    (Y.sheaf A).stalk (f.map x) ⟶ₖ (X.sheaf A).stalk x := by
  refine (TopSite Y).germCxLift (Y.presheaf A)
    (fun U hx => (germAt (U := comap f U) hx.down).comp (pull A (onOpen f U))) ?_
  intro U V j hx i c
  have hv : x ∈ comap f V := hx.down
  have le : comap f V ≤ comap f U := fun _ h => j.le h
  have he : (pull A (onOpen f V)).comp (pull A (inclusion j.le)) =
      (pull A (inclusion le)).comp (pull A (onOpen f U)) := by
    rw [← pull_comp, ← pull_comp]; rfl
  change ((germAt hv).comp ((pull A (onOpen f V)).comp (pull A (inclusion j.le)))).f i c = _
  rw [he, ← Cx.Hom.comp_assoc, germAt_inclusion hv le]

theorem stalkMap_germAt (f : X ⟶ Y) {U : Opens Y} (hx : f.map x ∈ U) :
    (stalkMap A f x).comp (germAt hx) =
      (germAt (show x ∈ comap f U from hx)).comp (pull A (onOpen f U)) :=
  Cx.Hom.ext fun _ _ => rfl

theorem stalkMap_germ (f : X ⟶ Y) (x : X) :
    (stalkMap A f x).comp (Y.germ (f.map x)) =
      (X.germ x).comp (pull A f) := by
  unfold germ
  rw [← Cx.Hom.comp_assoc, stalkMap_germAt, Cx.Hom.comp_assoc,
    ← res_pull f (U := comap f ⊤) (W := (⊤ : Opens Y)) (fun _ h => h)]
  rfl

theorem stalkMap_germ_apply (f : X ⟶ Y) (x : X) (c : (Y.cochain A).E i) :
    (stalkMap A f x).f i ((Y.germ (f.map x)).f i c) =
      (X.germ x).f i ((pull A f).f i c) :=
  congrArg (fun g => g.f i c) (stalkMap_germ f x)

/-- Morphism of sheaves. -/
def move (A : Type) [AddCommGroup A] (f : X ⟶ Y) :
    ((TopSite.map f.map).pullCx (Y.sheaf A)).Hom (X.sheaf A) where
  app := stalkMap A f
  map i := (TopSite Y).pull_assocCx_map (Y.presheaf A) (TopSite.map f.map) i (by
    intro U c
    rw [TopSite.over_eq_chart]
    exact (good_germAt ((pull A (onOpen f U)).f i c)).map)

abbrev sites : Sites Test := topSites.pre forget

/-- The complex of germs, functorially in the test space. -/
@[implicit_reducible]
def coeffs (A : Type) [AddCommGroup A] : Coeffs sites where
  obj X := X.sheaf A
  move := move A
  move_id X := CxSh.Arrow.ext (sites.map_id X) fun x => heq_of_eq (by
    refine Cx.Hom.ext fun i t => ?_
    obtain ⟨c, rfl⟩ := surjective_germ t
    exact (stalkMap_germ_apply (𝟙 X) x c).trans (by rw [pull_id]; rfl))
  move_comp {X Y Z} f g := CxSh.Arrow.ext (sites.map_comp f g) fun x => heq_of_eq (by
    refine Cx.Hom.ext fun i t => ?_
    obtain ⟨c, rfl⟩ := surjective_germ t
    refine (stalkMap_germ_apply (f ≫ g) x c).trans ?_
    change _ = (stalkMap A f x).f i ((stalkMap A g (f.map x)).f i
      ((Z.germ (g.map (f.map x))).f i c))
    rw [stalkMap_germ_apply, stalkMap_germ_apply, pull_comp]
    rfl)

theorem coeffs_obj (X : Test) : (coeffs A).obj X = X.sheaf A := rfl

theorem coeffs_atPt (f : X ⟶ Y) (x : X) : (coeffs A).atPt f x = stalkMap A f x := rfl

/-! ### Change of coefficients -/

def sheafPost (X : Test) (u : A →+ B) : (X.sheaf A).Hom (X.sheaf B) :=
  (TopSite X).assocMap (X.presheaf A) (Q := X.presheaf B)
    ⟨fun _ => SS.post _ u, fun _ => rfl⟩

theorem sheafPost_germAt (u : A →+ B) (hx : x ∈ U) (c : ((X.sub U).cochain A).E i) :
    ((X.sheafPost u).app x).f i ((germAt hx).f i c) =
      (germAt hx).f i ((SS.post _ u).f i c) := rfl

theorem sheafPost_germ (u : A →+ B) (x : X) (c : (X.cochain A).E i) :
    ((X.sheafPost u).app x).f i ((X.germ x).f i c) =
      (X.germ x).f i ((SS.post _ u).f i c) := rfl

def coeffsPost (u : A →+ B) : (coeffs A).Hom (coeffs B) where
  app X := X.sheafPost u
  commute {X Y} f x := by
    change (stalkMap B f x).comp ((Y.sheafPost u).app (f.map x)) =
      ((X.sheafPost u).app x).comp (stalkMap A f x)
    refine Cx.Hom.ext fun i t => ?_
    obtain ⟨c, rfl⟩ := surjective_germ t
    rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      sheafPost_germ, stalkMap_germ_apply, stalkMap_germ_apply, sheafPost_germ]
    rfl

end Test

/-! ### Augmentation -/

namespace SS

variable {K L : SSet.{0}} {A B : Type} [AddCommGroup A] [AddCommGroup B]

def augTerm (K : SSet.{0}) (i : ℤ) : (Cx.single 0 A).E i →+ (cochain A K).E i where
  toFun a _ := Cx.single.val a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Augmentation as a cochain map. -/
def augMap (A : Type) [AddCommGroup A] (K : SSet.{0}) : Cx.single 0 A ⟶ₖ cochain A K where
  f := augTerm K
  comm {i j} h a := by
    rw [Cx.single.d, AddMonoidHom.zero_apply, map_zero]
    by_cases hi : i = 0
    · subst i; exact (cycle_aug (Cx.single.val a)).d_zero h
    · let := Cx.single.subsingleton (A := A) hi
      rw [Subsingleton.elim a 0, map_zero, map_zero]

theorem augMap_apply (a : A) : (augMap A K).f 0 (Cx.single.mk 0 a) = aug K a := rfl

theorem pull_augMap (f : K ⟶ L) :
    (pull A f).comp (augMap A L) = augMap A K := rfl

theorem post_augMap (u : A →+ B) :
    (post K u).comp (augMap A K) = (augMap B K).comp (Cx.single.map 0 u) := rfl

end SS

namespace Test

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

abbrev constants (A : Type) [AddCommGroup A] : Coeffs sites :=
  Coeffs.const sites (Cx.single 0 A)

/-- Augmentation by constant sheaf. -/
def sheafAug (X : Test) (A : Type) [AddCommGroup A] :
    (CxSh.const (TopSite X) (Cx.single 0 A)).Hom (X.sheaf A) where
  app x := (X.germ x).comp (SS.augMap A X.K)
  map _ := Sheets.map_from_const fun _ => global_germ _

theorem sheafAug_app (X : Test) (x : X) :
    (X.sheafAug A).app x = (X.germ x).comp (SS.augMap A X.K) := rfl

def coeffsAug (A : Type) [AddCommGroup A] :
    (constants A).Hom (coeffs A) where
  app X := X.sheafAug A
  commute {X Y} f x := by
    change (stalkMap A f x).comp ((Y.sheafAug A).app (f.map x)) = _
    rw [sheafAug_app, ← Cx.Hom.comp_assoc, stalkMap_germ]; rfl

theorem coeffsPost_aug (u : A →+ B) :
    (coeffsPost u).comp (coeffsAug A) =
      (coeffsAug B).comp (Coeffs.Hom.const _ (Cx.single.map 0 u)) := by
  ext; rfl

end Test

/-! ### Embeddings -/

namespace Test

variable {X Y Z : Test} {A : Type} [AddCommGroup A]
variable {f : X ⟶ Y} {g : Y ⟶ Z} {i : ℤ} {n : ℕ}

/-- A map reflects admissibility of simplices. -/
def Reflects (f : X ⟶ Y) : Prop :=
  ∀ ⦃m⦄ (s : C(simplex m, X)), Y.OK (f.map.comp s) → X.OK s

theorem Reflects.comp (hf : Reflects f) (hg : Reflects g) : Reflects (f ≫ g) :=
  fun _ s hs => hf s (hg _ hs)

theorem Reflects.of_comp (h : Reflects (f ≫ g)) : Reflects f :=
  fun _ s hs => h s (g.ok hs)

theorem reflects_val (X : Test) (U : Set X) : Reflects (X.val U) :=
  fun _ s hs => (ok_sub s).mpr hs

theorem reflects_all {Z : Type} [TopologicalSpace Z] (f : all Z ⟶ Y) :
    Reflects f :=
  fun _ s _ => ok_all s

theorem Reflects.in_image_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (U : Set X) (s : Y.K _⦋n⦌) :
    Y.In (f.map '' U) s ↔ ∃ t, X.In U t ∧ f.app.app _ t = s := by
  constructor
  · intro hs
    choose t ht e using hs
    let c : C(simplex n, X) := ⟨t, he.continuous_iff.mpr ((Y.eval s).continuous.congr
      (fun z => (e z).symm))⟩
    have hc : f.map.comp c = Y.eval s := ContinuousMap.ext e

    obtain ⟨r, hr⟩ := hf c (hc.symm ▸ Y.ok_eval s)
    exact ⟨r, fun z => by rw [hr]; exact ht z, Y.inj n
      ((f.eval_app r).trans (hr.symm ▸ hc))⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.map f (Set.mapsTo_image _ _)

theorem Reflects.in_range_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (s : Y.K _⦋n⦌) :
    Y.In (Set.range f.map) s ↔ s ∈ Set.range (f.app.app _) := by
  rw [← Set.image_univ, hf.in_image_iff he]
  exact exists_congr fun _ => and_iff_right (fun _ => trivial)

theorem Reflects.res_pull_eq_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (U : Set X) (c d : (Y.cochain A).E i) :
    (res U).f i ((pull A f).f i c) = (res U).f i ((pull A f).f i d) ↔
      (res (f.map '' U)).f i c = (res (f.map '' U)).f i d := by
  cases i with
  | negSucc _ => exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  | ofNat n =>
    rw [res_eq_iff n (show _ = Int.ofNat n from rfl), res_eq_iff n (show _ = Int.ofNat n from rfl)]
    constructor
    · intro h s hs
      obtain ⟨t, ht, rfl⟩ := (hf.in_image_iff he U s).mp hs
      exact h t ht
    · intro h t ht
      exact h _ (ht.map f (Set.mapsTo_image _ _))

theorem Reflects.pull_eq_iff (hf : Reflects f) (he : IsEmbedding f.map)
    (c d : (Y.cochain A).E i) :
    (pull A f).f i c = (pull A f).f i d ↔
      (res (Set.range f.map)).f i c = (res (Set.range f.map)).f i d := by
  rw [← Set.image_univ, ← hf.res_pull_eq_iff he]
  exact res_univ_injective.eq_iff.symm

theorem Reflects.bijective_pull (hf : Reflects f) (he : IsHomeomorph f.map) :
    Function.Bijective ((pull A f).f i) := by
  refine ⟨fun c d e => ?_, pull_surjective _ he.bijective.1⟩
  rw [hf.pull_eq_iff he.isEmbedding, Set.range_eq_univ.mpr he.bijective.2] at e
  exact res_univ_injective e

theorem surjective_stalkMap (hf : Function.Injective f.map) (x : X) :
    Function.Surjective ((stalkMap A f x).f i) := by
  intro t
  obtain ⟨c, rfl⟩ := surjective_germ t
  obtain ⟨d, rfl⟩ := pull_surjective _ hf c
  exact ⟨_, stalkMap_germ_apply f x d⟩

theorem Reflects.bijective_stalkMap (hf : Reflects f) (he : IsOpenEmbedding f.map) (x : X) :
    Function.Bijective ((stalkMap A f x).f i) := by
  refine ⟨fun s t e => ?_, surjective_stalkMap he.isEmbedding.injective _⟩
  obtain ⟨c, rfl⟩ := surjective_germ s
  obtain ⟨d, rfl⟩ := surjective_germ t
  rw [stalkMap_germ_apply, stalkMap_germ_apply] at e
  obtain ⟨U, hx, e⟩ := germ_eq.mp e
  exact germ_eq.mpr ⟨⟨_, he.isOpenMap _ U.isOpen⟩, Set.mem_image_of_mem _ hx,
    (hf.res_pull_eq_iff he.isEmbedding U c d).mp e⟩

end Test

end OAI.NumberTheory.Transcendence.Betti
