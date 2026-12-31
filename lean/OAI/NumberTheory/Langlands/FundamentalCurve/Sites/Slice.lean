module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Presentation.PresentSheaf

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

noncomputable section

variable {k : Type} [CommRing k] {D : Display k}

namespace Presentation

theorem Hom.isDense [IsSite D] {P Q : Presentation D} (f : P.Hom Q)
    (ho : f.Onto) (hd : f.Detects) : IsDense f.siteMap where
  cover Y := by
    refine ((ho (Q.label Y)).comap Q.proj).mono ?_
    rintro Z a ⟨x,hx⟩
    let T := P.test _ x
    let g : f.siteMap.obj T ⟶ Y := Q.arr (Q.proj.map (X := Z) a) hx
    have h : Q.rel _ (Q.label Z) (f.app _ x) :=
      (Q.equiv _).trans (Q.proj_matches a) ((Q.equiv _).symm hx)
    exact ⟨T, Q.arr (𝟙 _) ((Q.matches_id ..).mpr h), g, Q.hom_ext (Category.id_comp (Q.proj.map a))⟩
  full := by
    intro X Y g
    let a := Q.proj.map g
    have e : Q.rel _ (f.app _ (P.label X)) (f.app _ (P.map a (P.label Y))) :=
      (Q.equiv _).trans (Q.proj_matches g) ((Q.equiv _).symm (f.naturality _ _))
    refine ((hd _ _ e).comap P.proj).mono ?_
    intro Z b h
    have hb : P.Matches (P.proj.map b ≫ a) (P.label Z) (P.label Y) := by
      rw [Presentation.Matches, P.map_comp]
      exact (P.equiv _).trans (P.proj_matches b) h
    exact ⟨P.arr _ hb,Q.hom_ext rfl⟩
  faithful g h e := by
    have : g = h := P.hom_ext (congrArg Q.proj.map e)
    exact Locally.all (fun _ _ => by rw [this])

end Presentation

namespace Elem
variable (A : D.Sh)

/-- Presentation by a sheaf. -/
abbrev form := Presentation.ofPsh A.obj

/-- Site of elements. -/
abbrev site := (form A).site

abbrev proj := (form A).proj
abbrev lab (X : (site A).Test) : SAt A.obj ((proj A).obj X) := (form A).label X
abbrev test (X : D.Test) (x : SAt A.obj X) := (form A).test X x

theorem matches_lab {X Y : (site A).Test} (f : X ⟶ Y) :
    lab A X = rsec A.obj ((proj A).map f) (lab A Y) :=
  (form A).proj_matches f

variable {A}

abbrev out (T : Over A) (X : D.Test) : SAt T.left.obj X → SAt A.obj X :=
  asec T.hom.hom X

theorem out_rsec (T : Over A) {X Y} (f : X ⟶ Y) (y) :
    out T _ (rsec T.left.obj f y) = rsec _ f (out T _ y) :=
  (rsec_asec ..).symm

/-- Fiber presheaf of an object in the slice. -/
@[implicit_reducible] def fiber (T : Over A) : (site A).Psh where
  obj X := {x // out T _ x = lab A X.unop}
  map f := ↾fun x => ⟨rsec _ ((proj A).map f.unop) x.1,
    (out_rsec ..).trans (by rw [x.property, ← matches_lab])⟩
  map_id X := by
    ext x
    exact rsec_id _ x.val
  map_comp f g := by
    ext x
    exact rsec_comp _ _ _ x.val

theorem fiber_sheaf [IsSite D] (T : Over A) :
    Presheaf.IsSheaf (site A).J (fiber T) := by
  rw [isSheaf_iff_basic]
  intro X c x hx
  have ht := (proj A).isSheaf T.left.property
  obtain ⟨s,hs,us⟩ := c.covering.glues ht (fun i => (x i).val)
    (fun i j P a b e => congrArg Subtype.val (hx i j P a b e))
  have he : out T _ s = lab A X := by
    apply (c.covering.map (proj A)).ext A.property
    intro i
    have e : rsec T.left.obj ((proj A).map (c.f i)) s = (x i).val := hs i
    exact (out_rsec ..).symm.trans ((congrArg (out T _) e).trans
      ((x i).property.trans (matches_lab ..)))
  exact ⟨⟨s,he⟩, fun i => Subtype.ext (hs i),
    fun t h => Subtype.ext (us _ (fun i => congrArg Subtype.val (h i)))⟩

def fiberMap {S T : Over A} (f : S ⟶ T) : fiber S ⟶ fiber T :=
  mkAsec (fun _ x => ⟨asec f.left.hom _ x.val,
    (congrArg (fun i => asec i.hom _ x.val) (Over.w f)).trans x.property⟩)
    (fun _ _ a x => Subtype.ext (rsec_asec f.left.hom ((proj A).map a) x.val))

/-- Fiber functor to the site of elements. -/
def functor (A : D.Sh) [IsSite D] : Over A ⥤ (site A).Sh where
  obj T := ⟨fiber T, fiber_sheaf T⟩
  map f := ⟨fiberMap f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance [IsSite D] : (functor A).Faithful where
  map_injective {S} _ f g e := by
    refine Over.OverMorphism.ext ?_
    ext1
    refine ext_asec fun X x => ?_
    let t : SAt (fiber S) (test A X (out S _ x)) := ⟨x,rfl⟩
    exact congrArg Subtype.val (congrArg (fun i => asec i.hom _ t) e)

def unfiber {S T : Over A} (f : fiber S ⟶ fiber T) : S ⟶ T :=
  Over.homMk ⟨mkAsec
    (fun X x => (asec f (test A X (out S _ x)) ⟨x,rfl⟩).val)
    (by
      intro X Y a x
      let g : test A Y (out S _ (rsec S.left.obj a x)) ⟶
          test A X (out S _ x) := (form A).arr a (out_rsec ..)
      exact congrArg Subtype.val (rsec_asec f g ⟨x,rfl⟩))⟩ (by
    ext1
    exact ext_asec (fun X x => (asec f (test A X (out S _ x)) ⟨x,rfl⟩).property))

instance [IsSite D] : (functor A).Full where
  map_surjective {S T} f := by
    refine ⟨unfiber f.hom, ?_⟩
    ext1
    suffices ∀ (X : D.Test) (a) (x : SAt S.left.obj X) (h : out S _ x = a),
        asec (fiberMap (unfiber f.hom)) (test A X a) ⟨x,h⟩ =
          asec f.hom (test A X a) ⟨x,h⟩ from
      ext_asec (fun _ x => this _ _ _ x.property)
    rintro X a x rfl
    rfl

variable (B : (site A).Sh)

abbrev Pair (X : D.Test) :=
  Σ a, SAt B.obj (test A X a)

abbrev pair (X : (site A).Test) (x : SAt B.obj X) : Pair B ((proj A).obj X) :=
  ⟨lab A X, x⟩

theorem pair_inj (X) : Function.Injective (pair B X) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

theorem exists_pair {X : D.Test} (a : SAt A.obj X) (x : Pair B X)
    (h : x.1 = a) : ∃ y, x = pair B (test A X a) y := by
  subst a; exact ⟨x.2,rfl⟩

abbrev reindex {X Y : D.Test} (f : X ⟶ Y) (a : SAt A.obj Y) :
    test A X (rsec _ f a) ⟶ test A Y a := (form A).arr f rfl

def pull {X Y : D.Test} (f : X ⟶ Y) (y : Pair B Y) : Pair B X :=
  ⟨_, rsec _ (reindex f y.1) y.2⟩

theorem pull_pair {X Y : (site A).Test} (f : X ⟶ Y) (y : SAt B.obj Y) :
    pull B ((proj A).map f) (pair B Y y) = pair B X (rsec _ f y) := by
  suffices ∀ (T : D.Test) a g (h : a = rsec A.obj g (lab A Y)),
      pull B g (pair B Y y) =
        pair B (test A T a) (rsec _ ((form A).arr g h) y) from
    this _ _ _ (matches_lab A f)
  rintro _ _ _ rfl; rfl

/-- Dependent sum. -/
@[implicit_reducible] def total : D.Psh where
  obj X := Pair B X.unop
  map f := ↾(pull B f.unop)
  map_id X := by
    ext x : 3
    exact (pull_pair B (𝟙 (test A X.unop x.1)) x.2).trans
      (congrArg (pair B _) (rsec_id ..))
  map_comp f g := by
    ext x : 3
    let i := reindex f.unop x.1
    let j := reindex g.unop (rsec _ f.unop x.1)
    exact (pull_pair B (j ≫ i) x.2).trans
      (congrArg (pair B _) (rsec_comp _ j i x.2))

theorem total_sheaf [IsSite D] : Presheaf.IsSheaf D.J (total B) := by
  rw [isSheaf_iff_basic]
  intro X c x hx
  obtain ⟨a,ha,ua⟩ := c.covering.glues A.property (fun i => (x i).1)
    (fun i j P f g e => congrArg Sigma.fst (hx i j P f g e))
  let T := test A X a
  let U i := test A _ (rsec A.obj (c.f i) a)
  let g : ∀ i, U i ⟶ T := fun i => reindex (c.f i) a
  choose y hy using (fun i => exists_pair B _ (x i) (ha i).symm)
  change ∀ i, x i = pair B (U i) (y i) at hy

  have hg : Covering g := (BasicCover.mk c.ι U g (fun i =>
    ((form A).cartesian_iff _).mpr (c.cartesian i)) c.basic).covering
  have hm : Matching B.obj g y := by
    intro i j P f h e
    apply pair_inj B
    have ee := hx i j _ ((proj A).map (Y := U i) f)
      ((proj A).map (Y := U j) h) (congrArg (proj A).map e)
    rw [hy, hy] at ee
    exact (pull_pair B f _).symm.trans (ee.trans (pull_pair B h _))
  obtain ⟨s,hs,us⟩ := hg.glues B.property y hm
  refine ⟨pair B T s, fun i => ?_, ?_⟩
  · exact (pull_pair B (g i) _).trans
      ((congrArg (pair B _) (hs i)).trans (hy i).symm)
  · intro t ht
    have e : t.1 = a := ua _ (fun i => congrArg Sigma.fst (ht i))
    obtain ⟨z,e'⟩ := exists_pair B a t e
    refine e'.trans (congrArg (pair B T) (us z ?_))
    intro i
    apply pair_inj B (U i)
    refine (pull_pair B (g i) _).symm.trans ?_
    exact (congrArg (pull B (c.f i)) e'.symm).trans ((ht i).trans (hy i))

variable [IsSite D]

def sigma : Over A :=
  Over.mk (show (⟨total B,total_sheaf B⟩ : D.Sh) ⟶ A from
    ⟨mkAsec (fun _ x => x.1) (fun _ _ _ _ => rfl)⟩)

def unit : B ⟶ (functor A).obj (sigma B) :=
  ⟨mkAsec (fun X x => ⟨pair B X x,rfl⟩) (fun _ _ f x =>
    Subtype.ext (pull_pair B f x))⟩

instance : IsIso (unit B) := by
  suffices IsIso ((sheafToPresheaf ..).map (unit B)) from isIso_of_reflects_iso _ (sheafToPresheaf ..)
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun x y e => pair_inj B X.unop (congrArg Subtype.val e), ?_⟩
  intro y
  obtain ⟨x,e⟩ := exists_pair B (lab A X.unop) y.val y.property
  exact ⟨x,Subtype.ext e.symm⟩

instance : (functor A).EssSurj where
  mem_essImage B := ⟨sigma B,⟨(asIso (unit B)).symm⟩⟩

instance : (functor A).IsEquivalence where

end Elem

namespace Presentation
variable [IsSite D] (P : Presentation D)

instance : IsDense P.unit.siteMap := P.unit.isDense P.unit_onto P.unit_detects

/-- From the slice of the topos to the site with chosen labels. -/
def slice : Over P.sheaf ⥤ P.site.Sh :=
  Elem.functor _ ⋙ P.unit.siteMap.restrictSheaf _

instance : P.slice.IsEquivalence := by
  unfold slice
  infer_instance

/-- Sections on a label are exactly the fiber over its image. -/
example (T : Over P.sheaf) (X : P.site.Test) :
    SAt (P.slice.obj T).obj X = {x // Elem.out T _ x = P.η (P.label X)} := rfl

end Presentation

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
