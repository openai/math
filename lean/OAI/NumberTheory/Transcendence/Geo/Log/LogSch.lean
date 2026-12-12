module

public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace PrelogSh

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {f : C(Y, X)} {a : RingSh.Map (TopSite.map f) A B}

abbrev RegAt (P : PrelogSh A) := P.sheets.RegAt
abbrev RegOn (P : PrelogSh A) := P.sheets.RegOn

lemma raw_regAt {x : X} {m : P.Raw} (h : P.RegAt x m) : A.RegAt x (P.raw m) :=
  P.good.regAt h

lemma raw_regOn {W : Set X} {m : P.Raw} (h : P.RegOn W m) : A.RegOn W (P.raw m) :=
  P.good.regOn h

lemma Map.regAt (φ : P.Map Q a) {y : Y} {m : P.Raw} (h : P.RegAt (f y) m) :
    Q.RegAt y (φ.rawMap m) :=
  φ.good.regAt (h.pull f)

lemma Map.regOn (φ : P.Map Q a) {W : Set X} {m : P.Raw} (h : P.RegOn W m) :
    Q.RegOn (f ⁻¹' W) (φ.rawMap m) :=
  fun _ hx => φ.regAt (h hx)

lemma Injective.regAt_iff (h : P.Injective) {x : X} {m : P.Raw} :
    P.RegAt x m ↔ A.RegAt x (P.raw m) :=
  ⟨raw_regAt, P.good.reflect_regAt (Eventually.of_forall h)⟩

lemma exists_regAt (P : PrelogSh A) {x : X} (m : P.M x) :
    ∃ s, P.RegAt x s ∧ s x = m :=
  P.sheets.exists_regAt m

lemma isOpenSub_of_eventually {S : ∀ x, Submonoid (A x)}
    (h : ∀ x s, A.RegAt x s → s x ∈ S x → ∀ᶠ y in 𝓝 x, s y ∈ S y) :
    IsOpenSub S := by
  intro x a ha
  obtain ⟨s, hs, rfl⟩ := A.sheets.exists_regAt a
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hs.eventually.and (h x s hs ha))
  let V : TopologicalSpace.Opens X := ⟨U, ho⟩
  have hreg : A.RegOn V s := fun _ hy => (hu hy).1
  exact ⟨V, ⟨hx⟩, _, hreg.good, rfl, fun _ hy => (hu hy.down).2⟩

end Top

section Scheme

variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y}
variable {P : PrelogSh X.𝒪} {Q : PrelogSh Y.𝒪} {R : PrelogSh Z.𝒪}

def Map.schemeComp (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪) :
    P.Map R (g ≫ f).map𝒪 where
  stalk z := ((ψ.stalk z).comp (φ.stalk (g z))).ofEq (g.comp_mapOs f z).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => ψ.regAt (φ.regAt h)

def Map.schemeId (P : PrelogSh X.𝒪) : P.Map P (𝟙 X : X ⟶ X).map𝒪 where
  stalk x := (Prelog.Hom.id (P.stalk x)).ofEq (Scheme.Hom.id_mapOs x).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => h

@[simp] lemma Map.schemeComp_rawMap_apply (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪)
    (m : P.Raw) :
    (ψ.schemeComp φ).rawMap m = ψ.rawMap (φ.rawMap m) := rfl

@[simp] lemma Map.schemeId_rawMap : (Map.schemeId P).rawMap = MonoidHom.id _ := rfl

end Scheme

end PrelogSh

/-- A scheme equipped with a Zariski log structure. -/
structure LogSch where
  X : Scheme.{0}
  log : PrelogSh.{0,0,0} X.𝒪
  isLog : log.IsLog

namespace LogSch

structure Hom (S T : LogSch) where
  hom : S.X ⟶ T.X
  log : T.log.Map S.log hom.map𝒪

instance : Quiver LogSch := ⟨Hom⟩

variable {S T U : LogSch}

abbrev PL (S : LogSch) := S.log.bundle
abbrev M (S : LogSch) := S.log.M
abbrev α (S : LogSch) := S.log.α

abbrev site (S : LogSch) := TopSite S.X

abbrev Hom.geom (f : S ⟶ T) : Geom S.site T.site := TopSite.map f.hom.cts

abbrev Hom.pl (f : S ⟶ T) : T.PL.Map S.PL f.geom := f.log.bundle

def Hom.rawMap (f : S ⟶ T) : T.log.Raw →* S.log.Raw := f.log.rawMap

abbrev Hom.map (f : S ⟶ T) (x : S.X) : T.M (f.hom x) →* S.M x :=
  f.log.map x

lemma Hom.rawMap_apply (f : S ⟶ T) (m : T.log.Raw) (x : S.X) :
    f.rawMap m x = f.map x (m (f.hom x)) := rfl

@[ext] lemma Hom.ext {f g : S ⟶ T} (h : f.hom = g.hom)
    (h' : ∀ m, f.rawMap m = g.rawMap m) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases PrelogSh.Map.ext_raw (φ := φ) (φ' := ψ) h'
  rfl

instance : LargeCategory LogSch where
  id _ := ⟨𝟙 _, .schemeId _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.log.schemeComp g.log⟩
  id_comp _ := Hom.ext (Category.id_comp _) (fun _ => rfl)
  comp_id _ := Hom.ext (Category.comp_id _) (fun _ => rfl)
  assoc _ _ _ := Hom.ext (Category.assoc ..) (fun _ => rfl)

@[simp] lemma id_hom : (𝟙 S : S ⟶ S).hom = 𝟙 S.X := rfl
@[simp] lemma comp_hom (f : S ⟶ T) (g : T ⟶ U) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp] lemma id_rawMap : (𝟙 S : S ⟶ S).rawMap = MonoidHom.id _ := rfl
@[simp] lemma comp_rawMap (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).rawMap = f.rawMap.comp g.rawMap := rfl

@[simp] lemma id_geom : (𝟙 S : S ⟶ S).geom = Geom.id _ := TopSite.map_id
@[simp] lemma comp_geom (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).geom = g.geom.comp f.geom := TopSite.map_comp g.hom.cts f.hom.cts

def forget : LogSch ⥤ Scheme where
  obj S := S.X
  map f := f.hom

namespace Hom

@[simp] lemma comm_raw (f : S ⟶ T) (m : T.log.Raw) :
    S.log.raw (f.rawMap m) = f.hom.rawMap (T.log.raw m) := f.log.comm_raw m

lemma ext_of_inj (h : S.log.Injective) {f g : S ⟶ T} (e : f.hom = g.hom) : f = g :=
  Hom.ext e (fun _ => h.raw (by rw [comm_raw, comm_raw, e]))

def IsStrict (f : S ⟶ T) : Prop := f.log.IsStrict

namespace IsStrict

variable {f : S ⟶ T} {g : T ⟶ U}

lemma id (S : LogSch) : (𝟙 S : S ⟶ S).IsStrict :=
  fun x => (Prelog.Hom.IsStrict.id _).ofEq (Scheme.Hom.id_mapOs x).symm

lemma comp (hf : f.IsStrict) (hg : g.IsStrict) : (f ≫ g).IsStrict :=
  fun x => ((hf x).comp (hg (f.hom x))).ofEq (f.hom.comp_mapOs g.hom x).symm

lemma of_comp (h : (f ≫ g).IsStrict) (hg : g.IsStrict) : f.IsStrict :=
  fun x => Prelog.Hom.IsStrict.of_comp ((h x).ofEq (f.hom.comp_mapOs g.hom x)) (hg _)

lemma cartesian (hg : g.IsStrict) {f f' : S ⟶ T}
    (e : f.hom = f'.hom) (h : f ≫ g = f' ≫ g) : f = f' :=
  Hom.ext e <| PrelogSh.Map.IsStrict.raw_ext hg S.isLog f.log f'.log
    (by rw [e]) (by rw [e]; intros; rfl)
    (fun m => congrArg (fun k : S ⟶ U => k.rawMap m) h)

/-- Unique lift along a strict morphism. -/
def lift (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi : i ≫ g.hom = u.hom) :
    S ⟶ T :=
  ⟨i, PrelogSh.Map.IsStrict.descOf hg S.isLog i.map𝒪 u.log
    (by rw [← hi]; exact TopSite.map_comp g.hom.cts i.cts)
    (by intro; rw [← hi, Scheme.Hom.map𝒪_comp]; rfl)⟩

@[simp] lemma lift_hom (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi) :
    (hg.lift u i hi).hom = i := rfl

@[reassoc (attr := simp)]
lemma lift_comp (hg : g.IsStrict) (u : S ⟶ U) (i : S.X ⟶ T.X) (hi) :
    hg.lift u i hi ≫ g = u := by
  refine Hom.ext hi ?_
  exact PrelogSh.Map.IsStrict.descOf_rawMap hg S.isLog i.map𝒪 u.log _ _

lemma lift_strict (hg : g.IsStrict) {u : S ⟶ U} (hu : u.IsStrict)
    (i : S.X ⟶ T.X) (hi) : (hg.lift u i hi).IsStrict :=
  of_comp (by rw [lift_comp]; exact hu) hg

lemma mono (hg : g.IsStrict) [Mono g.hom] : Mono g :=
  ⟨fun _ _ h => hg.cartesian ((cancel_mono g.hom).mp (congrArg hom h)) h⟩

lemma isIso (hg : g.IsStrict) [IsIso g.hom] : IsIso g := by
  let := hg.mono
  let j := hg.lift (𝟙 U) (inv g.hom) (by simp)
  have e : j ≫ g = 𝟙 U := hg.lift_comp ..
  exact ⟨j, by rw [← cancel_mono g, Category.assoc, e]; simp, e⟩

lemma isPullback (hg : g.IsStrict) {r : S ⟶ U} {D : LogSch}
    {i : D ⟶ S} {j : D ⟶ T} (hi : i.IsStrict)
    (w : i ≫ r = j ≫ g) (sq : IsPullback i.hom j.hom r.hom g.hom) :
    IsPullback i j r g := by
  refine IsPullback.mk' w (fun _ _ _ e e' =>
    hi.cartesian (sq.hom_ext (congrArg hom e) (congrArg hom e')) e) ?_
  intro V a b hab
  obtain ⟨k, e, e'⟩ := sq.exists_lift a.hom b.hom (congrArg hom hab)
  refine ⟨hi.lift a k e, by simp, hg.cartesian e' ?_⟩
  rw [Category.assoc, ← w, lift_comp_assoc, hab]

end IsStrict

end Hom

variable {X Y Z : Scheme.{0}}

/-- Pullback of a log structure. -/
@[implicit_reducible]
def pull (T : LogSch) (i : X ⟶ T.X) : LogSch where
  X := X
  log := T.log.pull i.map𝒪
  isLog := T.log.pull_isLog _

def pullMap (T : LogSch) (i : X ⟶ T.X) : T.pull i ⟶ T :=
  ⟨i, T.log.pullMap i.map𝒪⟩

@[simp] lemma pullMap_hom (T : LogSch) (i : X ⟶ T.X) : (T.pullMap i).hom = i := rfl

lemma pullMap_strict (T : LogSch) (i : X ⟶ T.X) : (T.pullMap i).IsStrict :=
  T.log.pullMap_strict _

@[implicit_reducible]
def units (X : Scheme.{0}) : LogSch :=
  ⟨X, .units _, PrelogSh.units_isLog _⟩

lemma units_injective (X : Scheme.{0}) : (units X).log.Injective :=
  PrelogSh.units_injective _

def unitsMap (f : X ⟶ Y) : units X ⟶ units Y :=
  ⟨f, PrelogSh.unitsMap f.map𝒪⟩

@[simp] lemma unitsMap_hom (f : X ⟶ Y) : (unitsMap f).hom = f := rfl

lemma unitsMap_strict (f : X ⟶ Y) : (unitsMap f).IsStrict :=
  PrelogSh.unitsMap_strict f.map𝒪

def toUnits (S : LogSch) (f : S.X ⟶ X) : S ⟶ units X :=
  ⟨f, PrelogSh.fromUnits S.isLog _⟩

@[simp] lemma toUnits_hom (S : LogSch) (f : S.X ⟶ X) : (S.toUnits f).hom = f := rfl

lemma toUnits_ext {f g : S ⟶ units X} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases S.isLog.unique_units φ ψ
  rfl

@[simp] lemma unitsMap_id (X : Scheme.{0}) : unitsMap (𝟙 X) = 𝟙 _ :=
  toUnits_ext rfl

lemma unitsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    unitsMap (f ≫ g) = unitsMap f ≫ unitsMap g :=
  toUnits_ext rfl

@[implicit_reducible]
def unitsFunctor : Scheme ⥤ LogSch where
  obj := units
  map := unitsMap
  map_id := unitsMap_id
  map_comp := unitsMap_comp

/-- Triviality at a point. -/
def TrivialAt (S : LogSch) (x : S.X) : Prop := ∀ m, IsUnit (S.α x m)

lemma trivialAt_units (X : Scheme.{0}) (x : X) : (units X).TrivialAt x :=
  fun _ => Units.isUnit _

lemma Hom.trivialAt (f : S ⟶ T) {x : S.X} (h : S.TrivialAt x) :
    T.TrivialAt (f.hom x) := by
  intro m
  have hn := h (f.map x m)
  have e : S.α x (f.map x m) = f.hom.mapOs x (T.α (f.hom x) m) := f.log.comm x m
  rw [e] at hn
  exact (isUnit_map_iff (f.hom.mapOs x) _).mp hn

lemma Hom.IsStrict.trivialAt_iff {f : S ⟶ T} (hf : f.IsStrict) (x : S.X) :
    S.TrivialAt x ↔ T.TrivialAt (f.hom x) := by
  refine ⟨f.trivialAt, fun h m => ?_⟩
  obtain ⟨n, u, rfl⟩ := (hf x).surj (S.isLog x) m
  rw [map_mul, Prelog.IsLog.α_unit, Prelog.Hom.comm]
  exact ((h n).map _).mul u.isUnit

lemma Hom.IsStrict.of_trivial (f : S ⟶ T) (h : ∀ x, S.TrivialAt x) :
    f.IsStrict :=
  PrelogSh.Map.IsStrict.of_trivial f.log h

lemma strict_from_units (f : units X ⟶ T) : f.IsStrict :=
  .of_trivial f (trivialAt_units X)

/-- Map landing in the trivial locus. -/
def fromUnits (T : LogSch) (f : X ⟶ T.X) (h : ∀ x, T.TrivialAt (f x)) : units X ⟶ T :=
  ⟨f, PrelogSh.Map.ofInj f.map𝒪 (fun x m => ((h x m).map (f.map𝒪 x)).unit)
    (fun x m => ((h x m).map (f.map𝒪 x)).unit_spec) (units_injective X)⟩

@[simp] lemma fromUnits_hom (T : LogSch) (f : X ⟶ T.X) (h) : (T.fromUnits f h).hom = f := rfl

lemma fromUnits_ext {f g : units X ⟶ T} (h : f.hom = g.hom) : f = g :=
  Hom.ext_of_inj (units_injective X) h

section Divisorial

variable (X)

/-- The divisorial submonoid: germs invertible over a prescribed set. -/
def divisorialSub (U : Set X) (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y)}
  one_mem' := ⟨1, X.regAt_one x, rfl, Eventually.of_forall fun _ _ => isUnit_one⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl, es⟩ ⟨t, ht, rfl, et⟩
    refine ⟨s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [es, et] with _ h h' hy using (h hy).mul (h' hy)

lemma mem_divisorialSub (U : Set X) {x : X} {s : X.Raw} (hs : X.RegAt x s) :
    s x ∈ divisorialSub X U x ↔ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y) := by
  refine ⟨?_, fun h => ⟨s, hs, rfl, h⟩⟩
  rintro ⟨t, ht, e, h⟩
  filter_upwards [ht.eventuallyEq hs e, h] with y ey hy
  rwa [← ey]

lemma mem_divisorialSub_of_isUnit (U : Set X) {x : X} {a : X.Os x} (ha : IsUnit a) :
    a ∈ divisorialSub X U x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨s, hs, rfl, (hs.eventually_isUnit ha).mono fun _ h _ => h⟩

lemma divisorialSub_open (U : Set X) :
    PrelogSh.IsOpenSub (A := X.𝒪) (divisorialSub X U) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  have hs' := X.regAt_𝒪.mp hs
  have hu := (mem_divisorialSub X U hs').mp h
  filter_upwards [hs'.eventually, hu.eventually_nhds] with y hy h
  exact ⟨s, hy, rfl, h⟩

/-- Log structure of functions invertible over `U`. -/
@[implicit_reducible]
def divisorial (U : Set X) : LogSch where
  X := X
  log := .submonoid _ (divisorialSub_open X U)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorialSub_of_isUnit X U u.isUnit)

lemma divisorial_injective (U : Set X) : (divisorial X U).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorialSub_open X U)

lemma trivialAt_divisorial {U : Set X} {x : X} (hx : x ∈ U) :
    (divisorial X U).TrivialAt x := by
  rintro ⟨a, s, hs, rfl, h⟩
  exact h.self_of_nhds hx

variable {X} {U : Set X} {V : Set Y} {W : Set Z}

/-- A scheme map sending `U` into the trivial locus lifts (uniquely) to a
morphism from the divisorial log structure. -/
def fromDivisorial (T : LogSch) (f : X ⟶ T.X)
    (h : ∀ x ∈ U, T.TrivialAt (f x)) : divisorial X U ⟶ T where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x m => ⟨f.mapOs x (T.α (f x) m), by
      obtain ⟨s, hs, rfl⟩ := T.log.exists_regAt m
      refine ⟨f.rawMap (T.log.raw s),
        (T.X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)).map f x, rfl, ?_⟩
      exact Eventually.of_forall fun y hy => (h y hy (s (f y))).map (f.mapOs y)⟩)
    (fun _ _ => rfl) (divisorial_injective X U)

@[simp] lemma fromDivisorial_hom (T : LogSch) (f : X ⟶ T.X) (h : ∀ x ∈ U, T.TrivialAt (f x)) :
    (T.fromDivisorial f h).hom = f := rfl

lemma fromDivisorial_ext {f g : divisorial X U ⟶ T} (h : f.hom = g.hom) : f = g :=
  Hom.ext_of_inj (divisorial_injective X U) h

def divisorialMap (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    divisorial X U ⟶ divisorial Y V :=
  fromDivisorial _ f (fun _ hx => trivialAt_divisorial Y (h hx))

@[simp] lemma divisorialMap_hom (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    (divisorialMap f h).hom = f := rfl

@[simp] lemma divisorialMap_id (h : Set.MapsTo (𝟙 X : X ⟶ X) U U) :
    divisorialMap _ h = 𝟙 _ :=
  fromDivisorial_ext rfl

lemma divisorialMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : Set.MapsTo f U V)
    (k : Set.MapsTo g V W) :
    divisorialMap (f ≫ g) (U := U) (V := W) (fun _ hx => k (h hx)) =
      divisorialMap f h ≫ divisorialMap g k :=
  fromDivisorial_ext rfl

end Divisorial

end LogSch

/-- A log scheme over a fixed log base.

Lightweight version of `Over`, with cross-base morphisms `Map` over
a specified base morphism. The actual Hom type is the special case
`Map ... (𝟙 _)`. -/
structure LogFam (S : LogSch) where
  total : LogSch
  π : total ⟶ S

namespace LogFam

variable {S T U : LogSch}

abbrev X (A : LogFam S) := A.total.X
abbrev log (A : LogFam S) := A.total.log
abbrev site (A : LogFam S) := A.total.site

@[ext]
structure Map (A : LogFam S) (B : LogFam T) (u : S ⟶ T) where
  hom : A.total ⟶ B.total
  w : hom ≫ B.π = A.π ≫ u

variable {A A' : LogFam S} {B B' : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

attribute [reassoc] Map.w

lemma Map.w_hom (f : A.Map B u) :
    f.hom.hom ≫ B.π.hom = A.π.hom ≫ u.hom :=
  congrArg LogSch.Hom.hom f.w

def Map.comp (g : B.Map C v) (f : A.Map B u) : A.Map C (u ≫ v) :=
  ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w_assoc]⟩

@[simp] lemma Map.comp_hom (g : B.Map C v) (f : A.Map B u) :
    (g.comp f).hom = f.hom ≫ g.hom := rfl

def Map.castBase (f : A.Map B u) {u' : S ⟶ T} (e : u = u') : A.Map B u' :=
  ⟨f.hom, e ▸ f.w⟩

@[simp] lemma Map.castBase_hom (f : A.Map B u) {u' : S ⟶ T} (e : u = u') :
    (f.castBase e).hom = f.hom := rfl

instance : LargeCategory (LogFam S) where
  Hom A B := A.Map B (𝟙 _)
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := (g.comp f).castBase (Category.id_comp _)
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

@[ext] lemma hom_ext {f g : A ⟶ A'} (e : f.hom = g.hom) : f = g := Map.ext e

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 _ := rfl
@[simp] lemma comp_hom {A'' : LogFam S} (f : A ⟶ A') (g : A' ⟶ A'') :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

def homMk (f : A.total ⟶ A'.total) (h : f ≫ A'.π = A.π) : A ⟶ A' :=
  ⟨f, h.trans (Category.comp_id _).symm⟩

@[simp] lemma homMk_hom (f : A.total ⟶ A'.total) (h) :
    (homMk f h).hom = f := rfl

@[reassoc (attr := simp)] lemma Map.over (f : A ⟶ A') :
    f.hom ≫ A'.π = A.π := f.w.trans (Category.comp_id _)

def Map.pre (f : A.Map B u) (g : A' ⟶ A) : A'.Map B u :=
  (f.comp g).castBase (Category.id_comp _)

def Map.post (f : A.Map B u) (g : B ⟶ B') : A.Map B' u :=
  (Map.comp g f).castBase (Category.comp_id _)

@[simp] lemma Map.pre_hom (f : A.Map B u) (g : A' ⟶ A) :
    (f.pre g).hom = g.hom ≫ f.hom := rfl

@[simp] lemma Map.post_hom (f : A.Map B u) (g : B ⟶ B') :
    (f.post g).hom = f.hom ≫ g.hom := rfl

@[implicit_reducible]
def forget (S : LogSch) : LogFam S ⥤ LogSch where
  obj := total
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget S).Faithful := ⟨fun e => hom_ext e⟩

@[implicit_reducible]
def toOver (S : LogSch) : LogFam S ⥤ Over S where
  obj A := Over.mk A.π
  map f := Over.homMk f.hom f.over
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible]
def fromOver (S : LogSch) : Over S ⥤ LogFam S where
  obj A := ⟨A.left, A.hom⟩
  map f := homMk f.left (Over.w f)
  map_id _ := rfl
  map_comp _ _ := rfl

def overEquiv (S : LogSch) : LogFam S ≌ Over S where
  functor := toOver S
  inverse := fromOver S
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp A := Category.id_comp (𝟙 ((toOver S).obj A))

@[implicit_reducible]
def post (u : S ⟶ T) : LogFam S ⥤ LogFam T where
  obj A := ⟨A.total, A.π ≫ u⟩
  map f := homMk f.hom (Map.over_assoc f u)
  map_id _ := rfl
  map_comp _ _ := rfl

def postMap (A : LogFam S) (u : S ⟶ T) : A.Map ((post u).obj A) u :=
  ⟨𝟙 _, Category.id_comp _⟩

@[simp] lemma postMap_hom (A : LogFam S) (u : S ⟶ T) :
    (A.postMap u).hom = 𝟙 A.total := rfl

@[implicit_reducible]
def self (S : LogSch) : LogFam S := ⟨S, 𝟙 S⟩

namespace Map

/-- Strict boundary-compatible base change. -/
structure IsBC (f : A.Map B u) : Prop where
  strict : f.hom.IsStrict
  base : u.IsStrict
  sq : IsPullback f.hom.hom A.π.hom B.π.hom u.hom

variable {f : A.Map B u}

lemma IsBC.isPullback (h : f.IsBC) :
    IsPullback f.hom A.π B.π u :=
  h.base.isPullback h.strict f.w h.sq

lemma IsBC.id (A : LogFam S) : IsBC (𝟙 A) :=
  ⟨LogSch.Hom.IsStrict.id _, .id _, IsPullback.of_id_fst⟩

lemma IsBC.comp {g : B.Map C v} (hg : g.IsBC) (hf : f.IsBC) : (g.comp f).IsBC :=
  ⟨hf.strict.comp hg.strict, hf.base.comp hg.base, hf.sq.paste_horiz hg.sq⟩

variable {t : U ⟶ T}

def IsBC.lift (h : f.IsBC) (g : C.Map B t) (w : U ⟶ S) (e : w ≫ u = t) : C.Map A w :=
  ⟨h.isPullback.lift g.hom (C.π ≫ w) (by rw [g.w, Category.assoc, e]),
    h.isPullback.lift_snd ..⟩

@[reassoc (attr := simp)]
lemma IsBC.lift_hom (h : f.IsBC) (g : C.Map B t) (w : U ⟶ S) (e : w ≫ u = t) :
    (h.lift g w e).hom ≫ f.hom = g.hom :=
  h.isPullback.lift_fst ..

def IsBC.liftHom (h : f.IsBC) (g : A'.Map B u) : A' ⟶ A :=
  h.lift g (𝟙 S) (Category.id_comp _)

@[reassoc (attr := simp)]
lemma IsBC.liftHom_hom (h : f.IsBC) (g : A'.Map B u) :
    (h.liftHom g).hom ≫ f.hom = g.hom :=
  h.lift_hom ..

lemma IsBC.ext (h : f.IsBC) {w : U ⟶ S} {i j : C.Map A w}
    (e : i.hom ≫ f.hom = j.hom ≫ f.hom) : i = j :=
  Map.ext (h.isPullback.hom_ext e (i.w.trans j.w.symm))

end Map

section Pull

variable (B : LogFam T) (hu : u.IsStrict) {Y : Scheme.{0}} (i : Y ⟶ B.X) (j : Y ⟶ S.X)
variable (w : i ≫ B.π.hom = j ≫ u.hom)

/-- Form the strict pullback family over a given scheme square. -/
@[implicit_reducible]
def pull : LogFam S where
  total := B.total.pull i
  π := hu.lift (B.total.pullMap i ≫ B.π) j w.symm

@[simp] lemma pull_π_hom : (B.pull hu i j w).π.hom = j := rfl

def pullMap : (B.pull hu i j w).Map B u :=
  ⟨B.total.pullMap i, (hu.lift_comp (B.total.pullMap i ≫ B.π) j w.symm).symm⟩

@[simp] lemma pullMap_hom : (B.pullMap hu i j w).hom = B.total.pullMap i := rfl

lemma pullMap_isBC (sq : IsPullback i j B.π.hom u.hom) :
    (B.pullMap hu i j sq.w).IsBC :=
  ⟨B.total.pullMap_strict i, hu, sq⟩

end Pull

section BaseChange

-- Clients import pullbacks of schemes.
open Limits

variable [HasPullbacks Scheme.{0}]

/-- Base change along a strict morphism. -/
@[implicit_reducible]
def baseChange (B : LogFam T) (hu : u.IsStrict) : LogFam S :=
  B.pull hu (pullback.fst _ _) (pullback.snd _ _) pullback.condition

def cart (B : LogFam T) (hu : u.IsStrict) : (B.baseChange hu).Map B u :=
  B.pullMap hu _ _ _

lemma cart_isBC (B : LogFam T) (hu : u.IsStrict) : (B.cart hu).IsBC :=
  B.pullMap_isBC hu _ _ (.of_hasPullback ..)

def Map.baseChange (f : B ⟶ B') (hu : u.IsStrict) :
    B.baseChange hu ⟶ B'.baseChange hu :=
  (B'.cart_isBC hu).liftHom ((B.cart hu).post f)

@[reassoc (attr := simp)]
lemma Map.baseChange_cart (f : B ⟶ B') (hu : u.IsStrict) :
    (f.baseChange hu).hom ≫ (B'.cart hu).hom = (B.cart hu).hom ≫ f.hom :=
  (B'.cart_isBC hu).liftHom_hom _

@[implicit_reducible]
def baseChangeFunctor (hu : u.IsStrict) : LogFam T ⥤ LogFam S where
  obj B := B.baseChange hu
  map f := f.baseChange hu
  map_id B := (B.cart_isBC hu).ext (by simp)
  map_comp {B B' B''} f g := (B''.cart_isBC hu).ext (by simp)

end BaseChange

section Diagram

variable {J I : Type*} [Category* J] [Category* I]

/-- Natural family morphism over a map of bases. -/
@[ext]
structure DMap (F : J ⥤ LogFam S) (G : J ⥤ LogFam T) (u : S ⟶ T) where
  app (i : J) : (F.obj i).Map (G.obj i) u
  naturality {i j : J} (a : i ⟶ j) :
    (F.map a).hom ≫ (app j).hom = (app i).hom ≫ (G.map a).hom

attribute [reassoc] DMap.naturality

namespace DMap

variable {F F' : J ⥤ LogFam S} {G : J ⥤ LogFam T} {H : J ⥤ LogFam U}

def total (f : DMap F G u) : F ⋙ forget S ⟶ G ⋙ forget T where
  app i := (f.app i).hom
  naturality _ _ a := f.naturality a

def ofHom (f : F ⟶ F') : DMap F F' (𝟙 S) where
  app := f.app
  naturality a := congrArg Map.hom (f.naturality a)

def toHom (f : DMap F F' (𝟙 S)) : F ⟶ F' where
  app := f.app
  naturality _ _ a := hom_ext (f.naturality a)

def comp (g : DMap G H v) (f : DMap F G u) : DMap F H (u ≫ v) where
  app i := (g.app i).comp (f.app i)
  naturality a := (f.total ≫ g.total).naturality a

def castBase (f : DMap F G u) {u' : S ⟶ T} (e : u = u') : DMap F G u' where
  app i := (f.app i).castBase e
  naturality a := f.naturality a

def whisker (f : DMap F G u) (K : I ⥤ J) : DMap (K ⋙ F) (K ⋙ G) u where
  app i := f.app (K.obj i)
  naturality a := f.naturality (K.map a)

/-- Cartesian, including the strict base even for empty diagrams. -/
structure IsBC (f : DMap F G u) : Prop where
  base : u.IsStrict
  app (i) : (f.app i).IsBC

variable {f : DMap F G u}

lemma IsBC.comp {g : DMap G H v} (k : g.IsBC) (h : f.IsBC) : (g.comp f).IsBC :=
  ⟨h.base.comp k.base, fun i => (k.app i).comp (h.app i)⟩

def IsBC.lift (h : f.IsBC) {t : U ⟶ T} (g : DMap H G t) (w : U ⟶ S)
    (e : w ≫ u = t) : DMap H F w where
  app i := (h.app i).lift (g.app i) w e
  naturality {i j} a := by
    let li := (h.app i).lift (g.app i) w e
    let lj := (h.app j).lift (g.app j) w e
    suffices lj.pre (H.map a) = li.post (F.map a) from congrArg Map.hom this
    apply (h.app j).ext
    simp only [Map.pre_hom, Map.post_hom, Category.assoc, li, lj, f.naturality,
      Map.IsBC.lift_hom, Map.IsBC.lift_hom_assoc, g.naturality]

@[reassoc (attr := simp)] lemma IsBC.lift_hom (h : f.IsBC) {t : U ⟶ T}
    (g : DMap H G t) (w : U ⟶ S) (e : w ≫ u = t) (i : J) :
    ((h.lift g w e).app i).hom ≫ (f.app i).hom = (g.app i).hom :=
  (h.app i).lift_hom (g.app i) w e

end DMap

def dPost (F : J ⥤ LogFam S) (u : S ⟶ T) : DMap F (F ⋙ post u) u where
  app i := (F.obj i).postMap u
  naturality a := (Category.comp_id (F.map a).hom).trans (Category.id_comp _).symm

variable [Limits.HasPullbacks Scheme.{0}]

def dCart (G : J ⥤ LogFam T) (hu : u.IsStrict) :
    DMap (G ⋙ baseChangeFunctor hu) G u where
  app i := (G.obj i).cart hu
  naturality a := (G.map a).baseChange_cart hu

lemma dCart_isBC (G : J ⥤ LogFam T) (hu : u.IsStrict) : (dCart G hu).IsBC :=
  ⟨hu, fun _ => cart_isBC ..⟩

end Diagram

end LogFam

end OAI.NumberTheory.Transcendence
