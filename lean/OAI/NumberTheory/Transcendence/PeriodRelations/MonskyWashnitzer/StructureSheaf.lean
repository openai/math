module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Enhancement
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Enhancing the structure sheaf

Apply the completion/localization prescribed by a frame on sections,
and sheafify. The result is `Frame.ring`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open CategoryTheory AlgebraicGeometry

variable {O O' O'' K K' K'' : Type}
  [CommRing O] [CommRing O'] [CommRing O'']
  [CommRing K] [CommRing K'] [CommRing K'']
  (F : Frame O K) {G : Frame O' K'} {H : Frame O'' K''}
  {σ : O →+* O'} {μ : K →+* K'} {σ' : O' →+* O''} {μ' : K' →+* K''}

def structMap (X : SchFT O) (U : X.X.Opens) : O →+* Γ(X.X, U) :=
  (X.π.appLE ⊤ U (fun _ _ => trivial)).hom.comp Sp.global.toRingHom

lemma germ_appLE {X Y : Scheme.{0}} (f : Y ⟶ X)
    (U : X.Opens) (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) (x : Y) (hx : x ∈ V) (s : Γ(X,U)) :
    Y.germOs V x hx ((f.appLE U V e).hom s) = f.mapOs x (X.germOs U (f x) (e hx) s) := by
  erw [Scheme.Hom.mapOs_germOs]
  exact Y.germOs_res (homOfLE e) x hx _

lemma germ_structMap (X : SchFT O) (U : X.X.Opens) (x : X.X) (hx : x ∈ U) (a : O) :
    X.X.germOs U x hx (structMap X U a) = X.π.spCoord a x := by
  rw [structMap, RingHom.comp_apply]
  erw [germ_appLE X.π ⊤ U _ x hx,
    Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
  rfl

lemma res_structMap (X : SchFT O) {U V : X.X.Opens} (i : V ⟶ U) :
    (X.X.presheaf.map i.op).hom.comp (structMap X U) = structMap X V := by
  ext a
  apply X.X.germOs_ext
  intro x hx
  rw [RingHom.comp_apply, germ_structMap]
  exact (X.X.germOs_res i x hx _).trans (germ_structMap ..)

lemma appLE_structMap {X : SchFT O} {Y : SchFT O'}
    (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ)
    (U : X.X.Opens) (V : Y.X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.comp (structMap X U) = (structMap Y V).comp σ := by
  ext a
  apply Y.X.germOs_ext
  intro x hx
  erw [RingHom.comp_apply, RingHom.comp_apply, germ_appLE, germ_structMap, germ_structMap,
    ← Scheme.Hom.rawMap_apply, ← Scheme.Hom.comp_spCoord, hf,
    Scheme.Hom.spCoord_comp_map]

namespace Frame

variable (X : SchFT O)

abbrev E (U : X.X.Opens) := F.enhance (structMap X U)

def res {U V : X.X.Opens} (e : V ≤ U) : F.E X U →+* F.E X V :=
  F.map _ (res_structMap X (homOfLE e))

variable {U V T : X.X.Opens}

lemma res_tracks (e : V ≤ U) :
    Tracks (F.res X e) (X.X.presheaf.map (homOfLE e).op).hom :=
  F.tracks ..

lemma res_id (U : X.X.Opens) : F.res X (le_refl U) = RingHom.id _ := by
  apply (F.res_tracks ..).congr (Tracks.id ..)
  change (X.X.presheaf.map (𝟙 (Opposite.op U))).hom = _
  exact congrArg CommRingCat.Hom.hom (X.X.presheaf.map_id (Opposite.op U))

lemma res_comp (e : T ≤ V) (d : V ≤ U) :
    (F.res X e).comp (F.res X d) = F.res X (e.trans d) := by
  apply ((F.res_tracks ..).comp (F.res_tracks ..)).congr (F.res_tracks ..)
  change _ = (X.X.presheaf.map ((homOfLE d).op ≫ (homOfLE e).op)).hom
  rw [Functor.map_comp]; rfl

def presheaf : TopCat.Presheaf CommRingCat (TopCat.of X.X) where
  obj U := .of (F.E X U.unop)
  map i := CommRingCat.ofHom (F.res X i.unop.le)
  map_id _ := congrArg CommRingCat.ofHom (F.res_id ..)
  map_comp _ _ := congrArg CommRingCat.ofHom (F.res_comp ..).symm

def stalk (x : X.X) : Type := (F.presheaf X).stalk x

instance (x : X.X) : CommRing (F.stalk X x) :=
  inferInstanceAs (CommRing ((F.presheaf X).stalk x))

def germ (U : X.X.Opens) (x : X.X) (hx : x ∈ U) : F.E X U →+* F.stalk X x :=
  ((F.presheaf X).germ U x hx).hom

lemma exists_germ {x : X.X} (a : F.stalk X x) :
    ∃ U, ∃ hx : x ∈ U, ∃ s, F.germ X U x hx s = a :=
  (F.presheaf X).exists_germ_eq a

lemma germ_res (e : V ≤ U) (x : X.X) (hx : x ∈ V) (s : F.E X U) :
    F.germ X V x hx (F.res X e s) = F.germ X U x (e hx) s := by
  let rv := ((F.presheaf X).map (homOfLE e).op).hom
  have e₁ : (F.germ X V x hx).comp rv = F.germ X U x (e hx) :=
    congrArg CommRingCat.Hom.hom ((F.presheaf X).germ_res (homOfLE e) x hx)
  exact DFunLike.congr_fun (show (F.germ X V x hx).comp (F.res X e) = _ from e₁) s

lemma germ_eq {x : X.X} {hu : x ∈ U} {hv : x ∈ V} {s : F.E X U} {t : F.E X V}
    (e : F.germ X U x hu s = F.germ X V x hv t) :
    ∃ L, x ∈ L ∧ ∃ i : L ≤ U, ∃ j : L ≤ V, F.res X i s = F.res X j t := by
  obtain ⟨L,h,i,j,e⟩ := (F.presheaf X).germ_eq x hu hv s t e
  exact ⟨L,h,i.le,j.le,e⟩

lemma exists_germ₂ {x : X.X} (a b : F.stalk X x) :
    ∃ U, ∃ hx : x ∈ U, ∃ s t, F.germ X U x hx s = a ∧ F.germ X U x hx t = b := by
  obtain ⟨U,hx,s,rfl⟩ := F.exists_germ X a
  obtain ⟨V,hy,t,rfl⟩ := F.exists_germ X b
  exact ⟨U ⊓ V, ⟨hx,hy⟩, _, _, F.germ_res X inf_le_left ..,
    F.germ_res X inf_le_right ..⟩

/-- Ordinary regularity condition: locally a presheaf section. -/
def StalkReg (x : X.X) (a : ∀ y, F.stalk X y) : Prop :=
  ∃ U : X.X.Opens, x ∈ U ∧ ∃ s : F.E X U, ∀ y hy, a y = F.germ X U y hy s

lemma stalkReg₂ {x : X.X} {a b : ∀ y, F.stalk X y} (ha : F.StalkReg X x a)
    (hb : F.StalkReg X x b) :
    ∃ U : X.X.Opens, x ∈ U ∧ ∃ s t,
      (∀ y hy, a y = F.germ X U y hy s) ∧ ∀ y hy, b y = F.germ X U y hy t := by
  obtain ⟨U,hx,s,hs⟩ := ha
  obtain ⟨V,hy,t,ht⟩ := hb
  exact ⟨U ⊓ V, ⟨hx,hy⟩, _, _,
    fun y hy => (hs y hy.1).trans (F.germ_res X inf_le_left ..).symm,
    fun y hy => (ht y hy.2).trans (F.germ_res X inf_le_right ..).symm⟩

open Classical in
def raw (U : X.X.Opens) (s : F.E X U) (x : X.X) : F.stalk X x :=
  if h : x ∈ U then F.germ X U x h s else 0

lemma raw_apply (s : F.E X U) {x : X.X} (h : x ∈ U) :
    F.raw X U s x = F.germ X U x h s := dite_eq_left h

lemma stalkReg_raw (s : F.E X U) {x : X.X} (h : x ∈ U) :
    F.StalkReg X x (F.raw X U s) :=
  ⟨U,h,s,fun _ => F.raw_apply X s⟩

def germData : RingSh.GermData (F.stalk X) where
  RegAt := F.StalkReg X
  congr := by
    rintro x _ _ ⟨U,hx,s,hs⟩ e
    obtain ⟨v,hv,o,hv'⟩ := mem_nhds_iff.mp e
    exact ⟨U ⊓ ⟨v,o⟩, ⟨hx,hv'⟩, _, fun y hy => (hv hy.2).symm.trans
      ((hs y hy.1).trans (F.germ_res X inf_le_left ..).symm)⟩
  eventually := by
    rintro x a ⟨U,hx,s,hs⟩
    exact Filter.eventually_of_mem (U.isOpen.mem_nhds hx) fun _ hy => ⟨_,hy,s,hs⟩
  exists_regAt := by
    intro x a
    obtain ⟨U,hx,s,rfl⟩ := F.exists_germ X a
    exact ⟨_, F.stalkReg_raw X s hx, F.raw_apply X s hx⟩
  local_eq := by
    rintro x _ _ ⟨U,hx,s,hs⟩ ⟨V,hy,t,ht⟩ e
    rw [hs x hx,ht x hy] at e
    obtain ⟨L,h,i,j,e⟩ := F.germ_eq X e
    apply Filter.eventually_of_mem (L.isOpen.mem_nhds h)
    intro y h
    rw [hs y (i h),ht y (j h), ← F.germ_res X i y h,e,F.germ_res]
  zero := ⟨⊤,trivial,0,fun _ _ => (map_zero _).symm⟩
  one := ⟨⊤,trivial,1,fun _ _ => (map_one _).symm⟩
  add := by
    intro _ _ _ ha hb
    obtain ⟨U,hx,s,t,hs,ht⟩ := F.stalkReg₂ X ha hb
    exact ⟨U,hx,s+t,fun y hy => by rw [Pi.add_apply,hs y hy,ht y hy,map_add]⟩
  mul := by
    intro _ _ _ ha hb
    obtain ⟨U,hx,s,t,hs,ht⟩ := F.stalkReg₂ X ha hb
    exact ⟨U,hx,s*t,fun y hy => by rw [Pi.mul_apply,hs y hy,ht y hy,map_mul]⟩
  neg := by
    rintro _ _ ⟨U,hx,s,hs⟩
    exact ⟨U,hx,-s,fun y hy => by rw [Pi.neg_apply,hs y hy,map_neg]⟩

@[implicit_reducible]
def ring : RingSh (TopSite X.X) := (F.germData X).ringSh

lemma regAt_iff {x : X.X} {s : (F.ring X).Raw} :
    (F.ring X).RegAt x s ↔ ∃ U : X.X.Opens, x ∈ U ∧
      ∃ a : F.E X U, ∀ y hy, s y = F.germ X U y hy a :=
  (F.germData X).regAt_ringSh

lemma regOn_rep (a : F.E X U) {s : (F.ring X).Raw}
    (h : ∀ y hy, s y = F.germ X U y hy a) : (F.ring X).RegOn U s :=
  fun _ hx => (F.regAt_iff X).mpr ⟨U,hx,a,h⟩

lemma regOn_raw (a : F.E X U) : (F.ring X).RegOn U (F.raw X U a) :=
  F.regOn_rep X a (fun _ => F.raw_apply X a)

def toSec (U : X.X.Opens) : F.E X U →+* (F.ring X).Sec U where
  toFun s := (F.ring X).sheets.mkSec (fun y hy => F.germ X U y hy.down s)
    ((F.regOn_raw X s).good.congr (fun _ hy => F.raw_apply X s hy.down))
  map_zero' := by ext y hy; exact map_zero _
  map_one' := by ext y hy; exact map_one _
  map_add' _ _ := by ext y hy; exact map_add ..
  map_mul' _ _ := by ext y hy; exact map_mul ..

lemma toSec_apply (s : F.E X U) (x : X.X) (hx) :
    F.toSec X U s x hx = F.germ X U x hx.down s := rfl

/-! Maps -/

@[simp] lemma res_unit (e : V ≤ U) (a : Γ(X.X,U)) :
    F.res X e (F.unit (structMap X U) a) =
      F.unit (structMap X V) (X.X.presheaf.map (homOfLE e).op a) :=
  F.map_unit ..

@[simp] lemma res_scalars (e : V ≤ U) (a : K) :
    F.res X e (F.scalars (structMap X U) a) = F.scalars (structMap X V) a :=
  F.map_scalars ..

open Limits TopologicalSpace in
lemma exists_stalkLift {Z : TopCat.{0}} (P : TopCat.Presheaf CommRingCat Z)
    {A : Type} [CommRing A] (x : Z)
    (f : ∀ U : Opens Z, x ∈ U → P.obj (Opposite.op U) →+* A)
    (h : ∀ (U V : Opens Z) (i : V ⟶ U) (hx : x ∈ V),
      (f V hx).comp (P.map i.op).hom = f U (i.le hx)) :
    ∃ g : P.stalk x →+* A, ∀ U hx, g.comp (P.germ U x hx).hom = f U hx := by
  let c : Cocone ((OpenNhds.inclusion x).op ⋙ P) :=
    { pt := CommRingCat.of A
      ι :=
      { app := fun U => CommRingCat.ofHom (f _ U.unop.2)
        naturality := by
          intro U V i
          exact CommRingCat.hom_ext (h _ _ ((OpenNhds.inclusion x).map i.unop) V.unop.2) } }
  exact ⟨(colimit.desc _ c).hom, fun U hx =>
    congrArg CommRingCat.Hom.hom (colimit.ι_desc c (Opposite.op ⟨U,hx⟩))⟩

lemma exists_unitStalk (x : X.X) :
    ∃ g : X.X.Os x →+* F.stalk X x, ∀ U hx,
      g.comp (X.X.germOs U x hx) =
        (F.germ X U x hx).comp (F.unit (structMap X U)) := by
  apply exists_stalkLift X.X.presheaf
  intro U V i hx
  ext a
  change F.germ X V x hx (F.unit (structMap X V) (X.X.presheaf.map i.op a)) = _
  exact (congrArg _ (F.res_unit X i.le a).symm).trans (F.germ_res X i.le x hx _)

def ringUnit : X.X.𝒪.Hom (F.ring X) where
  stalk x := (F.exists_unitStalk X x).choose
  good := Sheets.map_of_regAt (by
    intro x a ha
    obtain ⟨U,hx,s,hs⟩ := X.X.regAt_𝒪.mp ha
    refine (F.regAt_iff X).mpr ⟨U,hx,F.unit (structMap X U) s,fun y hy => ?_⟩
    rw [hs y hy]
    exact DFunLike.congr_fun ((F.exists_unitStalk X y).choose_spec _ _) s)

lemma ringUnit_germ (x : X.X) (hx : x ∈ U) (s : Γ(X.X,U)) :
    F.ringUnit X x (X.X.germOs U x hx s) =
      F.germ X U x hx (F.unit (structMap X U) s) :=
  DFunLike.congr_fun ((F.exists_unitStalk X x).choose_spec _ hx) s

def constRaw : K →+* (F.ring X).Raw :=
  RingHom.pi (fun x => (F.germ X ⊤ x trivial).comp (F.scalars (structMap X ⊤)))

lemma constRaw_apply (a : K) (x : X.X) (hx : x ∈ U) :
    F.constRaw X a x = F.germ X U x hx (F.scalars (structMap X U) a) :=
  ((congrArg (F.germ X U x hx) (F.res_scalars X le_top a).symm).trans
    (F.germ_res X le_top x hx _)).symm

lemma regAt_constRaw (a : K) (x : X.X) : (F.ring X).RegAt x (F.constRaw X a) :=
  (F.regAt_iff X).mpr ⟨⊤,trivial,_,F.constRaw_apply X a⟩

lemma constRaw_ι (a : O) (x : X.X) :
    F.constRaw X (F.ι a) x = F.ringUnit X x (X.π.spCoord a x) := by
  erw [← germ_structMap X ⊤ x trivial, F.ringUnit_germ,
    F.constRaw_apply X _ x (U := ⊤) trivial, scalars_ι]

namespace Compatible

variable {F X} (c : F.Compatible G σ μ)
    {Y : SchFT O'} (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ)

def appLE (U : X.X.Opens) (L : Y.X.Opens) (e : L ≤ f ⁻¹ᵁ U) :
    F.E X U →+* G.E Y L :=
  c.map _ (appLE_structMap f hf U L e)

lemma appLE_tracks (U : X.X.Opens) (L : Y.X.Opens) (e : L ≤ f ⁻¹ᵁ U) :
    Tracks (c.appLE f hf U L e) (f.appLE U L e).hom :=
  c.tracks ..

variable {L M : Y.X.Opens}

@[simp] lemma appLE_unit (e : L ≤ f ⁻¹ᵁ U) (a : Γ(X.X,U)) :
    c.appLE f hf U L e (F.unit (structMap X U) a) =
      G.unit (structMap Y L) (f.appLE U L e a) :=
  c.map_unit ..

@[simp] lemma appLE_scalars (e : L ≤ f ⁻¹ᵁ U) (a : K) :
    c.appLE f hf U L e (F.scalars (structMap X U) a) =
      G.scalars (structMap Y L) (μ a) :=
  c.map_scalars ..

lemma res_appLE (e : L ≤ f ⁻¹ᵁ U) (d : M ≤ L) :
    (G.res Y d).comp (c.appLE f hf U L e) = c.appLE f hf U M (d.trans e) := by
  apply ((G.res_tracks ..).comp (c.appLE_tracks ..)).congr (c.appLE_tracks ..)
  exact congrArg CommRingCat.Hom.hom (f.appLE_map e (homOfLE d).op)

lemma appLE_res (e : V ≤ U) (d : L ≤ f ⁻¹ᵁ V) :
    (c.appLE f hf V L d).comp (F.res X e) = c.appLE f hf U L (fun _ h => e (d h)) := by
  apply ((c.appLE_tracks ..).comp (F.res_tracks ..)).congr (c.appLE_tracks ..)
  exact congrArg CommRingCat.Hom.hom (f.map_appLE d (homOfLE e).op)

lemma exists_stalkMap (y : Y.X) : ∃ g : F.stalk X (f y) →+* G.stalk Y y, ∀ U hy,
    g.comp (F.germ X U (f y) hy) =
      (G.germ Y (f ⁻¹ᵁ U) y hy).comp (c.appLE f hf _ _ le_rfl) := by
  apply exists_stalkLift (F.presheaf X)
  intro U V i hx
  have d : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ h => i.le h
  change RingHom.comp _ (F.res X i.le) = _
  rw [RingHom.comp_assoc, appLE_res, ← c.res_appLE f hf le_rfl d]
  ext a
  exact G.germ_res Y d y hx _

def ringMap : RingSh.Map (TopSite.map f.cts) (F.ring X) (G.ring Y) where
  stalk y := (c.exists_stalkMap f hf y).choose
  good := Sheets.map_pull_iff.mpr (by
    intro y a ha
    obtain ⟨U,hy,s,hs⟩ := (F.regAt_iff X).mp ha
    refine (G.regAt_iff Y).mpr
      ⟨f ⁻¹ᵁ U,hy,c.appLE f hf _ _ le_rfl s, fun z hz => ?_⟩
    change (c.exists_stalkMap f hf z).choose (a (f z)) = _
    rw [hs (f z) hz]
    exact DFunLike.congr_fun ((c.exists_stalkMap f hf z).choose_spec _ hz) s)

lemma ringMap_germ (y : Y.X) (hy : f y ∈ U) (s : F.E X U) :
    c.ringMap f hf y (F.germ X U (f y) hy s) =
      G.germ Y (f ⁻¹ᵁ U) y hy (c.appLE f hf _ _ le_rfl s) :=
  DFunLike.congr_fun ((c.exists_stalkMap f hf y).choose_spec _ hy) s

lemma ringMap_germLE (e : L ≤ f ⁻¹ᵁ U) (y : Y.X) (hy : y ∈ L) (s : F.E X U) :
    c.ringMap f hf y (F.germ X U (f y) (e hy) s) =
      G.germ Y L y hy (c.appLE f hf _ _ e s) := by
  erw [c.ringMap_germ f hf y (e hy) s, ← c.res_appLE f hf le_rfl e, RingHom.comp_apply,
    G.germ_res Y e y hy]

lemma ringMap_unit (y : Y.X) (a : X.X.Os (f y)) :
    c.ringMap f hf y (F.ringUnit X (f y) a) =
      G.ringUnit Y y (f.mapOs y a) := by
  obtain ⟨U,hx,s,rfl⟩ := X.X.exists_germOs_eq a
  erw [F.ringUnit_germ, ringMap_germ, appLE_unit,
    ← germ_appLE f _ _ le_rfl y hx, G.ringUnit_germ]

lemma ringMap_constRaw (y : Y.X) (a : K) :
    c.ringMap f hf y (F.constRaw X a (f y)) = G.constRaw Y (μ a) y := by
  erw [F.constRaw_apply X _ _ (U := ⊤) trivial, ringMap_germ,
    appLE_scalars]
  exact (G.constRaw_apply ..).symm

lemma appLE_id {τ : O →+* O} {μ₀ : K →+* K} (a : F.Compatible F τ μ₀)
    (h : 𝟙 X.X ≫ X.π = X.π ≫ Sp.map τ) (U : X.X.Opens) :
    a.appLE (𝟙 X.X) h U U le_rfl = RingHom.id _ := by
  apply (a.appLE_tracks ..).congr (Tracks.id ..)
  ext s
  apply X.X.germOs_ext
  intro x hx
  erw [germ_appLE]
  rw [Scheme.Hom.id_mapOs]
  rfl

lemma ringMap_id {τ : O →+* O} {μ₀ : K →+* K} (a : F.Compatible F τ μ₀)
    (h : 𝟙 X.X ≫ X.π = X.π ≫ Sp.map τ) :
    a.ringMap (𝟙 X.X) h = RingSh.Map.topId (F.ring X) := by
  apply RingSh.Map.ext; funext x; apply RingHom.ext
  intro w
  obtain ⟨U,hx,s,rfl⟩ := F.exists_germ X w
  have e := a.ringMap_germLE (𝟙 X.X) h (L := U) le_rfl x hx s
  rw [appLE_id] at e
  exact e

variable (d : G.Compatible H σ' μ')
    {Z : SchFT O''} (g : Z.X ⟶ Y.X) (hg : g ≫ Y.π = Z.π ≫ Sp.map σ')
    {τ : O →+* O''} {ν : K →+* K''} (a : F.Compatible H τ ν)
    (h : (g ≫ f) ≫ X.π = Z.π ≫ Sp.map τ)

lemma appLE_comp {W : Z.X.Opens} (e : L ≤ f ⁻¹ᵁ U) (k : W ≤ g ⁻¹ᵁ L) :
    (d.appLE g hg L W k).comp (c.appLE f hf U L e) =
      a.appLE (g ≫ f) h U W (fun _ h => e (k h)) := by
  apply ((d.appLE_tracks ..).comp (c.appLE_tracks ..)).congr (a.appLE_tracks ..)
  exact congrArg CommRingCat.Hom.hom (g.appLE_comp_appLE f _ _ _ e k)

lemma ringMap_comp :
    a.ringMap (g ≫ f) h = (d.ringMap g hg).topComp (c.ringMap f hf) := by
  apply RingSh.Map.ext; funext z; apply RingHom.ext
  intro w
  change a.ringMap (g ≫ f) h z w = d.ringMap g hg z (c.ringMap f hf (g z) w)
  obtain ⟨U,hz,s,rfl⟩ := F.exists_germ X w
  refine (a.ringMap_germ (g ≫ f) h z hz s).trans ?_
  symm
  refine (congrArg (d.ringMap g hg z) (c.ringMap_germ f hf (g z) hz s)).trans ?_
  refine (d.ringMap_germ ..).trans ?_
  exact congrArg (H.germ Z _ z hz)
    (DFunLike.congr_fun (c.appLE_comp f hf d g hg a h le_rfl le_rfl) s)

end Compatible
end Frame
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
