module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.RingSh.DirectImage
public import OAI.NumberTheory.Transcendence.Sheets.Stalks
public import OAI.NumberTheory.Transcendence.TopSite.FunctorComparison
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}
local instance (f : X ⟶ Y) : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint


namespace AlgebraicGeometry.Scheme

variable (X)

@[implicit_reducible]
def ringRealization : RingSh.Realization X.𝒪 X.ringCatSheaf where
  topology_eq := TopSite.topology_eq X
  app := X.secEquiv
  naturality := X.secEquiv_res

def structureSheafIso :
    X.sheaf ≅ X.𝒪.toSheaf (TopSite.topology_eq X) :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U => (X.secEquiv U.unop).toCommRingCatIso)
    (fun i => ConcreteCategory.hom_ext _ _ (X.secEquiv_res i.unop))

def modEquivalence : ModSh.{0, 0, 0} X.𝒪 ≌ X.Modules :=
  X.ringRealization.modEquivalence

abbrev modFunctor := X.modEquivalence.functor

def modUnitIso :
    X.modFunctor.obj X.𝒪.self ≅ .unit X.ringCatSheaf :=
  X.ringRealization.unitIso

variable (M : ModSh.{0, 0, 0} X.𝒪)

/-- Sections comparison. -/
def modSec (U : X.Opens) : Γ(X.modFunctor.obj M, U) ≃+ M.Sec U :=
  X.ringRealization.modSec M U

lemma modSec_smul (U : X.Opens) (r : Γ(X, U)) s :
    X.modSec M U (r • s) = X.secEquiv U r • X.modSec M U s := rfl

lemma modSec_res {U V : X.Opens} (i : V ⟶ U) s :
    X.modSec M V ((X.modFunctor.obj M).presheaf.map i.op s) =
      M.res i (X.modSec M U s) := rfl

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.RingSh.Realization

/-- The Mathlib `PresheafOfModules` stalk action, for Scheme.Modules. -/
scoped instance (M : X.Modules) (x : X) :
    Module (X.Os x) (M.presheaf.stalk x) :=
  let M' : PresheafOfModules (X.presheaf ⋙ forget₂ _ RingCat) := M.val
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M'.presheaf x))

end OAI.NumberTheory.Transcendence.RingSh.Realization

namespace AlgebraicGeometry.Scheme

variable (X) (M : ModSh.{0, 0, 0} X.𝒪)

/-- Stalks comparison. -/
def modStalk (x : X) : (X.modFunctor.obj M).presheaf.stalk x ≃ₗ[X.Os x] M x where
  toAddEquiv := X.ringRealization.topModStalk M x
  map_smul' r s := X.ringRealization.topModStalk_smul_comm
    (R' := X.sheaf) M x (fun y => y) (fun _ _ _ => rfl) r s

lemma modStalk_germ (U : X.Opens) (x : X) (hx : x ∈ U) s :
    X.modStalk M x ((X.modFunctor.obj M).presheaf.germ U x hx s) =
      X.modSec M U s x ⟨hx⟩ :=
  X.ringRealization.topModStalk_germ M U x hx s

variable {M} {N : ModSh.{0, 0, 0} X.𝒪}

lemma modSec_map (f : M.Hom N) (U : X.Opens) s :
    X.modSec N U ((X.modFunctor.map f).app U s) = f.sec U (X.modSec M U s) := rfl

lemma modStalk_map (f : M.Hom N) (x : X) s :
    X.modStalk N x ((TopCat.Presheaf.stalkFunctor _ x).map
      (X.modFunctor.map f).mapPresheaf s) = f x (X.modStalk M x s) :=
  AbSh.topStalk_map f.toAbSh x s

lemma modSec_unit (U : X.Opens) (s : Γ(X, U)) :
    X.modSec X.𝒪.self U (X.modUnitIso.inv.app U s) = X.secEquiv U s := rfl

namespace Hom

variable {X} (f : X ⟶ Y)

theorem map𝒪_compatible : X.ringRealization.Compatible Y.ringRealization
    (TopSite.model f.base) f.map𝒪 f.toRingCatSheafHom :=
  f.secEquiv_app

def modPushIso :
    f.map𝒪.pushFunctor ⋙ Y.modFunctor ≅ X.modFunctor ⋙ Modules.pushforward f :=
  f.map𝒪_compatible.pushIso

def modPullIso :
    Y.modFunctor ⋙ Modules.pullback f ≅ f.map𝒪.pullFunctor ⋙ X.modFunctor :=
  f.map𝒪_compatible.pullIso

def modRestrictIso [IsOpenImmersion f] :
    Y.modFunctor ⋙ Modules.restrictFunctor f ≅ f.map𝒪.pullFunctor ⋙ X.modFunctor :=
  Functor.isoWhiskerLeft _ (Modules.restrictFunctorIsoPullback f) ≪≫ f.modPullIso

end Hom

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Scheme.Modules

variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {M M' : ModSh.{0, 0, 0} X.𝒪} {N N' : ModSh.{0, 0, 0} Y.𝒪} {P : ModSh.{0, 0, 0} Z.𝒪}
  (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

def schemePushArrow :
    Y.modFunctor.obj N ⟶ (pushforward f).obj (X.modFunctor.obj M) :=
  f.map𝒪_compatible.pushArrow u

lemma schemePushArrow_sec (U : Y.Opens) s :
    X.modSec M (f ⁻¹ᵁ U) (u.schemePushArrow.app U s) =
      u.app U (Y.modSec N U s) := rfl

lemma schemePushArrow_eq :
    u.schemePushArrow = Y.modFunctor.map u.transpose ≫ f.modPushIso.hom.app M :=
  f.map𝒪_compatible.pushArrow_eq u

lemma bijective_schemePushArrow :
    Function.Bijective (schemePushArrow : Map f.map𝒪 N M → _) :=
  f.map𝒪_compatible.bijective_pushArrow

lemma isIso_schemePushArrow : IsIso u.schemePushArrow ↔ u.IsPush :=
  f.map𝒪_compatible.isIso_pushArrow u

lemma schemePushArrow_id (M : ModSh.{0, 0, 0} X.𝒪) :
    (schemeId M).schemePushArrow = (pushforwardId X).inv.app (X.modFunctor.obj M) := rfl

lemma schemePushArrow_comp :
    (u.schemeComp v).schemePushArrow =
    v.schemePushArrow ≫ (pushforward g).map u.schemePushArrow ≫
      (pushforwardComp f g).hom.app (X.modFunctor.obj M) := rfl

lemma schemePushArrow_precomp (a : N'.Hom N) :
    (u.precomp a).schemePushArrow = Y.modFunctor.map a ≫ u.schemePushArrow := rfl

lemma schemePushArrow_postcomp (a : M.Hom M') :
    (u.postcomp a).schemePushArrow = u.schemePushArrow ≫
      (pushforward f).map (X.modFunctor.map a) := rfl

lemma schemePushArrow_congr {f' : X ⟶ Y} (u' : Map f'.map𝒪 N M) (h : f = f') :
    u.schemePushArrow ≫ (pushforwardCongr h).hom.app (X.modFunctor.obj M) =
      u'.schemePushArrow ↔ ∀ s, u.rawMap s = u'.rawMap s := by
  subst f'
  have e : (pushforwardCongr (rfl : f = f)).hom = 𝟙 _ := by
    ext M U s
    simp
  rw [e, NatTrans.id_app, Category.comp_id, bijective_schemePushArrow.injective.eq_iff]
  exact ⟨by rintro rfl _; rfl, ext_raw⟩

def schemePullArrow :
    (pullback f).obj (Y.modFunctor.obj N) ⟶ X.modFunctor.obj M :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm u.schemePushArrow

lemma homEquiv_schemePullArrow :
    (pullbackPushforwardAdjunction f).homEquiv _ _ u.schemePullArrow = u.schemePushArrow :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _

lemma schemePullArrow_eq :
    u.schemePullArrow = f.modPullIso.hom.app N ≫ X.modFunctor.map u.fromPull :=
  f.map𝒪_compatible.pullArrow_eq u

lemma bijective_schemePullArrow :
    Function.Bijective (schemePullArrow : Map f.map𝒪 N M → _) :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm.bijective.comp
    bijective_schemePushArrow

lemma isIso_schemePullArrow : IsIso u.schemePullArrow ↔ u.IsBC :=
  f.map𝒪_compatible.isIso_pullArrow u

lemma schemePullArrow_precomp (a : N'.Hom N) :
    (u.precomp a).schemePullArrow = (pullback f).map (Y.modFunctor.map a) ≫
      u.schemePullArrow := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [homEquiv_schemePullArrow, Adjunction.homEquiv_naturality_left,
    homEquiv_schemePullArrow, schemePushArrow_precomp]

lemma schemePullArrow_postcomp (a : M.Hom M') :
    (u.postcomp a).schemePullArrow = u.schemePullArrow ≫ X.modFunctor.map a := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [homEquiv_schemePullArrow, Adjunction.homEquiv_naturality_right,
    homEquiv_schemePullArrow, schemePushArrow_postcomp]

lemma schemePullArrow_congr {f' : X ⟶ Y} (u' : Map f'.map𝒪 N M) (h : f = f') :
    u.schemePullArrow = (pullbackCongr h).hom.app (Y.modFunctor.obj N) ≫
      u'.schemePullArrow ↔ ∀ s, u.rawMap s = u'.rawMap s := by
  subst f'
  change _ = 𝟙 _ ≫ _ ↔ _
  rw [Category.id_comp, bijective_schemePullArrow.injective.eq_iff]
  exact ⟨by rintro rfl _; rfl, ext_raw⟩

private lemma homEquiv_conj {C D : Type*} [Category* C] [Category* D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R')
    (α : L' ⟶ L) (β : R ⟶ R') (h : conjugateEquiv a b α = β)
    {c : C} {d : D} (f : L.obj c ⟶ d) :
    b.homEquiv _ _ (α.app c ≫ f) = a.homEquiv _ _ f ≫ β.app d := by
  erw [← h, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    NatTrans.naturality, ← Category.assoc, unit_conjugateEquiv,
    Category.assoc, ← Functor.map_comp]

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

private lemma homEquiv_id_aux {L R : C ⥤ C} (a : L ⊣ R)
    (α : L ⟶ 𝟭 C) (β : 𝟭 C ⟶ R) (h : conjugateEquiv .id a α = β) (c : C) :
    a.homEquiv c c (α.app c) = β.app c := by
  have q := homEquiv_conj _ _ _ _ h (c := c) (𝟙 c)
  erw [Adjunction.id.homEquiv_unit] at q
  change _ = (𝟙 c ≫ 𝟙 c) ≫ _ at q
  erw [Category.id_comp, Category.id_comp, Category.comp_id] at q
  exact q

private lemma homEquiv_comp_aux
    {L₁ : C ⥤ D} {L₂ : D ⥤ E} {L : C ⥤ E} {R₁ : D ⥤ C} {R₂ : E ⥤ D} {R : E ⥤ C}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a : L ⊣ R)
    (α : L ⟶ L₁ ⋙ L₂) (β : R₂ ⋙ R₁ ⟶ R)
    (h : conjugateEquiv (a₁.comp a₂) a α = β)
    {c : C} {d : D} {e : E} (f : L₁.obj c ⟶ d) (g : L₂.obj d ⟶ e) :
    a.homEquiv c e (α.app c ≫ L₂.map f ≫ g) =
      a₁.homEquiv c d f ≫ R₁.map (a₂.homEquiv d e g) ≫ β.app e := by
  rw [homEquiv_conj _ _ _ _ h, Adjunction.comp_homEquiv]
  dsimp only
  erw [_root_.Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc]

end

lemma schemePullArrow_id (M : ModSh.{0, 0, 0} X.𝒪) :
    (schemeId M).schemePullArrow = (pullbackId X).hom.app (X.modFunctor.obj M) := by
  apply ((pullbackPushforwardAdjunction _).homEquiv _ _).injective
  rw [homEquiv_schemePullArrow, schemePushArrow_id]
  exact (homEquiv_id_aux _ _ _ (conjugateEquiv_pullbackId_hom X) _).symm

lemma schemePullArrow_comp :
    (u.schemeComp v).schemePullArrow =
      (pullbackComp f g).inv.app (Z.modFunctor.obj P) ≫
      (pullback f).map v.schemePullArrow ≫ u.schemePullArrow := by
  apply ((pullbackPushforwardAdjunction _).homEquiv _ _).injective
  rw [homEquiv_schemePullArrow, schemePushArrow_comp,
    homEquiv_comp_aux _ _ _ _ _ (conjugateEquiv_pullbackComp_inv f g),
    homEquiv_schemePullArrow, homEquiv_schemePullArrow]

variable {Y' : Scheme.{0}} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
  {N'' : ModSh.{0, 0, 0} Y'.𝒪}

/-- For example, over a commutative square, the concrete square commutes
iff the Mathlib square of pullback arrows commutes. Taking some of the
maps to satisfy `IsBC` this describes base change of maps etc. -/
lemma schemePullArrow_square (u' : Map f'.map𝒪 N'' M) (v' : Map g'.map𝒪 P N'')
    (h : f ≫ g = f' ≫ g') :
    (pullbackComp f g).inv.app _ ≫ (pullback f).map v.schemePullArrow ≫ u.schemePullArrow =
      (pullbackCongr h).hom.app _ ≫
      (pullbackComp f' g').inv.app _ ≫
      (pullback f').map v'.schemePullArrow ≫ u'.schemePullArrow ↔
      ∀ s, u.rawMap (v.rawMap s) = u'.rawMap (v'.rawMap s) := by
  rw [← schemePullArrow_comp, ← schemePullArrow_comp, schemePullArrow_congr]
  rfl

end OAI.NumberTheory.Transcendence.ModSh.Map
