module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

def germData : RingSh.GermData X.Os where
  RegAt := X.RegAt
  congr := RegAt.congr
  eventually := RegAt.eventually
  exists_regAt := X.exists_regAt
  local_eq := RegAt.eventuallyEq
  zero := X.regAt_zero _
  one := X.regAt_one _
  add := RegAt.add
  neg := RegAt.neg
  mul := RegAt.mul

/-- The structure sheaf. -/
@[implicit_reducible]
def 𝒪 : RingSh (TopSite X) :=
  X.germData.ringSh

instance (M : ModSh X.𝒪) (x : X) : Module (X.Os x) (M x) := M.instModule x


lemma regAt_𝒪 {x : X} {s : X.Raw} : X.𝒪.RegAt x s ↔ X.RegAt x s :=
  X.germData.regAt_ringSh

lemma regOn_𝒪 {W : Set X} {s : X.Raw} : X.𝒪.RegOn W s ↔ X.RegOn W s :=
  ⟨fun h _ hx ↦ X.regAt_𝒪.mp (h hx), fun h _ hx ↦ X.regAt_𝒪.mpr (h _ hx)⟩

variable {X}

lemma RegAt.to𝒪 {x : X} {s : X.Raw} (h : X.RegAt x s) : X.𝒪.RegAt x s :=
  X.regAt_𝒪.mpr h

lemma RegOn.to𝒪 {W : Set X} {s : X.Raw} (h : X.RegOn W s) : X.𝒪.RegOn W s :=
  X.regOn_𝒪.mpr h

lemma RegAt.smul {M : ModSh X.𝒪} {x : X} {s : X.Raw} {t : M.Raw}
    (h : X.RegAt x s) (ht : M.RegAt x t) :
    M.RegAt x (s • t) := h.to𝒪.smul ht

lemma RegOn.smul {M : ModSh X.𝒪} {W : Set X} {s : X.Raw} {t : M.Raw}
    (h : X.RegOn W s) (ht : M.RegOn W t) :
    M.RegOn W (s • t) := h.to𝒪.smul ht

variable {Y Z : Scheme.{0}}

namespace Hom

variable (f : X ⟶ Y)

/-- Underlying continuous map. -/
abbrev cts : C(X, Y) := f.base.hom

lemma cts_apply (x : X) : f.cts x = f x := rfl

/-- The induced map of structure sheaves. -/
@[implicit_reducible]
def map𝒪 : RingSh.Map (TopSite.map f.cts) Y.𝒪 X.𝒪 where
  stalk := f.mapOs
  good := Sheets.map_pull_iff.mpr fun x _ hs ↦
    X.regAt_𝒪.mpr ((Y.regAt_𝒪.mp hs).map f x)

lemma map𝒪_stalk (x : X) : f.map𝒪 x = f.mapOs x := rfl

lemma map𝒪_stalk' (x : X) (y : Y) (h : f x = y) :
    f.map𝒪.stalk' x y h = f.mapOs' x y h := by
  subst y; rfl

lemma map𝒪_rawMap : f.map𝒪.rawMap = f.rawMap := rfl

lemma map𝒪_id :
    (𝟙 X : X ⟶ X).map𝒪 = RingSh.Map.topId X.𝒪 :=
  RingSh.Map.ext (funext id_mapOs)

lemma map𝒪_comp (g : Y ⟶ Z) :
    (f ≫ g).map𝒪 = f.map𝒪.topComp g.map𝒪 :=
  RingSh.Map.ext (funext (f.comp_mapOs g))

end Hom

variable (X)

/-- A regular function viewed as a section. -/
def toSec (U : X.Opens) (s : Γ(X, U)) : X.𝒪.Sec U :=
  X.𝒪.sheets.mkSec (fun x hx ↦ X.germOs U x hx.down s) <|
    (X.regOn_rawOf U s).to𝒪.good.congr fun _ hx ↦ X.rawOf_apply s hx.down

@[simp] lemma toSec_apply (U : X.Opens) (s : Γ(X, U)) (x : X) (hx) :
    X.toSec U s x hx = X.germOs U x hx.down s := rfl

/-- View a section as a regular function. -/
def fromSec (U : X.Opens) (s : X.𝒪.Sec U) : Γ(X, U) :=
  (X.regOn_𝒪.mp s.regOn_extend).sectionOf

@[simp] lemma germOs_fromSec (U : X.Opens) (s : X.𝒪.Sec U) (x : X) (hx : x ∈ U) :
    X.germOs U x hx (X.fromSec U s) = s x ⟨hx⟩ :=
  ((X.regOn_𝒪.mp s.regOn_extend).germOs_sectionOf x hx).trans (s.extend_of_mem hx)

/-- Ring identification on sections. -/
def secEquiv (U : X.Opens) : Γ(X, U) ≃+* X.𝒪.Sec U where
  toFun := X.toSec U
  invFun := X.fromSec U
  left_inv s := X.germOs_ext fun x hx ↦ X.germOs_fromSec U _ x hx
  right_inv s := by ext x hx; exact X.germOs_fromSec U s x hx.down
  map_add' _ _ := by ext x hx; exact map_add (X.germOs U x hx.down) _ _
  map_mul' _ _ := by ext x hx; exact map_mul (X.germOs U x hx.down) _ _

@[simp] lemma secEquiv_apply {U : X.Opens} (s : Γ(X, U)) (x : X) (hx) :
    X.secEquiv U s x hx = X.germOs U x hx.down s := rfl

@[simp] lemma germOs_secEquiv_symm {U : X.Opens} (s : X.𝒪.Sec U) (x : X) (hx : x ∈ U) :
    X.germOs U x hx ((X.secEquiv U).symm s) = s x ⟨hx⟩ :=
  X.germOs_fromSec U s x hx

@[simp] lemma secEquiv_extend {U : X.Opens} (s : Γ(X, U)) :
    (X.secEquiv U s).extend = X.rawOf U s := rfl

lemma secEquiv_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(X, U)) :
    X.secEquiv V (X.presheaf.map i.op s) = (X.secEquiv U s).res i := by
  ext x hx
  exact X.germOs_res i x hx.down s

variable {X}

lemma Hom.secEquiv_app (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    X.secEquiv (f ⁻¹ᵁ U) (f.app U s) = f.map𝒪.app U (Y.secEquiv U s) := by
  ext x hx
  exact (f.mapOs_germOs U x hx.down s).symm

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open AlgebraicGeometry

variable {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
  {M : ModSh X.𝒪} {N : ModSh Y.𝒪} {P : ModSh Z.𝒪}

variable (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

/-- Compose over the composite of scheme morphisms. -/
def schemeComp : Map (f ≫ g).map𝒪 P M where
  stalk x := {
    toFun := fun s ↦ u x (v (f x) s)
    map_add' := (u.topComp v x).map_add
    map_smul' r s := by
      rw [show (f ≫ g).map𝒪 x r = (f.map𝒪.topComp g.map𝒪) x r from
        DFunLike.congr_fun (f.comp_mapOs g x) r]
      exact (u.topComp v x).map_smulₛₗ r s }
  good := (u.topComp v).good

@[simp] lemma schemeComp_stalk_apply (x : X) (s : P (g (f x))) :
    u.schemeComp v x s = u x (v (f x) s) := rfl

@[simp] lemma schemeComp_rawMap_apply (s : P.Raw) :
    (u.schemeComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def schemeId (M : ModSh X.𝒪) : Map (𝟙 X : X ⟶ X).map𝒪 M M where
  stalk x := {
    toFun := fun s ↦ s
    map_add' _ _ := rfl
    map_smul' r s := by
      rw [show (𝟙 X : X ⟶ X).map𝒪 x r = r from
        DFunLike.congr_fun (Scheme.Hom.id_mapOs x) r]
      rfl }
  good := (topId M).good

@[simp] lemma schemeId_stalk_apply (x : X) (s : M x) :
    schemeId M x s = s := rfl

@[simp] lemma schemeId_rawMap_apply (s : M.Raw) : (schemeId M).rawMap s = s := rfl

lemma schemeComp_stalk'_apply (x : X) (y : Y) (z : Z) (e : f x = y)
    (e' : g y = z) (s : P z) :
    (u.schemeComp v).stalk' x z ((congrArg g e).trans e') s =
      u.stalk' x y e (v.stalk' y z e' s) := by
  subst y z; rfl

end OAI.NumberTheory.Transcendence.ModSh.Map
