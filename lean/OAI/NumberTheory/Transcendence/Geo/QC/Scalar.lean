module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Fallback
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear

/-!
# Actions on sheaves and scalars

* Use `M.ab` for the underlying abelian sheaf of a module. If
  `α : A →+* R.Sections`, do `letI := M.scalar α` for action of `A`
  on `M.ab`. This is for use with the Scalar API for `AbSh` and `CxSh`.
  For just a module structure on `M.Sections` prefer
  `letI := Module.compHom M.Sections α`; it's defeq to the action on
  `M.ab.Sections` via Scalar. Don't expect synthesis of `A`-module structure
  to work through different presentations; for example,
  `letI := M.scalar α` gives one on `M.ab.Sections`, but it might not be
  inferred on `M.Sections`. Likewise `R.Sections` acts on `M.Sections`
  but that action might not be inferred on `M.ab.Sections`.
* Module structure on an abelian sheaf: `F.Action R`. For example, if
  `F` is defeq `M.ab`, use `M.action`. Compatibility with a scalar
  structure: `Compat`. For maps: `IsMap`; for pullbacks: `IsPull`.
* Scalars on schemes: `f.spSections` for `f : X ⟶ Sp A`,
  and `spSec`, `spStalk`, all using `spCoord`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {S T : Site}
variable {R : RingSh S} {P : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

/-! ### Scalars through global sections -/

namespace RingSh

variable {D : S.pt → Type*} {d : Sheets D}

section
variable (R)

/-- Evaluate global sections. -/
def evalSections (p : S.pt) : R.Sections →+* R p :=
  R.eval _ p ()

lemma evalSections_apply (p : S.pt) (s : R.Sections) :
    R.evalSections p s = s p () := rfl

/-- Restrict global sections to an arbitrary sheet. -/
def toOver (d : Sheets D) : R.Sections →+* R.Over d :=
  R.pre { app := fun _ _ => (), map := fun _ _ _ => Sheets.global_const _ () _ }

lemma toOver_apply (s : R.Sections) (p : S.pt) (x : D p) :
    R.toOver d s p x = s p () := rfl

def toSec (U : S.Obj) : R.Sections →+* R.Sec U := R.toOver _

lemma toSec_apply (U : S.Obj) (s : R.Sections) (p : S.pt) (x : S.ptOver U p) :
    R.toSec U s p x = s p () := rfl

end

/-- Construct a scalar map from stalkwise maps. -/
def intoSections (φ : ∀ p, A →+* R p)
    (hφ : ∀ a, R.sheets.Global (fun p => φ p a)) : A →+* R.Sections where
  toFun a := R.sheets.mkGlobal _ (hφ a)
  map_zero' := by ext; exact map_zero (φ _)
  map_one' := by ext; exact map_one (φ _)
  map_add' _ _ := by ext; exact map_add (φ _) _ _
  map_mul' _ _ := by ext; exact map_mul (φ _) _ _

lemma intoSections_apply (φ : ∀ p, A →+* R p)
    (hφ : ∀ a, R.sheets.Global (fun p => φ p a)) (a : A) (p : S.pt) (x : Unit) :
    intoSections φ hφ a p x = φ p a := rfl

namespace Map
variable {f : Geom T S}

/-- Compatibility with scalars. -/
def LiesOver (φ : RingSh.Map f R P) (σ : A →+* B)
    (α : A →+* R.Sections) (β : B →+* P.Sections) : Prop :=
  φ.sections.comp α = β.comp σ

variable {φ : RingSh.Map f R P} {σ : A →+* B} {α : A →+* R.Sections} {β : B →+* P.Sections}

lemma LiesOver.sections (h : φ.LiesOver σ α β) (a : A) :
    φ.sections (α a) = β (σ a) := DFunLike.congr_fun h a

lemma LiesOver.stalk (h : φ.LiesOver σ α β) (p : T.pt) (a : A) :
    φ p (α a (f p) ()) = β (σ a) p () :=
  congrArg (fun s : P.Sections => s p ()) (h.sections a)

lemma liesOver_of_stalk (h : ∀ p a, φ p (α a (f p) ()) = β (σ a) p ()) :
    φ.LiesOver σ α β := by
  unfold LiesOver
  ext; exact h _ _

lemma LiesOver.over {E : T.pt → Type*} {e : Sheets E} (h : φ.LiesOver σ α β)
    (k : e.Hom (f.pullSheets d)) (a : A) :
    φ.over k (R.toOver d (α a)) = P.toOver e (β (σ a)) := by ext; exact h.stalk _ _

end Map
end RingSh

namespace ModSh

/-- Underlying abelian sheaf (use this variant for better scalar synthesis). -/
@[implicit_reducible] def ab (M : ModSh R) : AbSh S := M.toAbSh

section
variable (M : ModSh R) (α : A →+* R.Sections)

/-- Let scalars act on the abelian sheaf. -/
@[implicit_reducible] def scalar : M.ab.Scalar A where
  inst p := Module.compHom (M p) ((R.evalSections p).comp α)
  map a _ _ := M.good_smul ((α a).isGlobal _)

lemma scalar_smul (p : S.pt) (a : A) (x : M.ab.stalk p) :
    letI := M.scalar α
    a • x = α a p () • (show M p from x) := rfl

lemma scalar_smul_sections (a : A) (s : M.ab.Sections) :
    letI := M.scalar α
    a • s = α a • (show M.Sections from s) := rfl

lemma scalar_smul_over {D : S.pt → Type*} {d : Sheets D}
    (a : A) (s : d.Hom M.ab.sheets) :
    letI := M.scalar α
    a • s = R.toOver d (α a) • (show M.Over d from s) := rfl

lemma scalar_smul_sec {U : S.Obj} (a : A) (s : M.ab.Sec U) :
    letI := M.scalar α
    a • s = R.toSec U (α a) • (show M.Sec U from s) := rfl

end

section
variable {M M' : ModSh R} {N : ModSh P} {f : Geom T S}
variable {φ : RingSh.Map f R P}

def Hom.ab (u : M.Hom M') : M.ab.Hom M'.ab := u.toAbSh

lemma Hom.ab_app (u : M.Hom M') (p : S.pt) (x : M.ab.stalk p) :
    u.ab.app p x = u p x := rfl

lemma Hom.linear_ab (u : M.Hom M') (α : A →+* R.Sections) :
    letI := M.scalar α
    letI := M'.scalar α
    u.ab.Linear A :=
  fun p a x => map_smul (u p) (α a p ()) (show M p from x)

def Map.ab (u : Map φ M N) : (f.pullAb M.ab).Hom N.ab where
  app p := (u p).toAddMonoidHom
  map := u.good

lemma Map.ab_app (u : Map φ M N) (p : T.pt) (x : M.ab.stalk (f p)) :
    u.ab.app p x = u p x := rfl

lemma Map.semilinear_ab (u : Map φ M N) {σ : A →+* B}
    {α : A →+* R.Sections} {β : B →+* P.Sections} (h : φ.LiesOver σ α β) :
    letI := M.scalar α
    letI := N.scalar β
    u.ab.Semilinear σ := by
  intro p a x
  change u p (α a (f p) () • (show M _ from x)) = β (σ a) p () • u p x
  rw [LinearMap.map_smulₛₗ, h.stalk]

end
end ModSh

/-! ### Module structure on a given abelian sheaf -/

namespace AbSh

def actScalar {K : Type*} [Ring K] {F : AbSh S} (a : F.Scalar K)
    (p : S.pt) (r : K) (x : F.stalk p) : F.stalk p :=
  letI := a; r • x

/-- Auxiliary: extensionality for scalar structures. -/
lemma scalar_ext {K : Type*} [Ring K] {F : AbSh S} {a b : F.Scalar K}
    (h : ∀ p (r : K) (x : F.stalk p),
      actScalar a p r x = actScalar b p r x) :
    a = b := by
  obtain @⟨i, _⟩ := a
  obtain @⟨j, _⟩ := b
  obtain rfl : i = j := funext fun p => Module.ext (funext fun r => funext (h p r))
  rfl

/-- A module structure on an abelian sheaf.

Not an instance; one can have multiple actions. To work with the structural
scalar multiplication, use `a.smul` or use `•` on `a.modSh`.
-/
structure Action (F : AbSh S) (R : RingSh S) where
  [inst (p : S.pt) : Module (R p) (F.stalk p)]
  map : R.sheets.Map₂ F.sheets F.sheets (fun _ => (· • ·))

namespace Action

variable {F : AbSh S} {G : AbSh T}
variable (a : F.Action R) (b : G.Action P)

@[implicit_reducible] def modSh : ModSh R where
  stalk p := F.stalk p
  instModule := a.inst
  sheets := F.sheets
  good_zero := F.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h k => a.map h k

def smul (p : S.pt) (r : R p) (x : F.stalk p) : F.stalk p :=
  r • (show a.modSh p from x)

lemma ext {a a' : F.Action R} (h : ∀ p r x, a.smul p r x = a'.smul p r x) : a = a' := by
  obtain @⟨i, _⟩ := a
  obtain @⟨j, _⟩ := a'
  obtain rfl : i = j := funext fun p => Module.ext (funext fun r => funext (h p r))
  rfl

@[implicit_reducible] def scalar (α : A →+* R.Sections) : F.Scalar A :=
  a.modSh.scalar α

/-- Agreement with a scalar structure. -/
def Compat [F.Scalar A] (α : A →+* R.Sections) : Prop :=
  ∀ p (r : A) (x : F.stalk p), r • x = a.smul p (α r p ()) x

lemma compat_scalar (α : A →+* R.Sections) :
    letI := a.scalar α
    a.Compat α :=
  fun _ _ _ => rfl

lemma Compat.eq {a : F.Action R} [k : F.Scalar A] {α : A →+* R.Sections}
    (h : a.Compat α) : k = a.scalar α :=
  scalar_ext h

lemma compat_iff [k : F.Scalar A] (α : A →+* R.Sections) :
    a.Compat α ↔ k = a.scalar α :=
  ⟨Compat.eq, fun h => by subst k; exact compat_scalar a α⟩

section

variable {f : Geom T S}

/-- Action-preserving map. -/
def IsMap (φ : RingSh.Map f R P) (u : (f.pullAb F).Hom G) : Prop :=
  ∀ p r x, u.app p (a.smul (f p) r x) = b.smul p (φ p r) (u.app p x)

/-- Pullback of modules, by the base change criterion on stalks. -/
def IsPull (φ : RingSh.Map f R P) (u : (f.pullAb F).Hom G) : Prop :=
  ∀ p, IsBC (φ p) (show a.modSh (f p) → b.modSh p from u.app p)

variable {a b} {φ : RingSh.Map f R P} {u : (f.pullAb F).Hom G}

lemma IsPull.isMap (h : a.IsPull b φ u) : a.IsMap b φ u :=
  fun p => (h p).map_smul

def IsMap.map (h : a.IsMap b φ u) : ModSh.Map φ a.modSh b.modSh where
  stalk p := { u.app p with map_smul' := h p }
  good := u.map

lemma IsMap.map_stalk (h : a.IsMap b φ u) (p : T.pt) (x : a.modSh (f p)) :
    h.map p x = u.app p x := rfl

lemma IsMap.ab_map (h : a.IsMap b φ u) : h.map.ab = u := rfl

lemma IsPull.map_isBC (h : a.IsPull b φ u) (p : T.pt) :
    IsBC (φ p) (h.isMap.map p) := h p

lemma IsMap.semilinear [F.Scalar A] [G.Scalar B] {σ : A →+* B}
    {α : A →+* R.Sections} {β : B →+* P.Sections}
    (h : a.IsMap b φ u) (hφ : φ.LiesOver σ α β) (ha : a.Compat α) (hb : b.Compat β) :
    u.Semilinear σ := by
  rw [ha.eq, hb.eq]
  exact h.map.semilinear_ab hφ

end

end Action
end AbSh

namespace ModSh

@[implicit_reducible] def action (M : ModSh R) : M.ab.Action R where
  inst := M.instModule
  map _ _ _ := M.good_smul

lemma action_modSh {F : AbSh S} (a : F.Action R) : a.modSh.action = a := rfl

lemma modSh_action (M : ModSh R) : M.action.modSh = M := rfl

lemma compat_action (M : ModSh R) (α : A →+* R.Sections) :
    letI := M.scalar α
    M.action.Compat α := M.action.compat_scalar α

lemma Map.isMap_action {M : ModSh R} {N : ModSh P} {f : Geom T S}
    {φ : RingSh.Map f R P} (u : Map φ M N) : M.action.IsMap N.action φ u.ab :=
  fun p => (u p).map_smul'

end ModSh

namespace CxSh

section

variable (C : CxSh S) (a : ∀ i, (C.term i).Action R) (α : A →+* R.Sections)
variable (h : ∀ p {i j} (e : i+1 = j) r x,
  (C.stalk p).d e ((a i).smul p (α r p ()) x) =
    (a j).smul p (α r p ()) ((C.stalk p).d e x))

/-- Scalars on the complex given actions on each term and scalar-linearity
of the differential. -/
@[implicit_reducible]
def scalarOfAction
    (h : ∀ p {i j} (e : i+1 = j) r x,
      (C.stalk p).d e ((a i).smul p (α r p ()) x) =
        (a j).smul p (α r p ()) ((C.stalk p).d e x)) :
    C.Scalar A where
  scalar p := { inst := fun i => ((a i).scalar α).inst p, d_smul := h p }
  map i := ((a i).scalar α).map

lemma compat_scalarOfAction (i) :
    letI := C.scalarOfAction a α h
    (a i).Compat α :=
  fun _ _ _ => rfl

end

variable {C : CxSh S} {D : CxSh T} {f : Geom T S}

/-- `Hom.term` over fixed base. -/
def Hom.termMap (u : (f.pullCx C).Hom D) (i : ℤ) :
    (f.pullAb (C.term i)).Hom (D.term i) :=
  u.term i

lemma Hom.termMap_app (u : (f.pullCx C).Hom D) (i : ℤ) (p : T.pt) :
    (u.termMap i).app p = (u.app p).f i := rfl

lemma Hom.semilinear_iff_termMap [C.Scalar A] [D.Scalar B]
    (u : (f.pullCx C).Hom D) (σ : A →+* B) :
    u.Semilinear σ ↔ ∀ i, (u.termMap i).Semilinear σ :=
  ⟨fun h i p => h p i, fun h p i => h i p⟩

end CxSh

end OAI.NumberTheory.Transcendence

/-! ### Scalars on schemes -/

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]

/-- Action on a stalk. -/
def spStalk (f : X ⟶ Sp A) (x : X) : A →+* X.𝒪 x :=
  (Pi.evalRingHom X.Os x).comp f.spCoord

lemma spStalk_apply (f : X ⟶ Sp A) (x : X) (a : A) :
    f.spStalk x a = f.spCoord a x := rfl

/-- Action through global sections. -/
def spSections (f : X ⟶ Sp A) : A →+* X.𝒪.Sections :=
  RingSh.intoSections f.spStalk (fun a => Sheets.global_of_regAt
    (fun x => (f.regAt_spCoord a x).to𝒪))

lemma spSections_apply (f : X ⟶ Sp A) (a : A) (x : X) (u : Unit) :
    f.spSections a x u = f.spStalk x a := rfl

/-- Action through sections on an open. -/
def spSec (f : X ⟶ Sp A) (U : X.Opens) : A →+* X.𝒪.Sec U :=
  (X.𝒪.toSec U).comp f.spSections

lemma spSec_apply (f : X ⟶ Sp A) (U : X.Opens) (a : A) (x : X)
    (u : (TopSite X).ptOver U x) : f.spSec U a x u = f.spStalk x a := rfl

lemma comp_spStalk (h : Y ⟶ X) (f : X ⟶ Sp A) (y : Y) (a : A) :
    (h ≫ f).spStalk y a = h.map𝒪 y (f.spStalk (h y) a) :=
  congrFun (h.comp_spCoord f a) y

lemma spStalk_comp_map (f : X ⟶ Sp B) (σ : A →+* B) (x : X) (a : A) :
    (f ≫ Sp.map σ).spStalk x a = f.spStalk x (σ a) :=
  congrFun (f.spCoord_comp_map σ a) x

lemma comp_spSections (h : Y ⟶ X) (f : X ⟶ Sp A) :
    (h ≫ f).spSections = h.map𝒪.sections.comp f.spSections := by
  ext; exact h.comp_spStalk f _ _

lemma spSections_comp_map (f : X ⟶ Sp B) (σ : A →+* B) :
    (f ≫ Sp.map σ).spSections = f.spSections.comp σ := by
  ext; exact f.spStalk_comp_map σ _ _

lemma liesOver_spSections {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {h : Y ⟶ X} {σ : A →+* B}
    (e : h ≫ f = g ≫ Sp.map σ) :
    h.map𝒪.LiesOver σ f.spSections g.spSections := by
  unfold RingSh.Map.LiesOver
  rw [← comp_spSections, e, spSections_comp_map]

lemma comp_spSec (h : Y ⟶ X) (f : X ⟶ Sp A)
    {V : Y.Opens} {U : X.Opens} (e : V ≤ h ⁻¹ᵁ U) :
    (h ≫ f).spSec V = (h.map𝒪.appLE e).comp (f.spSec U) := by
  ext; exact h.comp_spStalk _ _ _

lemma spSec_comp_map (f : X ⟶ Sp B) (σ : A →+* B) (U : X.Opens) :
    (f ≫ Sp.map σ).spSec U = (f.spSec U).comp σ := by
  ext; exact f.spStalk_comp_map σ _ _

lemma spSec_eq (f : X ⟶ Sp A) (U : X.Opens) (a : A) :
    f.spSec U a = X.secEquiv U (f.appLE ⊤ U le_top (Sp.global a)) := by
  ext x hx
  rw [spSec_apply, spStalk_apply, spCoord_def, rawMap_apply, Sp.raw_eq_germ]
  erw [mapOs_germOs]
  exact (X.germOs_res (homOfLE (show U ≤ f ⁻¹ᵁ ⊤ from le_top)) x hx.down _).symm


end AlgebraicGeometry.Scheme.Hom
