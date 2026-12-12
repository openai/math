module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Diagram
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramLinear

/-!
# Complex underlying CDGA coefficients

For `CDGASh` and `CDGACoeffs`:

* `A.cx`: the underlying sheaf complex.
* `Arrow.cx` and `Map.cx`: the induced arrow.
* `Map.cxHom` for a vertical map.
* `A.ConstMap R`: a map to degree-zero cycles. Yields
  `scalar : A.cx.Scalar R` and `single`: a complex morphism
  from the constant sheaf on `Cx.single 0 R`.
* `ConstMap.Maps`: compatibility with arrows, implying semilinearity.

Mind that over ℤ this action needn't be definitionally equal to
ordinary integer scalar multiplication. We've used the action
via multiplication here (`CDGA.scalar`). As usual, there is still
*propositional* equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory
variable {J : Type*} [Category* J]
variable {I : Type*} [Category* I]

attribute [local implicit_reducible] Geom.comp Geom.id Sites.Map.id

/-! ## Complex -/

namespace CDGASh

variable {S : Site} {T : Site} {U : Site}

/-- Complex on the pieces. -/
@[implicit_reducible]
def cx (A : CDGASh S) : CxSh S where
  stalk p := (A.stalk p).cx
  sheets := A.pieceSheets
  additive := A.pieceSheets_additive
  d_map := A.map_diff

lemma cx_stalk (A : CDGASh S) (p) : A.cx.stalk p = (A.stalk p).cx := rfl

lemma cx_sheets (A : CDGASh S) (i) : A.cx.sheets i = A.pieceSheets i := rfl

variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U}
variable {A' : CDGASh S} {B' : CDGASh T}
variable {f : Geom T S} {g : Geom U T}

namespace Arrow

@[implicit_reducible]
def cx (u : A.Arrow B) : A.cx.Arrow B.cx where
  base := u.base
  app p := (u.app p).cx
  map := u.toMap.map_piece

lemma cx_app (u : A.Arrow B) (p) : u.cx.app p = (u.app p).cx := rfl

lemma cx_base (u : A.Arrow B) : u.cx.base = u.base := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

end Arrow

namespace Map

@[implicit_reducible]
def cx (u : Map f A B) : A.cx.Arrow B.cx := u.arrow.cx

lemma cx_app (u : Map f A B) (p) : u.cx.app p = (u.app p).cx := rfl

lemma cx_base (u : Map f A B) : u.cx.base = f := rfl

lemma arrow_cx (u : Map f A B) : u.arrow.cx = u.cx := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : Map g B C) (u : Map f A B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

@[simp] lemma pre_cx (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).cx = u.cx.comp v.cx :=
  congrArg Arrow.cx (u.pre_arrow v)

@[simp] lemma post_cx (u : Map f A B) (v : B.Hom B') :
    (u.post v).cx = v.cx.comp u.cx :=
  congrArg Arrow.cx (u.post_arrow v)

def cxHom (u : A.Hom A') : A.cx.Hom A'.cx where
  app p := (u.app p).cx
  map i := by
    have h := u.map_piece i
    rw [Geom.pull_id] at h
    exact h

lemma cxHom_app (u : A.Hom A') (p) : u.cxHom.app p = (u.app p).cx := rfl

@[simp] lemma cxHom_arrow (u : A.Hom A') : u.cxHom.arrow = u.cx := rfl

end Map

end CDGASh

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

@[implicit_reducible]
def cx (A : CDGACoeffs S) : Coeffs S where
  obj i := (A.obj i).cx
  move f := (A.move f).cx.hom
  move_id i := congrArg CDGASh.Arrow.cx (A.move_id i)
  move_comp f g := congrArg CDGASh.Arrow.cx (A.move_comp f g)

lemma cx_obj (A : CDGACoeffs S) (i) : A.cx.obj i = (A.obj i).cx := rfl

lemma cx_map (A : CDGACoeffs S) {i j} (g : i ⟶ j) :
    A.cx.map g = (A.move g).cx := rfl

lemma cx_atPt (A : CDGACoeffs S) {i j} (g : i ⟶ j) (p) :
    A.cx.atPt g p = ((A.move g).app p).cx := rfl

variable {A : CDGACoeffs S} {B : CDGACoeffs T} {C : CDGACoeffs U}
variable {A' : CDGACoeffs S} {B' : CDGACoeffs T}
variable {f : T.Map S} {g : U.Map T}

namespace Arrow

@[implicit_reducible]
def cx (u : A.Arrow B) : A.cx.Arrow B.cx where
  app i := (u.app i).cx
  naturality f := congrArg CDGASh.Arrow.cx (u.naturality f)

lemma cx_app (u : A.Arrow B) (i) : u.cx.app i = (u.app i).cx := rfl

lemma cx_base (u : A.Arrow B) : u.cx.base = u.base := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

end Arrow

namespace Map

@[implicit_reducible]
def cx (u : Map f A B) : A.cx.Arrow B.cx := u.arrow.cx

lemma cx_app (u : Map f A B) (i) : u.cx.app i = (u.app i).cx := rfl

lemma cx_base (u : Map f A B) : u.cx.base = f := rfl

lemma arrow_cx (u : Map f A B) : u.arrow.cx = u.cx := rfl

@[simp] lemma id_cx : (id A).cx = .id _ := rfl

@[simp] lemma comp_cx (v : Map g B C) (u : Map f A B) :
    (v.comp u).cx = v.cx.comp u.cx := rfl

@[simp] lemma pre_cx (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).cx = u.cx.comp v.cx :=
  congrArg Arrow.cx (u.pre_arrow v)

@[simp] lemma post_cx (u : Map f A B) (v : B.Hom B') :
    (u.post v).cx = v.cx.comp u.cx :=
  congrArg Arrow.cx (u.post_arrow v)

def cxHom (u : A.Hom A') : A.cx.Hom A'.cx where
  app i := (u.app i).cxHom
  commute f p := congrArg CDGA.Hom.cx (u.comm f p)

lemma cxHom_app (u : A.Hom A') (i) : u.cxHom.app i = (u.app i).cxHom := rfl

@[simp] lemma cxHom_arrow (u : A.Hom A') : u.cxHom.arrow = u.cx := rfl

end Map

lemma reindex_cx (F : I ⥤ J) : (A.reindex F).cx = A.cx.pre F := rfl

lemma preMap_cx {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).cx = A.cx.preMap η := rfl

lemma Map.reindex_cx (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).cx = u.cx.pre F := rfl

end CDGACoeffs

/-! ## Constant coefficients -/

namespace CDGASh

variable {X : CDGA} {Y : CDGA}
variable {S : Site} {T : Site}

def cxOfConst (S : Site) (X : CDGA) :
    (CxSh.const S X.cx).Hom (const S X).cx where
  app _ := .id _
  map i := by rw [cx_sheets, const_pieceSheets]; exact Sheets.Map.id _

def cxToConst (S : Site) (X : CDGA) :
    (const S X).cx.Hom (CxSh.const S X.cx) where
  app _ := .id _
  map i := by rw [cx_sheets, const_pieceSheets]; exact Sheets.Map.id _

lemma cxOfConst_app (p) : (cxOfConst S X).app p = .id X.cx := rfl
lemma cxToConst_app (p) : (cxToConst S X).app p = .id X.cx := rfl

@[simp] lemma cxOfConst_comp : (cxOfConst S X).comp (cxToConst S X) = .id _ := rfl
@[simp] lemma cxToConst_comp : (cxToConst S X).comp (cxOfConst S X) = .id _ := rfl

lemma cxOfConst_nat (f : Geom T S) (u : X.Hom Y) :
    (constMap f u).cx.comp (cxOfConst S X).arrow =
      (cxOfConst T Y).arrow.comp (.const f u.cx) :=
  CxSh.Arrow.ext (f.id_comp.trans f.comp_id.symm) fun _ => .rfl

lemma cxToConst_nat (f : Geom T S) (u : X.Hom Y) :
    (cxToConst T Y).arrow.comp (constMap f u).cx =
      (CxSh.Arrow.const f u.cx).comp (cxToConst S X).arrow :=
  CxSh.Arrow.ext (f.comp_id.trans f.id_comp.symm) fun _ => .rfl

end CDGASh

namespace CDGACoeffs

variable {X : CDGA} {Y : CDGA}
variable {S : Sites J} {T : Sites J}

def cxOfConst (S : Sites J) (X : CDGA) :
    (Coeffs.const S X.cx).Hom (const S X).cx where
  app _ := CDGASh.cxOfConst _ X
  commute _ _ := rfl

def cxToConst (S : Sites J) (X : CDGA) :
    (const S X).cx.Hom (Coeffs.const S X.cx) where
  app _ := CDGASh.cxToConst _ X
  commute _ _ := rfl

lemma cxOfConst_app (i) : (cxOfConst S X).app i = CDGASh.cxOfConst _ X := rfl
lemma cxToConst_app (i) : (cxToConst S X).app i = CDGASh.cxToConst _ X := rfl

@[simp] lemma cxOfConst_comp : (cxOfConst S X).comp (cxToConst S X) = .id _ := rfl
@[simp] lemma cxToConst_comp : (cxToConst S X).comp (cxOfConst S X) = .id _ := rfl

lemma cxOfConst_nat (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).cx.comp (cxOfConst S X).arrow =
      (cxOfConst T Y).arrow.comp (.const f u.cx) :=
  Coeffs.Arrow.ext (funext fun _ => CDGASh.cxOfConst_nat ..)

lemma cxToConst_nat (f : T.Map S) (u : X.Hom Y) :
    (cxToConst T Y).arrow.comp (constMap f u).cx =
      (Coeffs.Arrow.const f u.cx).comp (cxToConst S X).arrow :=
  Coeffs.Arrow.ext (funext fun _ => CDGASh.cxToConst_nat ..)

end CDGACoeffs

/-! ## Scalar -/

variable {R : Type*} {R' : Type*} {R'' : Type*}
  [CommRing R] [CommRing R'] [CommRing R'']

namespace CDGASh

variable {S : Site} {T : Site} {U : Site}

variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U}
variable {A' : CDGASh S} {B' : CDGASh T}
variable {f : Geom T S} {g : Geom U T}

@[ext] structure ConstMap (A : CDGASh S) (R : Type*) [CommRing R] where
  app (p : S.pt) : R →+* (A.stalk p).constants
  global (r : R) : A.constants.sheets.Global (fun p => app p r)

namespace ConstMap

variable (c : A.ConstMap R)

lemma global_val (r : R) :
    A.sheets.Global (fun p => (c.app p r).val.val) :=
  A.constants_map.global (c.global r)

def ofSections (φ : R →+* A.constants.Sections) : A.ConstMap R where
  app p := (A.constants.eval (Sheets.const S Unit) p ()).comp φ
  global r := (φ r).isGlobal

def sections : R →+* A.constants.Sections where
  toFun r := Sheets.mkGlobal _ _ (c.global r)
  map_zero' := Sheets.Hom.ext (funext fun p => funext fun _ => map_zero (c.app p))
  map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (c.app p))
  map_add' _ _ := Sheets.Hom.ext (funext fun p => funext fun _ => map_add (c.app p) _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun p => funext fun _ => map_mul (c.app p) _ _)

@[simp] lemma sections_apply (r) (p) (x) : c.sections r p x = c.app p r := rfl

@[simp] lemma ofSections_app (φ : R →+* A.constants.Sections) (p) (r) :
    (ofSections φ).app p r = φ r p () := rfl

@[simp] lemma ofSections_sections : ofSections c.sections = c := rfl

@[simp] lemma sections_ofSections (φ : R →+* A.constants.Sections) :
    (ofSections φ).sections = φ := rfl

def pre (σ : R' →+* R) : A.ConstMap R' where
  app p := (c.app p).comp σ
  global r := c.global (σ r)

def post (u : A.Arrow B) : B.ConstMap R where
  app p := (u.app p).constants.comp (c.app (u.base p))
  global r := u.toMap.constants.good.global (u.base.pull_global (c.global r))

@[simp] lemma pre_app (σ : R' →+* R) (p) :
    (c.pre σ).app p = (c.app p).comp σ := rfl

@[simp] lemma post_app (u : A.Arrow B) (p) :
    (c.post u).app p = (u.app p).constants.comp (c.app (u.base p)) := rfl

def const (S : Site) {D : CDGA} (φ : R →+* D.constants) :
    (CDGASh.const S D).ConstMap R where
  app _ := φ
  global r _ := Sheets.global_const S (φ r).val.val _

@[simp] lemma const_app {D : CDGA} (φ : R →+* D.constants) (p) :
    (const S φ).app p = φ := rfl

@[implicit_reducible]
def scalar : A.cx.Scalar R where
  scalar p := (A.stalk p).scalar (c.app p)
  map i r _ _ h := (c.global_val r _).mul (A.map_piece_val i h)

lemma scalar_smul (p) (r : R) {i} (x : (A.cx.stalk p).E i) :
    letI := c.scalar
    (r • x).val = (c.app p r).val.val * x.val := rfl

def single : (CxSh.const S (Cx.single 0 R)).Hom A.cx where
  app p := (A.stalk p).singleMap (c.app p)
  map _ := Sheets.map_from_const (fun x _ => c.global_val (Cx.single.val x) _)

lemma single_app (p) : c.single.app p = (A.stalk p).singleMap (c.app p) := rfl

lemma single_linear :
    letI := c.scalar
    c.single.Linear R :=
  fun p => CDGA.singleMap_linear_base (c.app p)

lemma pre_scalar (σ : R' →+* R) :
    letI := c.scalar
    (c.pre σ).scalar = A.cx.compHom σ := rfl

@[simp] lemma pre_id : c.pre (.id R) = c := rfl

@[simp] lemma post_id : c.post (.id A) = c := rfl

lemma pre_pre (σ : R' →+* R) (τ : R'' →+* R') :
    (c.pre σ).pre τ = c.pre (σ.comp τ) := rfl

lemma post_post (u : A.Arrow B) (v : B.Arrow C) :
    (c.post u).post v = c.post (v.comp u) := rfl

lemma post_pre (u : A.Arrow B) (σ : R' →+* R) :
    (c.post u).pre σ = (c.pre σ).post u := rfl

def Maps (d : B.ConstMap R') (σ : R →+* R') (u : A.Arrow B) : Prop :=
  c.post u = d.pre σ

lemma Maps.id : c.Maps c (.id R) (.id A) := rfl

lemma maps_post (u : A.Arrow B) : c.Maps (c.post u) (.id R) u := rfl

lemma maps_pre (σ : R' →+* R) : (c.pre σ).Maps c σ (.id _) := rfl

variable {c} {d : B.ConstMap R'} {σ : R →+* R'} {u : A.Arrow B}

lemma Maps.comp {e : C.ConstMap R''} {τ : R' →+* R''} {v : B.Arrow C}
    (k : d.Maps e τ v) (h : c.Maps d σ u) :
    c.Maps e (τ.comp σ) (v.comp u) := by
  rw [Maps, ← post_post, h, ← post_pre, k, pre_pre]

lemma maps_iff :
    c.Maps d σ u ↔
      ∀ p r, (u.app p).constants (c.app (u.base p) r) = d.app p (σ r) :=
  ⟨fun h p => DFunLike.congr_fun (congrFun (congrArg app h) p),
   fun h => ConstMap.ext (funext fun p => RingHom.ext (h p))⟩

lemma Maps.app (h : c.Maps d σ u) (p) (r) :
    (u.app p).constants (c.app (u.base p) r) = d.app p (σ r) :=
  maps_iff.mp h p r

lemma Maps.semilinear (h : c.Maps d σ u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Semilinear σ :=
  fun p => (u.app p).semilinear σ (h.app p)

lemma Maps.linear {d : B.ConstMap R} (h : c.Maps d (.id R) u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Linear R :=
  h.semilinear

lemma Maps.single (h : c.Maps d σ u) :
    u.cx.comp c.single.arrow =
      d.single.arrow.comp (.const u.base (Cx.single.map 0 σ.toAddMonoidHom)) :=
  CxSh.Arrow.ext (u.base.id_comp.trans u.base.comp_id.symm) fun p =>
    heq_of_eq (CDGA.singleMap_naturality (u.app p) σ (h.app p))

end ConstMap
end CDGASh

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

variable {A : CDGACoeffs S} {B : CDGACoeffs T} {C : CDGACoeffs U}
variable {A' : CDGACoeffs S} {B' : CDGACoeffs T}
variable {f : T.Map S} {g : U.Map T}

@[ext] structure ConstMap (A : CDGACoeffs S) (R : Type*) [CommRing R] where
  app (i : J) : (A.obj i).ConstMap R
  naturality {i j} (f : i ⟶ j) : (app j).Maps (app i) (.id R) (A.move f).arrow

namespace ConstMap

variable (c : A.ConstMap R)

def pre (σ : R' →+* R) : A.ConstMap R' where
  app i := (c.app i).pre σ
  naturality f := CDGASh.ConstMap.maps_iff.mpr fun p r => (c.naturality f).app p (σ r)

def post (u : A.Arrow B) : B.ConstMap R where
  app i := (c.app i).post (u.app i)
  naturality f := by
    rw [CDGASh.ConstMap.Maps, CDGASh.ConstMap.post_post, u.naturality,
      ← CDGASh.ConstMap.post_post, c.naturality f]
    rfl

def reindex (F : I ⥤ J) : (A.reindex F).ConstMap R where
  app i := c.app (F.obj i)
  naturality f := c.naturality (F.map f)

@[simp] lemma pre_app (σ : R' →+* R) (i) : (c.pre σ).app i = (c.app i).pre σ := rfl
@[simp] lemma post_app (u : A.Arrow B) (i) : (c.post u).app i = (c.app i).post (u.app i) := rfl

lemma reindex_app (F : I ⥤ J) (i) : (c.reindex F).app i = c.app (F.obj i) := rfl

def const (S : Sites J) {D : CDGA} (φ : R →+* D.constants) :
    (CDGACoeffs.const S D).ConstMap R where
  app _ := .const _ φ
  naturality _ := rfl

@[simp] lemma const_app {D : CDGA} (φ : R →+* D.constants) (i) :
    (const S φ).app i = .const _ φ := rfl

@[implicit_reducible]
def scalar : A.cx.Scalar R where
  scalar i := (c.app i).scalar
  linear f := (c.naturality f).linear

lemma scalar_app (i) :
    @Coeffs.Scalar.scalar _ _ _ _ _ _ c.scalar i = (c.app i).scalar := rfl

lemma reindex_scalar (F : I ⥤ J) :
    letI := c.scalar
    (c.reindex F).scalar = (inferInstance : (A.cx.pre F).Scalar R) := rfl

def single : (Coeffs.const S (Cx.single 0 R)).Hom A.cx where
  app i := (c.app i).single
  commute f p := CDGA.singleMap_naturality ((A.move f).app p) (.id R) ((c.naturality f).app p)

lemma single_app (i) : c.single.app i = (c.app i).single := rfl

lemma reindex_single (F : I ⥤ J) : (c.reindex F).single = c.single.pre F := rfl

lemma single_linear :
    letI := c.scalar
    c.single.Linear R :=
  fun i => (c.app i).single_linear

lemma pre_scalar (σ : R' →+* R) :
    letI := c.scalar
    (c.pre σ).scalar = A.cx.compHom σ := rfl

@[simp] lemma pre_id : c.pre (.id R) = c := rfl

@[simp] lemma post_id : c.post (.id A) = c := rfl

lemma pre_pre (σ : R' →+* R) (τ : R'' →+* R') :
    (c.pre σ).pre τ = c.pre (σ.comp τ) := rfl

lemma post_post (u : A.Arrow B) (v : B.Arrow C) :
    (c.post u).post v = c.post (v.comp u) := rfl

lemma post_pre (u : A.Arrow B) (σ : R' →+* R) :
    (c.post u).pre σ = (c.pre σ).post u := rfl

def Maps (d : B.ConstMap R') (σ : R →+* R') (u : A.Arrow B) : Prop :=
  c.post u = d.pre σ

lemma Maps.id : c.Maps c (.id R) (.id A) := rfl

lemma maps_post (u : A.Arrow B) : c.Maps (c.post u) (.id R) u := rfl

lemma maps_pre (σ : R' →+* R) : (c.pre σ).Maps c σ (.id _) := rfl

variable {c} {d : B.ConstMap R'} {σ : R →+* R'} {u : A.Arrow B}

lemma Maps.comp {e : C.ConstMap R''} {τ : R' →+* R''} {v : B.Arrow C}
    (k : d.Maps e τ v) (h : c.Maps d σ u) :
    c.Maps e (τ.comp σ) (v.comp u) := by
  rw [Maps, ← post_post, h, ← post_pre, k, pre_pre]

lemma maps_iff : c.Maps d σ u ↔ ∀ i, (c.app i).Maps (d.app i) σ (u.app i) :=
  ⟨fun h i => congrFun (congrArg app h) i, fun h => ConstMap.ext (funext h)⟩

lemma Maps.app (h : c.Maps d σ u) (i) : (c.app i).Maps (d.app i) σ (u.app i) :=
  maps_iff.mp h i

lemma Maps.reindex (h : c.Maps d σ u) (F : I ⥤ J) :
    (c.reindex F).Maps (d.reindex F) σ (u.reindex F) :=
  maps_iff.mpr fun i => h.app (F.obj i)

lemma maps_preMap {F G : I ⥤ J} (c : A.ConstMap R) (η : F ⟶ G) :
    (c.reindex G).Maps (c.reindex F) (.id R) (A.preMap η).arrow :=
  maps_iff.mpr fun i => c.naturality (η.app i)

lemma Maps.semilinear (h : c.Maps d σ u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Semilinear σ :=
  fun i => (h.app i).semilinear

lemma Maps.linear {d : B.ConstMap R} (h : c.Maps d (.id R) u) :
    letI := c.scalar
    letI := d.scalar
    u.cx.Linear R :=
  h.semilinear

lemma Maps.single (h : c.Maps d σ u) :
    u.cx.comp c.single.arrow =
      d.single.arrow.comp (.const u.base (Cx.single.map 0 σ.toAddMonoidHom)) :=
  Coeffs.Arrow.ext (funext fun i => (h.app i).single)

end ConstMap
end CDGACoeffs

/-! ## Comparing scalar actions -/

section
variable {K : Type*} [Ring K]

lemma CxSh.Scalar.eq_of_eq_stalk {S : Site} {A : CxSh S} {s t : A.Scalar K}
    (h : ∀ p, s.scalar p = t.scalar p) : s = t := by
  cases s; cases t; cases funext h; rfl

lemma Coeffs.Scalar.eq_of_eq_obj {S : Sites J} {A : Coeffs S} {s t : A.Scalar K}
    (h : ∀ i, s.scalar i = t.scalar i) : s = t := by
  cases s; cases t; cases funext h; rfl

lemma CxSh.Scalar.eq_int {S : Site} {A : CxSh S} (s t : A.Scalar ℤ) : s = t :=
  eq_of_eq_stalk fun _ => Subsingleton.elim _ _

lemma Coeffs.Scalar.eq_int {S : Sites J} {A : Coeffs S} (s t : A.Scalar ℤ) : s = t :=
  eq_of_eq_obj fun _ => CxSh.Scalar.eq_int ..

end

lemma CDGASh.ConstMap.eq_scalar {S : Site} {A : CDGASh S}
    (c : A.ConstMap R) [s : A.cx.Scalar R]
    (h : ∀ p i (r : R) (x : (A.cx.stalk p).E i),
      (r • x).val = (c.app p r).val.val * x.val) :
    s = c.scalar := by
  refine CxSh.Scalar.eq_of_eq_stalk fun p => ?_
  exact @CDGA.eq_scalar _ _ _ (s.scalar p) (c.app p) fun i r x =>
    CDGA.e_ext (h p i r x)

lemma CDGACoeffs.ConstMap.eq_scalar {S : Sites J} {A : CDGACoeffs S}
    (c : A.ConstMap R) [s : A.cx.Scalar R]
    (h : ∀ i p n (r : R) (x : ((A.cx.obj i).stalk p).E n),
      (r • x).val = ((c.app i).app p r).val.val * x.val) :
    s = c.scalar :=
  Coeffs.Scalar.eq_of_eq_obj fun i =>
    @CDGASh.ConstMap.eq_scalar _ _ _ _ (c.app i) (s.scalar i) (h i)

/-! ## Unit -/

namespace CDGASh

variable {S : Site} {T : Site} {A : CDGASh S} {B : CDGASh T}

namespace ConstMap

def int (A : CDGASh S) : A.ConstMap ℤ :=
  ofSections (Int.castRingHom _)

instance : Subsingleton (A.ConstMap ℤ) :=
  ⟨fun _ _ => ConstMap.ext (funext fun _ => Subsingleton.elim ..)⟩

@[simp] lemma int_app (p) :
    (int A).app p = Int.castRingHom _ :=
  Subsingleton.elim ..

lemma maps_of_int (c : A.ConstMap ℤ) (d : B.ConstMap R)
    (σ : ℤ →+* R) (u : A.Arrow B) : c.Maps d σ u :=
  Subsingleton.elim ..

lemma maps_int (u : A.Arrow B) :
    (int A).Maps (int B) (.id ℤ) u :=
  maps_of_int ..

end ConstMap

/-- Unit, as an augmentation by the constant ℤ. -/
def unit (A : CDGASh S) : (CxSh.const S (Cx.single 0 ℤ)).Hom A.cx :=
  (.int A : A.ConstMap ℤ).single

lemma unit_naturality (u : A.Arrow B) :
    u.cx.comp A.unit.arrow =
      B.unit.arrow.comp (.const u.base (.id _)) :=
  (ConstMap.maps_int u).single

end CDGASh

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {A : CDGACoeffs S} {B : CDGACoeffs T}

namespace ConstMap

def int (A : CDGACoeffs S) : A.ConstMap ℤ where
  app i := .int (A.obj i)
  naturality _ := CDGASh.ConstMap.maps_int _

instance : Subsingleton (A.ConstMap ℤ) :=
  ⟨fun _ _ => ConstMap.ext (funext fun _ => Subsingleton.elim ..)⟩

@[simp] lemma int_app (i) :
    (int A).app i = .int (A.obj i) :=
  Subsingleton.elim ..

lemma maps_of_int (c : A.ConstMap ℤ) (d : B.ConstMap R)
    (σ : ℤ →+* R) (u : A.Arrow B) : c.Maps d σ u :=
  Subsingleton.elim ..

lemma maps_int (u : A.Arrow B) :
    (int A).Maps (int B) (.id ℤ) u :=
  maps_of_int ..

end ConstMap

/-- Unit, as an augmentation by the constant ℤ. -/
def unit (A : CDGACoeffs S) : (Coeffs.const S (Cx.single 0 ℤ)).Hom A.cx :=
  (.int A : A.ConstMap ℤ).single

lemma unit_naturality (u : A.Arrow B) :
    u.cx.comp A.unit.arrow =
      B.unit.arrow.comp (.const u.base (.id _)) :=
  (ConstMap.maps_int u).single

end CDGACoeffs

end OAI.NumberTheory.Transcendence
