module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Sheaves of CDGAs

A `CDGASh` consists of a CDGA at each stalk with sheets so that
algebraic operations are sheaf morphisms and degree predicates
define subsheaves (`Sheets.Open`). In particular there is the
degree-zero sheaf of rings, and a sheaf of modules in each degree.

We use maps across sites:

* `Map f A B`: a map from `A` to `B`, over a fixed geometric map `f`
  (which goes backwards).
* `Hom A B`: over identity.
* `Arrow A B`: bundles the geometric map. Useful to express naturality
  even when geometric maps are only propositionally equal.
* `Map.comp` for composition. Use `Map.pre`/`Map.post` for composing
  with a vertical (`Hom`) map, keeping prior geometric base.
* `Arrow.ext`, or `Map.arrow_ext_raw` using products of stalks.

Implementation: as with `CDGA` and `ModSh`, recommend
`@[implicit_reducible] def` rather than `abbrev` for constructors
of `CDGASh`, so for example the `Sheets.Additive` instance synthesizes.
For computations with composite `app`s it may help to set
`attribute [local implicit_reducible] Geom.comp Geom.id`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

structure CDGASh (S : Site.{u}) where
  stalk : S.pt → CDGA.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
  hasMul : sheets.HasMul
  open_deg (i : ℤ) : sheets.Open (fun p x => x ∈ (stalk p).deg i)
  map_sign : sheets.Map sheets (fun p => (stalk p).sign)
  map_d : sheets.Map sheets (fun p => (stalk p).d)

namespace CDGASh

variable {S : Site} {T : Site} {U : Site} {V : Site}

attribute [instance] additive hasMul

section
variable (A : CDGASh S)

abbrev Raw := ∀ p, A.stalk p

/-- Sheets in a given degree. -/
@[implicit_reducible]
def pieceSheets (i : ℤ) : Sheets (fun p => (A.stalk p).Piece i) :=
  A.sheets.induceOpen (fun _ => GA.Piece.val) (fun _ => GA.Piece.val_injective)
    ((A.open_deg i).congr (fun _ _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by
      rintro ⟨x, rfl⟩; exact x.property⟩))

lemma map_piece_val (i : ℤ) : (A.pieceSheets i).Map A.sheets (fun _ => GA.Piece.val) :=
  fun _ _ h => h

lemma pieceSheets_good (i : ℤ) {W : S.Obj} (s : S.Fam (fun p => (A.stalk p).Piece i) W) :
    (A.pieceSheets i).Good s ↔ A.sheets.Good (fun p x => (s p x).val) := Iff.rfl

instance pieceSheets_additive (i : ℤ) : (A.pieceSheets i).Additive where
  zero _ := A.sheets.good_zero _
  add _ _ _ h k := (A.map_piece_val i h).add (A.map_piece_val i k)
  neg _ _ h := (A.map_piece_val i h).neg

lemma map_diff {i j : ℤ} (ij : i + 1 = j) :
    (A.pieceSheets i).Map (A.pieceSheets j) (fun p => (A.stalk p).diff ij) :=
  fun _ _ h => A.map_d (A.map_piece_val i h)

/-- Sheaf of rings in degree zero. -/
@[implicit_reducible]
def deg0 : RingSh S where
  stalk p := (A.stalk p).deg0
  sheets := A.pieceSheets 0
  good_zero := (A.pieceSheets 0).good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := A.sheets.good_one _
  good_mul h k := (A.map_piece_val _ h).mul (A.map_piece_val _ k)

/-- Total ring as module over degree zero. -/
@[implicit_reducible]
def total : ModSh A.deg0 where
  stalk p := A.stalk p
  instModule p := (inferInstance : Module (A.stalk p).deg0 (A.stalk p))
  sheets := A.sheets
  good_zero := A.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (A.map_piece_val _ h).mul k

@[implicit_reducible]
def piece (i : ℤ) : ModSh A.deg0 where
  stalk p := (A.stalk p).Piece i
  instModule p := (inferInstance : Module (A.stalk p).deg0 ((A.stalk p).Piece i))
  sheets := A.pieceSheets i
  good_zero := (A.pieceSheets i).good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (A.map_piece_val _ h).mul (A.map_piece_val _ k)

def incl (i : ℤ) : (A.piece i).Hom A.total where
  stalk p := (A.stalk p).inclLinear i
  good := A.map_piece_val i

lemma incl_stalk (i : ℤ) (p : S.pt) : (A.incl i).stalk p = (A.stalk p).inclLinear i := rfl

lemma piece_sheets (i : ℤ) : (A.piece i).sheets = A.pieceSheets i := rfl

lemma deg0_sheets : A.deg0.sheets = A.pieceSheets 0 := rfl

end

/-! ## Maps and arrows -/

/-- Map across a fixed geometric base. -/
structure Map (f : Geom T S) (A : CDGASh S) (B : CDGASh T) where
  app (p : T.pt) : (A.stalk (f p)).Hom (B.stalk p)
  map : (f.pullSheets A.sheets).Map B.sheets (fun p => (app p).f)

/-- Vertical map. -/
abbrev Hom (A : CDGASh S) (B : CDGASh S) := Map (.id S) A B

/-- Arrow (geometric base bundled). -/
structure Arrow (A : CDGASh S) (B : CDGASh T) where
  base : Geom T S
  toMap : Map base A B

variable {f f' : Geom T S} {g : Geom U T}
variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U} {D : CDGASh V}
variable {A' : CDGASh S} {B' : CDGASh T}

abbrev Arrow.app (u : A.Arrow B) := u.toMap.app

namespace Map

@[ext]
lemma ext {u v : Map f A B} (h : ∀ p, u.app p = v.app p) : u = v := by
  cases u; cases v; cases funext h; rfl

lemma congr_app {u v : Map f A B} (h : u = v) (p) : u.app p = v.app p :=
  h ▸ rfl

@[implicit_reducible]
def arrow (u : Map f A B) : A.Arrow B := ⟨_, u⟩

lemma arrow_base (u : Map f A B) : u.arrow.base = f := rfl

lemma arrow_app (u : Map f A B) (p) : u.arrow.app p = u.app p := rfl

lemma arrow_injective : Function.Injective (arrow : Map f A B → _) := by
  intro u v h; cases h; rfl

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

def castBase (u : Map f A B) (e : f = f') : Map f' A B := e ▸ u

@[simp] lemma castBase_arrow (u : Map f A B) (e : f = f') :
    (u.castBase e).arrow = u.arrow := by cases e; rfl

def id (A : CDGASh S) : A.Hom A where
  app _ := .id _
  map := by rw [Geom.pull_id]; exact .id _

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C where
  app p := (v.app p).comp (u.app (g p))
  map := u.map.pull_trans v.map

lemma vertical (u : A.Hom A') : A.sheets.Map A'.sheets (fun p => (u.app p).f) := by
  have h := u.map
  rw [Geom.pull_id] at h
  exact h

/-- Precomposition by a vertical map. -/
def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app p := (u.app p).comp (v.app (f p))
  map := u.map.comp (f.pull_map v.vertical)

/-- Postcomposition by a vertical map. -/
def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app p := (v.app p).comp (u.app p)
  map := v.vertical.comp u.map

lemma id_app (A : CDGASh S) (p) :
    (id A).app p = .id (A.stalk p) := rfl

lemma comp_app (v : Map g B C) (u : Map f A B) (p) :
    (v.comp u).app p = (v.app p).comp (u.app (g p)) := rfl

lemma pre_app (u : Map f A B) (v : A'.Hom A) (p) :
    (u.pre v).app p = (u.app p).comp (v.app (f p)) := rfl

lemma post_app (u : Map f A B) (v : B.Hom B') (p) :
    (u.post v).app p = (v.app p).comp (u.app p) := rfl

/-- Point map with prescribed first point. -/
def app' (u : Map f A B) (p) (q) (e : f p = q) : (A.stalk q).Hom (B.stalk p) :=
  e ▸ u.app p

@[simp] lemma app'_rfl (u : Map f A B) (p) : u.app' p _ rfl = u.app p := rfl

lemma congr_app' {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow)
    (p q) (e : f p = q) (e' : f' p = q) : u.app' p q e = v.app' p q e' := by
  cases h; rfl

lemma comp_app' (v : Map g B C) (u : Map f A B)
    (p q r) (e : g p = q) (e' : f q = r) :
    (v.comp u).app' p r ((congrArg f e).trans e') =
      (v.app' p q e).comp (u.app' q r e') := by
  subst q r; rfl

end Map

namespace Arrow

lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

lemma ext {u v : A.Arrow B} (e : u.base = v.base)
    (h : ∀ p, u.app p ≍ v.app p) : u = v := by
  cases u; cases v; cases e
  cases Map.ext (fun p => eq_of_heq (h p))
  rfl

lemma congr_app {u v : A.Arrow B} (h : u = v) (p) :
    u.app p ≍ v.app p := h ▸ .rfl

@[implicit_reducible]
def id (A : CDGASh S) : A.Arrow A := (Map.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

lemma id_base : (id A).base = .id _ := rfl

lemma id_app (p) : (id A).app p = .id (A.stalk p) := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (u.base.comp_id) fun _ => .rfl

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (u.base.id_comp) fun _ => .rfl

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (u.base.comp_assoc v.base w.base).symm fun _ => .rfl

end Arrow

namespace Map

lemma arrow_ext {u : Map f A B} {v : Map f' A B} (e : f = f')
    (h : ∀ p, u.app p ≍ v.app p) : u.arrow = v.arrow :=
  Arrow.ext e h

lemma arrow_ext' {u : Map f A B} {v : Map f' A B} (e : f = f')
    (h : ∀ p q h h', u.app' p q h = v.app' p q h') : u.arrow = v.arrow := by
  subst f'
  exact congrArg arrow (ext (fun p => h p _ rfl rfl))

@[simp] lemma id_arrow (A : CDGASh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext f.id_comp.symm fun _ => .rfl

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext f.comp_id.symm fun _ => .rfl

end Map

namespace Map

variable (u : Map f A B)

def rawMap : A.Raw →+* B.Raw where
  toFun x p := (u.app p).f (x (f p))
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma rawMap_apply (x : A.Raw) (p) : u.rawMap x p = (u.app p).f (x (f p)) := rfl

lemma rawMap_apply' (x : A.Raw) (p q) (e : f p = q) :
    u.rawMap x p = (u.app' p q e).f (x q) := by subst q; rfl

@[simp] lemma id_rawMap (A : CDGASh S) : (id A).rawMap = .id _ := rfl

@[simp] lemma comp_rawMap_apply (v : Map g B C) (x : A.Raw) :
    (v.comp u).rawMap x = v.rawMap (u.rawMap x) := rfl

lemma ext_raw {u v : Map f A B} (h : ∀ x, u.rawMap x = v.rawMap x) : u = v := by
  classical
  ext p x
  simpa only [rawMap_apply, Function.update_self] using
    congrFun (h (Function.update 0 (f p) x)) p

lemma arrow_ext_raw {u : Map f A B} {v : Map f' A B}
    (e : f = f') (h : ∀ x, u.rawMap x = v.rawMap x) : u.arrow = v.arrow := by
  subst f'
  cases ext_raw h
  rfl

lemma congr_raw {u : Map f A B} {v : Map f' A B} (e : u.arrow = v.arrow)
    (x : A.Raw) : u.rawMap x = v.rawMap x := by cases e; rfl

@[simp] lemma castBase_rawMap (e : f = f') :
    (u.castBase e).rawMap = u.rawMap := by subst f'; rfl

lemma map_piece (i : ℤ) :
    (f.pullSheets (A.pieceSheets i)).Map (B.pieceSheets i)
      (fun p => (u.app p).component i) :=
  fun _ _ h => u.map (f.pull_map (A.map_piece_val i) h)

@[implicit_reducible]
def deg0 : RingSh.Map f A.deg0 B.deg0 where
  stalk p := (u.app p).f0
  good := u.map_piece 0

lemma deg0_stalk (p) : u.deg0.stalk p = (u.app p).f0 := rfl

@[simp] lemma deg0_rawMap_val (x : A.deg0.Raw) (p) :
    (u.deg0.rawMap x p).val = u.rawMap (fun q => (x q).val) p := rfl

def total : ModSh.Map u.deg0 A.total B.total where
  stalk p := {
    __ := (u.app p).f.toAddMonoidHom
    map_smul' := (u.app p).map_smul
  }
  good := u.map

def piece (i : ℤ) : ModSh.Map u.deg0 (A.piece i) (B.piece i) where
  stalk p := {
    __ := (u.app p).component i
    map_smul' := (u.app p).component_smul i
  }
  good := u.map_piece i

lemma total_stalk_apply (p) (x) : u.total.stalk p x = (u.app p).f x := rfl

lemma piece_stalk_apply (i : ℤ) (p) (x) :
    (u.piece i).stalk p x = (u.app p).component i x := rfl

lemma comp_deg0 (v : Map g B C) : (v.comp u).deg0 = v.deg0.comp u.deg0 := rfl

lemma id_deg0 (A : CDGASh S) : (id A).deg0 = .id _ := rfl

end Map

/-! ## Pullback and constant sheaf -/

@[implicit_reducible]
def pull (A : CDGASh S) (f : Geom T S) : CDGASh T where
  stalk p := A.stalk (f p)
  sheets := f.pullSheets A.sheets
  additive := f.pull_additive A.sheets
  hasMul := f.pull_hasMul A.sheets
  open_deg i := (A.open_deg i).pull f
  map_sign := f.pull_map A.map_sign
  map_d := f.pull_map A.map_d

def pullMap (A : CDGASh S) (f : Geom T S) : Map f A (A.pull f) where
  app _ := .id _
  map := .id _

lemma pullMap_app (A : CDGASh S) (f : Geom T S) (p) :
    (A.pullMap f).app p = .id _ := rfl

def Map.fromPull (u : Map f A B) : (A.pull f).Hom B where
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

lemma Map.fromPull_post (u : Map f A B) :
    (A.pullMap f).post u.fromPull = u := rfl

end CDGASh

lemma Sheets.const_open_pred (S : Site) {X : Type*} (P : X → Prop) :
    (Sheets.const S X).Open (fun _ => P) :=
  ((Sheets.map_const S (Subtype.val (p := P))).open_range).congr (by simp)

namespace CDGASh

variable {S : Site} {T : Site} {U : Site}

@[implicit_reducible]
def const (S : Site) (A : CDGA) : CDGASh S where
  stalk _ := A
  sheets := .const S A
  additive := Sheets.const_additive S _
  hasMul := {
    one := Sheets.global_const S 1
    mul := Sheets.map₂_const S _
  }
  open_deg _ := Sheets.const_open_pred S _
  map_sign := Sheets.map_const S _
  map_d := Sheets.map_const S _

variable {A : CDGA} {B : CDGA} {C : CDGA}

def constMap (f : Geom T S) (u : A.Hom B) : Map f (const S A) (const T B) where
  app _ := u
  map := by
    unfold const
    dsimp only
    rw [Geom.pull_const]
    exact Sheets.map_const T u.f

lemma constMap_app (f : Geom T S) (u : A.Hom B) (p) : (constMap f u).app p = u := rfl

@[simp] lemma constMap_id : constMap (.id S) (.id A) = .id _ := rfl

lemma constMap_comp (f : Geom T S) (g : Geom U T) (v : B.Hom C) (u : A.Hom B) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

lemma const_pieceSheets (S : Site) (A : CDGA) (i : ℤ) :
    (const S A).pieceSheets i = Sheets.const S (A.Piece i) := by
  symm
  exact Sheets.eq_of_le (fun _ _ h => Sheets.map_const S GA.Piece.val h)

def fromConst {D : CDGASh T} (f : Geom T S)
    (u : ∀ p, A.Hom (D.stalk p))
    (h : ∀ x : A, D.sheets.Global (fun p => (u p).f x)) :
    Map f (const S A) D where
  app := u
  map := by
    change (f.pullSheets (.const S A)).Map _ _
    rw [Geom.pull_const]
    exact Sheets.map_from_const h

lemma Map.const_global {D : CDGASh T} {f : Geom T S}
    (u : Map f (const S A) D) (x : A) :
    D.sheets.Global (fun p => (u.app p).f x) :=
  u.map.global (f.pull_global (Sheets.global_const S x))

end CDGASh
namespace CDGASh

/-! ## Rings in degree zero -/

variable {S : Site} {T : Site} {U : Site}

@[implicit_reducible]
def only (R : RingSh S) : CDGASh S where
  stalk p := .only (R p)
  sheets := R.sheets
  additive := (inferInstance : R.sheets.Additive)
  hasMul := (inferInstance : R.sheets.HasMul)
  open_deg i := by
    change R.sheets.Open _
    by_cases e : i = 0
    · exact (Sheets.open_true R.sheets).congr (fun p x =>
        iff_of_true trivial ((GA.mem_only_deg _ x i).mpr (.inl e)))
    · have h : R.sheets.Map R.sheets (fun _ _ => 0) :=
        fun _ _ _ => R.good_zero
      exact ((Sheets.Map.id _).open_equal h).congr (fun p x =>
        ((GA.mem_only_deg _ x i).trans (or_iff_right e)).symm)
  map_sign := .id R.sheets
  map_d := fun _ _ _ => R.good_zero

variable {A : CDGASh S} {B : CDGASh T} {C : CDGASh U}
variable {R : RingSh S} {R' : RingSh T} {R'' : RingSh U}
variable {f : Geom T S} {g : Geom U T}

def onlyMap (φ : RingSh.Map f R R') : Map f (only R) (only R') where
  app p := CDGA.onlyMap (φ p)
  map := φ.good

lemma onlyMap_app (φ : RingSh.Map f R R') (p) :
    (onlyMap φ).app p = CDGA.onlyMap (φ p) := rfl

@[simp] lemma onlyMap_id : onlyMap (.id R) = .id _ := rfl

lemma onlyMap_comp (ψ : RingSh.Map g R' R'') (φ : RingSh.Map f R R') :
    onlyMap (ψ.comp φ) = (onlyMap ψ).comp (onlyMap φ) := rfl

lemma only_const (S : Site) (K : Type*) [CommRing K] :
    only (.const S K) = const S (.only K) := rfl

/-! ## Constants -/

lemma open_cycles (A : CDGASh S) : A.sheets.Open (fun p x => x ∈ (A.stalk p).cycles) :=
  A.map_d.open_equal (g := fun _ _ => 0) (fun _ _ _ => A.sheets.good_zero _)

lemma open_constants (A : CDGASh S) :
    A.deg0.sheets.Open (fun p x => x ∈ (A.stalk p).constants) :=
  A.open_cycles.preimage (A.map_piece_val 0)

@[implicit_reducible]
def constants (A : CDGASh S) : RingSh S where
  stalk p := (A.stalk p).constants
  sheets := A.open_constants.sub
  good_zero := A.deg0.good_zero
  good_one := A.deg0.good_one
  good_add h k := A.deg0.good_add (A.open_constants.map_val h) (A.open_constants.map_val k)
  good_mul h k := A.deg0.good_mul (A.open_constants.map_val h) (A.open_constants.map_val k)
  good_neg h := A.deg0.good_neg (A.open_constants.map_val h)

def constantsIncl (A : CDGASh S) : A.constants.Hom A.deg0 where
  stalk p := (A.stalk p).constants.subtype
  good := A.open_constants.map_val

lemma constants_map (A : CDGASh S) :
    A.constants.sheets.Map A.sheets (fun p (x : (A.stalk p).constants) => x.val.val) :=
  fun _ _ h => h

lemma constants_good (A : CDGASh S) {W : S.Obj} (s : S.Fam A.constants W) :
    A.constants.Good s ↔ A.sheets.Good (fun p x => (s p x).val.val) := Iff.rfl

def Map.constants (u : Map f A B) : RingSh.Map f A.constants B.constants where
  stalk p := (u.app p).constants
  good _ _ h := u.map (f.pull_map A.constants_map h)

lemma Map.constants_stalk (u : Map f A B) (p) :
    u.constants.stalk p = (u.app p).constants := rfl

@[simp] lemma Map.id_constants :
    (Map.id A).constants = .id _ := rfl

lemma Map.comp_constants (v : Map g B C) (u : Map f A B) :
    (v.comp u).constants = v.constants.comp u.constants := rfl

def onlyLift (φ : RingSh.Map f R B.constants) : Map f (only R) B where
  app p := CDGA.onlyLift (φ p)
  map := B.constants_map.comp φ.good

def Map.ofOnly (u : Map f (only R) B) : RingSh.Map f R B.constants where
  stalk p := CDGA.onlyLiftEquiv.symm (u.app p)
  good _ _ h := u.map h

def onlyLiftEquiv : RingSh.Map f R B.constants ≃ Map f (only R) B where
  toFun := onlyLift
  invFun := Map.ofOnly
  left_inv _ := rfl
  right_inv _ := rfl

lemma onlyLift_app (φ : RingSh.Map f R B.constants) (p) :
    (onlyLift φ).app p = CDGA.onlyLift (φ p) := rfl

lemma Map.ofOnly_stalk (u : Map f (only R) B) (p) :
    u.ofOnly.stalk p = CDGA.onlyLiftEquiv.symm (u.app p) := rfl

@[simp] lemma ofOnly_onlyLift (φ : RingSh.Map f R B.constants) :
    (onlyLift φ).ofOnly = φ := rfl

@[simp] lemma onlyLift_ofOnly (u : Map f (only R) B) : onlyLift u.ofOnly = u := rfl

lemma Map.comp_ofOnly (v : Map g B C) (u : Map f (only R) B) :
    (v.comp u).ofOnly = v.constants.comp u.ofOnly := rfl

lemma Map.comp_onlyLift (v : Map g B C) (φ : RingSh.Map f R B.constants) :
    v.comp (onlyLift φ) = onlyLift (v.constants.comp φ) := rfl

end CDGASh

end OAI.NumberTheory.Transcendence
