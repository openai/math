module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Diagram
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram

/-!
# Sheaves of PD trays

Like `CDGASh`, but with a `Tray` on each stalk. Filtration is open;
PD operations required regular on their domain (the PD ideal).

Map API like CDGASh. Forgetful functors `cdga` and `src` (to
`PLRingSh`, the degree-zero prelog ring).
Also `TrayCoeffs` for diagrams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

attribute [local implicit_reducible] Geom.comp Geom.id

def PLRingSh.Map.ofVertical {S : Site} {A : PLRingSh S} {B : PLRingSh S}
    (u : ∀ p, (A.stalk p).Hom (B.stalk p))
    (h : A.A.sheets.Map B.A.sheets (fun p => (u p).ring))
    (k : A.log.sheets.Map B.log.sheets (fun p => (u p).map)) :
    A.Hom B :=
  .ofStalk u (by rw [Geom.pull_id]; exact h) (by rw [Geom.pull_id]; exact k)

universe u v

structure TraySh (S : Site.{u}) where
  stalk : S.pt → Tray.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
  hasMul : sheets.HasMul
  open_deg (i : ℤ) : sheets.Open (fun p x => x ∈ (stalk p).deg i)
  map_sign : sheets.Map sheets (fun p => (stalk p).sign)
  map_d : sheets.Map sheets (fun p => (stalk p).d)
  open_F (i : ℕ) : sheets.Open (fun p x => x ∈ (stalk p).F i)
  good_pd (n : ℕ) {W : S.Obj} (s : S.Fam (fun p => (stalk p).deg0) W) :
    sheets.Good (fun p x => (s p x).val) →
    (∀ p x, s p x ∈ (stalk p).J) →
    sheets.Good (fun p x => ((stalk p).pd n (s p x)).val)
  mon : Sheets (fun p => (stalk p).log.M)
  mon_hasMul : mon.HasMul
  map_α : mon.Map sheets (fun p m => ((stalk p).log.α m).val)
  map_dlog : mon.Map sheets (fun p => (stalk p).dlog)

namespace TraySh

attribute [instance] additive hasMul mon_hasMul

variable {S : Site} {T : Site} {U : Site} {V : Site}
variable {L L' : ℕ∞}

section
variable (A : TraySh S)

@[implicit_reducible]
def cdga : CDGASh S where
  stalk p := A.stalk p
  sheets := A.sheets
  additive := A.additive
  hasMul := A.hasMul
  open_deg := A.open_deg
  map_sign := A.map_sign
  map_d := A.map_d

@[implicit_reducible]
def src : PLRingSh S where
  A := A.cdga.deg0
  log := {
    stalk p := (A.stalk p).log
    sheets := A.mon
    hasMul := A.mon_hasMul
    good := fun _ _ h => A.map_α h
  }

lemma src_isLog : A.src.log.IsLog := fun p => (A.stalk p).isLog

lemma src_A : A.src.A = A.cdga.deg0 := rfl

lemma src_stalk (p) : A.src.stalk p = (A.stalk p).src := rfl

lemma map_src : A.src.A.sheets.Map A.sheets (fun _ => GA.Piece.val) :=
  A.cdga.map_piece_val 0

def At (L : ℕ∞) : Prop := ∀ p, (A.stalk p).At L

def Safe (L : ℕ∞) : Prop := ∀ p, (A.stalk p).Safe L

@[simp] lemma at_top : A.At ⊤ := fun p => (A.stalk p).at_top

@[simp] lemma safe_coe (n : ℕ) : A.Safe n := fun p => (A.stalk p).safe_coe n

lemma open_J : A.src.A.sheets.Open (fun p x => x ∈ (A.stalk p).J) :=
  (A.open_F 1).preimage A.map_src

lemma map_pd (n : ℕ) :
    A.open_J.sub.Map A.src.A.sheets (fun p x => (A.stalk p).pd n x.val) :=
  fun _ s h => A.good_pd n _ h fun p x => (s p x).property

lemma map_val_J :
    A.open_J.sub.Map A.sheets (fun _ x => x.val.val) :=
  fun _ _ h => h

end

/-! ## Maps and arrows -/

/-- Map across a fixed geometric base. -/
structure Map (f : Geom T S) (A : TraySh S) (B : TraySh T) where
  app (p : T.pt) : (A.stalk (f p)).Hom (B.stalk p)
  map : (f.pullSheets A.sheets).Map B.sheets (fun p => (app p).f)
  map_mon : (f.pullSheets A.mon).Map B.mon (fun p => (app p).map)

/-- Vertical map. -/
abbrev Hom (A : TraySh S) (B : TraySh S) := Map (.id S) A B

/-- Arrow (geometric base bundled). -/
structure Arrow (A : TraySh S) (B : TraySh T) where
  base : Geom T S
  toMap : Map base A B

variable {f f' : Geom T S} {g : Geom U T}
variable {A : TraySh S} {B : TraySh T} {C : TraySh U} {D : TraySh V}
variable {A' : TraySh S} {B' : TraySh T}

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

def id (A : TraySh S) : A.Hom A where
  app _ := .id _
  map := by rw [Geom.pull_id]; exact .id _
  map_mon := by rw [Geom.pull_id]; exact .id _

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C where
  app p := (v.app p).comp (u.app (g p))
  map := u.map.pull_trans v.map
  map_mon := u.map_mon.pull_trans v.map_mon

lemma vertical (u : A.Hom A') : A.sheets.Map A'.sheets (fun p => (u.app p).f) := by
  have h := u.map
  rw [Geom.pull_id] at h
  exact h

lemma vertical_mon (u : A.Hom A') : A.mon.Map A'.mon (fun p => (u.app p).map) := by
  have h := u.map_mon
  rw [Geom.pull_id] at h
  exact h

/-- Precomposition by a vertical map. -/
def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app p := (u.app p).comp (v.app (f p))
  map := u.map.comp (f.pull_map v.vertical)
  map_mon := u.map_mon.comp (f.pull_map v.vertical_mon)

/-- Postcomposition by a vertical map. -/
def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app p := (v.app p).comp (u.app p)
  map := v.vertical.comp u.map
  map_mon := v.vertical_mon.comp u.map_mon

lemma id_app (A : TraySh S) (p) :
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
def id (A : TraySh S) : A.Arrow A := (Map.id A).arrow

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

@[simp] lemma id_arrow (A : TraySh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext f.id_comp.symm fun _ => .rfl

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext f.comp_id.symm fun _ => .rfl

end Map

lemma At.mono (ha : A.At L) (h : L ≤ L') : A.At L' := fun p => (ha p).mono h

lemma Safe.mono (ha : A.Safe L) (h : L' ≤ L) : A.Safe L' := fun p => (ha p).mono h

lemma Map.safe (u : Map f A B) (h : A.Safe L) : B.Safe L :=
  fun p => (u.app p).safe (h (f p))

/-! ## Forgetting -/

namespace Map

variable (u : Map f A B)

def cdga : CDGASh.Map f A.cdga B.cdga where
  app p := (u.app p).toCDGA
  map := u.map

def src : A.src.Map B.src f :=
  .ofStalk (fun p => (u.app p).src) u.cdga.deg0.good u.map_mon

lemma cdga_app (p) : u.cdga.app p = (u.app p).toCDGA := rfl

lemma src_stalk (p) : u.src.stalk p = (u.app p).src := rfl

lemma src_ring : u.src.ring = u.cdga.deg0 := rfl

lemma cdga_app' (p q) (e : f p = q) : u.cdga.app' p q e = (u.app' p q e).toCDGA := by
  subst q; rfl

lemma src_stalk' (p q) (e : f p = q) : u.src.stalk' p q e = (u.app' p q e).src := by
  subst q; rfl

end Map

@[implicit_reducible]
def Arrow.cdga (u : A.Arrow B) : A.cdga.Arrow B.cdga :=
  u.toMap.cdga.arrow

lemma Arrow.cdga_base (u : A.Arrow B) : u.cdga.base = u.base := rfl

lemma Arrow.cdga_toMap (u : A.Arrow B) : u.cdga.toMap = u.toMap.cdga := rfl

lemma Arrow.id_cdga : (Arrow.id A).cdga = .id _ := rfl

lemma Arrow.comp_cdga (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cdga = v.cdga.comp u.cdga := rfl

namespace Map

lemma id_cdga : (id A).cdga = .id _ := rfl

lemma arrow_cdga (u : Map f A B) : u.arrow.cdga = u.cdga.arrow := rfl

lemma comp_cdga (v : Map g B C) (u : Map f A B) :
    (v.comp u).cdga = v.cdga.comp u.cdga := rfl

lemma pre_cdga (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).cdga = u.cdga.pre v.cdga := rfl

lemma post_cdga (u : Map f A B) (v : B.Hom B') :
    (u.post v).cdga = u.cdga.post v.cdga := rfl

lemma congr_cdga {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow) :
    u.cdga.arrow = v.cdga.arrow :=
  congrArg Arrow.cdga h

end Map

@[implicit_reducible]
def Arrow.src (u : A.Arrow B) : A.src.Arrow B.src :=
  u.toMap.src.arrow

lemma Arrow.src_base (u : A.Arrow B) : u.src.base = u.base := rfl

lemma Arrow.src_toMap (u : A.Arrow B) : u.src.toMap = u.toMap.src := rfl

lemma Arrow.id_src : (Arrow.id A).src = .id _ := rfl

lemma Arrow.comp_src (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).src = v.src.comp u.src := rfl

namespace Map

lemma id_src : (id A).src = .id _ := rfl

lemma arrow_src (u : Map f A B) : u.arrow.src = u.src.arrow := rfl

lemma comp_src (v : Map g B C) (u : Map f A B) :
    (v.comp u).src = v.src.comp u.src := rfl

lemma pre_src (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).src = u.src.pre v.src := rfl

lemma post_src (u : Map f A B) (v : B.Hom B') :
    (u.post v).src = u.src.post v.src := rfl

lemma congr_src {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow) :
    u.src.arrow = v.src.arrow :=
  congrArg Arrow.src h

end Map

lemma Map.ext_forget {u v : Map f A B} (h : u.cdga = v.cdga) (k : u.src = v.src) : u = v :=
  Map.ext (fun p => Tray.Hom.ext
    (fun x => congrArg (fun w => (w.app p).f x) h)
    (fun x => congrArg (fun w => (w.stalk p).map x) k))

lemma Arrow.ext_forget {u v : A.Arrow B} (h : u.cdga = v.cdga) (k : u.src = v.src) : u = v := by
  have e : u.base = v.base := congrArg CDGASh.Arrow.base h
  rcases u with ⟨_, u⟩; rcases v with ⟨_, v⟩; cases e
  exact congrArg (Arrow.mk _) (Map.ext_forget (CDGASh.Map.arrow_injective h)
    (PLRingSh.Map.arrow_injective k))

/-! ## Pull and constant -/

@[implicit_reducible]
def pull (A : TraySh S) (f : Geom T S) : TraySh T where
  stalk p := A.stalk (f p)
  sheets := f.pullSheets A.sheets
  additive := f.pull_additive A.sheets
  hasMul := f.pull_hasMul A.sheets
  open_deg i := (A.open_deg i).pull f
  map_sign := f.pull_map A.map_sign
  map_d := f.pull_map A.map_d
  open_F i := (A.open_F i).pull f
  good_pd n _ s h k := by
    have hs : (f.pullSheets A.open_J.sub).Good (fun p x => ⟨s p x, k p x⟩) :=
      (f.pull_map A.map_val_J).reflect (fun _ _ _ e => Subtype.ext (GA.Piece.ext e)) h
    exact f.pull_map A.map_src (f.pull_map (A.map_pd n) hs)
  mon := f.pullSheets A.mon
  mon_hasMul := f.pull_hasMul A.mon
  map_α := f.pull_map A.map_α
  map_dlog := f.pull_map A.map_dlog

lemma pull_cdga (A : TraySh S) (f : Geom T S) : (A.pull f).cdga = A.cdga.pull f := rfl

def pullMap (A : TraySh S) (f : Geom T S) : Map f A (A.pull f) where
  app _ := .id _
  map := .id _
  map_mon := .id _

lemma pullMap_app (A : TraySh S) (f : Geom T S) (p) : (A.pullMap f).app p = .id _ := rfl

def Map.fromPull (u : Map f A B) : (A.pull f).Hom B where
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map
  map_mon := by rw [Geom.pull_id]; exact u.map_mon

lemma Map.fromPull_post (u : Map f A B) : (A.pullMap f).post u.fromPull = u := rfl

@[implicit_reducible]
def const (S : Site) (X : Tray) : TraySh S where
  stalk _ := X
  sheets := .const S X
  additive := Sheets.const_additive S _
  hasMul := ⟨Sheets.global_const S 1, Sheets.map₂_const S _⟩
  open_deg _ := Sheets.const_open_pred S _
  map_sign := Sheets.map_const S _
  map_d := Sheets.map_const S _
  open_F _ := Sheets.const_open_pred S _
  good_pd n _ s h _ := Sheets.map_const S (fun x => (X.pd n x).val)
    ((Sheets.map_const S GA.Piece.val).reflect (s := s) (fun _ => GA.Piece.val_injective) h)
  mon := .const S X.log.M
  mon_hasMul := ⟨Sheets.global_const S 1, Sheets.map₂_const S _⟩
  map_α := Sheets.map_const S _
  map_dlog := Sheets.map_const S _

variable {X : Tray} {Y : Tray} {Z : Tray}

lemma const_cdga : (const S X).cdga = .const S X := rfl

def fromConst (f : Geom T S) (u : ∀ p, X.Hom (B.stalk p))
    (h : ∀ x, B.sheets.Global (fun p => (u p).f x))
    (k : ∀ m, B.mon.Global (fun p => (u p).map m)) :
    Map f (const S X) B where
  app := u
  map := by
    change (f.pullSheets (.const S X)).Map _ _
    rw [Geom.pull_const]; exact Sheets.map_from_const h
  map_mon := by
    change (f.pullSheets (.const S X.log.M)).Map _ _
    rw [Geom.pull_const]; exact Sheets.map_from_const k

lemma fromConst_app (u : ∀ p, X.Hom (B.stalk p)) (h k) : (fromConst f u h k).app = u := rfl

lemma Map.const_global (u : Map f (const S X) B) (x : X) :
    B.sheets.Global (fun p => (u.app p).f x) :=
  u.map.global (f.pull_global (Sheets.global_const S x))

lemma Map.const_global_mon (u : Map f (const S X) B) (m : X.log.M) :
    B.mon.Global (fun p => (u.app p).map m) :=
  u.map_mon.global (f.pull_global (Sheets.global_const S m))

def constMap (f : Geom T S) (u : X.Hom Y) : Map f (const S X) (const T Y) :=
  fromConst f (fun _ => u)
    (fun x => Sheets.global_const T (u.f x)) (fun m => Sheets.global_const T (u.map m))

lemma constMap_app (f : Geom T S) (u : X.Hom Y) (p) : (constMap f u).app p = u := rfl

lemma constMap_id : constMap (.id S) (.id X) = .id _ := rfl

lemma constMap_comp (f : Geom T S) (g : Geom U T) (v : Y.Hom Z) (u : X.Hom Y) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

lemma const_at (h : X.At L) : (const S X).At L := fun _ => h

lemma const_safe (h : X.Safe L) : (const S X).Safe L := fun _ => h

lemma const_src_sheets (S : Site) (X : Tray) :
    (const S X).src.A.sheets = .const S X.deg0 :=
  CDGASh.const_pieceSheets S X 0

/-- Identify source of constant tray sheaf with constant pre-log ring sheaf. -/
def constSrc (S : Site) (X : Tray) : (const S X).src.Hom (.const S X.src) :=
  .ofVertical (fun _ => .id _) (by rw [const_src_sheets]; exact .id _) (.id _)

def constSrcInv (S : Site) (X : Tray) : (PLRingSh.const S X.src).Hom (const S X).src :=
  .ofVertical (fun _ => .id _) (by rw [const_src_sheets]; exact .id _) (.id _)

lemma constSrc_stalk (p) : (constSrc S X).stalk p = .id _ := rfl

lemma constSrcInv_stalk (p) : (constSrcInv S X).stalk p = .id _ := rfl

lemma constSrc_post : (constSrc S X).post (constSrcInv S X) = .id _ := rfl

lemma constSrcInv_post : (constSrcInv S X).post (constSrc S X) = .id _ := rfl

lemma constMap_src (f : Geom T S) (u : X.Hom Y) :
    ((constMap f u).src.post (constSrc T Y)) =
      (PLRingSh.Map.const f u.src).pre (constSrc S X) := rfl

lemma constMap_src' (f : Geom T S) (u : X.Hom Y) :
    (constMap f u).src.pre (constSrcInv S X) =
      (PLRingSh.Map.const f u.src).post (constSrcInv T Y) := rfl

/-! ## Stalkwise isomorphisms -/

namespace Map

def ofVertical (u : ∀ p, (A.stalk p).Hom (A'.stalk p))
    (h : A.sheets.Map A'.sheets (fun p => (u p).f))
    (k : A.mon.Map A'.mon (fun p => (u p).map)) :
    A.Hom A' where
  app := u
  map := by rw [Geom.pull_id]; exact h
  map_mon := by rw [Geom.pull_id]; exact k

/-- Isomorphism on stalks. -/
def IsIso (u : Map f A B) : Prop := ∀ p, (u.app p).IsIso

lemma id_isIso : (id A).IsIso := fun _ => Tray.Hom.id_isIso

lemma IsIso.comp {u : Map f A B} {v : Map g B C}
    (k : v.IsIso) (h : u.IsIso) : (v.comp u).IsIso :=
  fun p => (k p).comp (h (g p))

lemma IsIso.pre {u : Map f A B} {v : A'.Hom A}
    (h : u.IsIso) (k : v.IsIso) : (u.pre v).IsIso :=
  fun p => (h p).comp (k (f p))

lemma IsIso.post {u : Map f A B} {v : B.Hom B'}
    (h : u.IsIso) (k : v.IsIso) : (u.post v).IsIso :=
  fun p => (k p).comp (h p)

lemma IsIso.cancel_pre {u : A'.Hom A} (h : u.IsIso) {v w : Map f A B} :
    v.pre u = w.pre u ↔ v = w :=
  ⟨fun e => ext fun p => (h (f p)).cancel_right.mp (congr_app e p), fun e => e ▸ rfl⟩

lemma IsIso.cancel_post {u : B.Hom B'} (h : u.IsIso) {v w : Map f A B} :
    v.post u = w.post u ↔ v = w :=
  ⟨fun e => ext fun p => (h p).cancel_left.mp (congr_app e p), fun e => e ▸ rfl⟩

lemma isIso {u : A.Hom A'} {v : A'.Hom A}
    (h : u.post v = id A) (k : v.post u = id A') : u.IsIso :=
  fun p => Tray.Hom.isIso (σ := v.app p) (congr_app h p) (congr_app k p)

/-- Inverse of a vertical isomorphism. -/
def symm (u : A.Hom A') (h : u.IsIso) : A'.Hom A :=
  ofVertical (fun p => (u.app p).symm (h p))
    (fun _ _ k => u.vertical.reflect (fun p => (h p).injective)
      (k.congr (fun p _ => (Tray.Hom.f_symm_apply (h p) _).symm)))
    (fun _ _ k => u.vertical_mon.reflect (fun p => (h p).map_bijective.injective)
      (k.congr (fun p _ => (Tray.Hom.map_symm_apply (h p) _).symm)))

variable {u : A.Hom A'} (h : u.IsIso)

lemma symm_app (p) : (u.symm h).app p = (u.app p).symm (h p) := rfl

lemma IsIso.symm : (u.symm h).IsIso := fun p => (h p).symm

lemma symm_post : (u.symm h).post u = id A' :=
  ext fun p => Tray.Hom.comp_symm (h p)

lemma post_symm : u.post (u.symm h) = id A :=
  ext fun p => Tray.Hom.symm_comp (h p)

lemma symm_comp_arrow : ((u.symm h).comp u).arrow = .id _ := by
  simpa using congrArg arrow (post_symm h)

lemma comp_symm_arrow : (u.comp (u.symm h)).arrow = .id _ := by
  simpa using congrArg arrow (symm_post h)

include h
lemma IsIso.at_iff : A.At L ↔ A'.At L := by
  exact forall_congr' fun p => (h p).at_iff

lemma IsIso.safe_iff : A.Safe L ↔ A'.Safe L := by
  exact forall_congr' fun p => (h p).safe_iff

end Map
end TraySh
end OAI.NumberTheory.Transcendence

/-!
# Tray coefficients

Sheaves of PD trays contravariant over a diagram `Sites`.
Same pattern as `CDGACoeffs`. Forgetful functors `cdga` and `src`.
-/

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v
variable {J : Type*} [Category* J] {I : Type*} [Category* I]

structure TrayCoeffs (S : Sites.{u} J) where
  obj (i : J) : TraySh.{u, v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : TraySh.Map (S.map f) (obj j) (obj i)
  move_id (i : J) : (move (𝟙 i)).arrow = .id _
  move_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (move (f ≫ g)).arrow = (move f).arrow.comp (move g).arrow

namespace TrayCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

/-- Map over a fixed geometric base. -/
@[ext] structure Map (f : T.Map S) (A : TrayCoeffs S) (B : TrayCoeffs T) where
  app (i : J) : TraySh.Map (f.app i) (A.obj i) (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j).arrow = (app i).arrow.comp (A.move g).arrow

abbrev Hom (A : TrayCoeffs S) (B : TrayCoeffs S) := Map (.id S) A B

/-- Total arrow. -/
@[ext] structure Arrow (A : TrayCoeffs S) (B : TrayCoeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j) = (app i).comp (A.move g).arrow

variable {A : TrayCoeffs S} {A' : TrayCoeffs S}
  {B : TrayCoeffs T} {B' : TrayCoeffs T}
  {C : TrayCoeffs U} {D : TrayCoeffs V}
variable {f : T.Map S} {g : U.Map T}

namespace Arrow

@[implicit_reducible]
def base (u : A.Arrow B) : T.Map S where
  app i := (u.app i).base
  naturality g := congrArg TraySh.Arrow.base (u.naturality g).symm

def toMap (u : A.Arrow B) : Map u.base A B where
  app i := (u.app i).toMap
  naturality g := u.naturality g

@[implicit_reducible]
def id (A : TrayCoeffs S) : A.Arrow A where
  app _ := .id _
  naturality _ := by simp

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  app i := (v.app i).comp (u.app i)
  naturality g := by
    rw [← TraySh.Arrow.comp_assoc, v.naturality, TraySh.Arrow.comp_assoc, u.naturality,
      ← TraySh.Arrow.comp_assoc]

lemma base_app (u : A.Arrow B) (i) : u.base.app i = (u.app i).base := rfl

lemma toMap_app (u : A.Arrow B) (i) : u.toMap.app i = (u.app i).toMap := rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma id_base : (id A).base = .id _ := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (funext fun _ => TraySh.Arrow.id_comp _)

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (funext fun _ => TraySh.Arrow.comp_id _)

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (funext fun _ => TraySh.Arrow.comp_assoc ..)

end Arrow

namespace Map

@[implicit_reducible]
def arrow (u : Map f A B) : A.Arrow B where
  app i := (u.app i).arrow
  naturality g := u.naturality g

lemma arrow_base (u : Map f A B) : u.arrow.base = f := rfl

@[simp] lemma arrow_app (u : Map f A B) (i) :
    u.arrow.app i = (u.app i).arrow := rfl

lemma arrow_injective : Function.Injective (arrow : Map f A B → _) := by
  intro u v e
  exact Map.ext (funext fun i => TraySh.Map.arrow_injective
    (congrFun (congrArg Arrow.app e) i))

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

def id (A : TrayCoeffs S) : A.Hom A := (Arrow.id A).toMap

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C :=
  (v.arrow.comp u.arrow).toMap

def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app i := (u.app i).pre (v.app i)
  naturality g := by
    erw [TraySh.Map.pre_arrow, TraySh.Map.pre_arrow]
    exact (u.arrow.comp v.arrow).naturality g

def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app i := (u.app i).post (v.app i)
  naturality g := by
    erw [TraySh.Map.post_arrow, TraySh.Map.post_arrow]
    exact (v.arrow.comp u.arrow).naturality g

lemma id_app (i) : (id A).app i = .id _ := rfl

lemma comp_app (v : Map g B C) (u : Map f A B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma pre_app (u : Map f A B) (v : A'.Hom A) (i) :
    (u.pre v).app i = (u.app i).pre (v.app i) := rfl

lemma post_app (u : Map f A B) (v : B.Hom B') (i) :
    (u.post v).app i = (u.app i).post (v.app i) := rfl

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext (funext fun _ => TraySh.Map.pre_arrow ..)

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext (funext fun _ => TraySh.Map.post_arrow ..)

end Map

/-! ## Reindexing -/

@[implicit_reducible]
def reindex (A : TrayCoeffs S) (F : I ⥤ J) : TrayCoeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move g := A.move (F.map g)
  move_id i := by
    change (A.move (F.map (𝟙 i))).arrow = .id _
    rw [F.map_id, A.move_id]
  move_comp f g := by
    change (A.move (F.map (f ≫ g))).arrow = _
    rw [F.map_comp, A.move_comp]

lemma reindex_obj (A : TrayCoeffs S) (F : I ⥤ J) (i) :
    (A.reindex F).obj i = A.obj (F.obj i) := rfl

lemma reindex_move (A : TrayCoeffs S) (F : I ⥤ J) {i j} (g : i ⟶ j) :
    (A.reindex F).move g = A.move (F.map g) := rfl

def preMap (A : TrayCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    Map (S.preMap η) (A.reindex G) (A.reindex F) where
  app i := A.move (η.app i)
  naturality {i j} g := by
    change (A.move (F.map g)).arrow.comp (A.move (η.app j)).arrow =
      (A.move (η.app i)).arrow.comp (A.move (G.map g)).arrow
    rw [← A.move_comp, η.naturality, A.move_comp]

lemma preMap_app (A : TrayCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.move (η.app i) := rfl

@[simp] lemma preMap_id (A : TrayCoeffs S) (F : I ⥤ J) :
    (A.preMap (𝟙 F)).arrow = .id _ :=
  Arrow.ext (funext fun _ => A.move_id _)

lemma preMap_comp (A : TrayCoeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (ε : G ⟶ H) :
    (A.preMap (η ≫ ε)).arrow = (A.preMap η).arrow.comp (A.preMap ε).arrow :=
  Arrow.ext (funext fun _ => A.move_comp ..)

@[implicit_reducible]
def Arrow.reindex (u : A.Arrow B) (F : I ⥤ J) : (A.reindex F).Arrow (B.reindex F) where
  app i := u.app (F.obj i)
  naturality g := u.naturality (F.map g)

lemma Arrow.reindex_app (u : A.Arrow B) (F : I ⥤ J) (i) :
    (u.reindex F).app i = u.app (F.obj i) := rfl

lemma Arrow.pre_naturality (u : A.Arrow B) {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).arrow.comp (u.reindex G) =
      (u.reindex F).comp (A.preMap η).arrow :=
  Arrow.ext (funext fun i => u.naturality (η.app i))

def Map.reindex (u : Map f A B) (F : I ⥤ J) :
    Map (f.pre F) (A.reindex F) (B.reindex F) :=
  (u.arrow.reindex F).toMap

lemma Map.reindex_app (u : Map f A B) (F : I ⥤ J) (i) :
    (u.reindex F).app i = u.app (F.obj i) := rfl

lemma Map.reindex_arrow (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).arrow = u.arrow.reindex F := rfl

/-! ## Vertical maps -/

/-- Constructor phrasing compatibility pointwise (rather than as arrows). -/
def vertical (u : ∀ i, (A.obj i).Hom (A'.obj i))
    (h : ∀ {i j} (g : i ⟶ j) p,
      ((A'.move g).app p).comp ((u j).app (S.map g p)) =
      ((u i).app p).comp ((A.move g).app p)) : A.Hom A' where
  app := u
  naturality g := TraySh.Arrow.ext ((Sites.Map.id S).naturality g).symm fun p =>
    heq_of_eq (h g p)

lemma Map.comm (u : A.Hom A') {i j} (g : i ⟶ j) (p) :
    ((A'.move g).app p).comp ((u.app j).app (S.map g p)) =
    ((u.app i).app p).comp ((A.move g).app p) :=
  eq_of_heq (TraySh.Arrow.congr_app (u.naturality g) p)

/-- If paths differ only by pre- and post-composition by vertical arrows,
check equality on stalks without transporting. -/
lemma Map.vertical_square (u : A.Hom A') (v : B.Hom B') (i : Map f A B)
    (j : Map f A' B')
    (h : ∀ k p,
      ((v.app k).app p).comp ((i.app k).app p) =
      ((j.app k).app p).comp ((u.app k).app (f.app k p))) :
    v.arrow.comp i.arrow = j.arrow.comp u.arrow := by
  rw [← Map.post_arrow, ← Map.pre_arrow, Map.arrow_inj]
  exact Map.ext (funext fun k => TraySh.Map.ext (h k))

/-! ## Constant coefficients -/

@[implicit_reducible]
def const (S : Sites J) (X : Tray) : TrayCoeffs S where
  obj _ := .const _ X
  move _ := TraySh.constMap _ (.id X)
  move_id i := TraySh.Arrow.ext (S.map_id i) fun _ => .rfl
  move_comp f g := TraySh.Arrow.ext (S.map_comp f g) fun _ => .rfl

lemma const_obj (S : Sites J) (X : Tray) (i) : (const S X).obj i = .const _ X := rfl

lemma const_move (S : Sites J) (X : Tray) {i j} (f : i ⟶ j) :
    (const S X).move f = TraySh.constMap _ (.id X) := rfl

variable {X : Tray} {Y : Tray} {Z : Tray}

def constMap (f : T.Map S) (u : X.Hom Y) : Map f (const S X) (const T Y) where
  app _ := TraySh.constMap _ u
  naturality g := TraySh.Arrow.ext (f.naturality g).symm fun _ => .rfl

lemma constMap_app (f : T.Map S) (u : X.Hom Y) (i) :
    (constMap f u).app i = TraySh.constMap _ u := rfl

@[simp] lemma constMap_id : constMap (.id S) (.id X) = .id _ := rfl

lemma constMap_comp (f : T.Map S) (g : U.Map T) (v : Y.Hom Z) (u : X.Hom Y) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

/-! ## Forgetting -/

variable {f' : T.Map S}

@[implicit_reducible]
def cdga (A : TrayCoeffs S) : CDGACoeffs S where
  obj i := (A.obj i).cdga
  move g := (A.move g).cdga
  move_id i := congrArg TraySh.Arrow.cdga (A.move_id i)
  move_comp g h := congrArg TraySh.Arrow.cdga (A.move_comp g h)

def Map.cdga (u : Map f A B) : CDGACoeffs.Map f A.cdga B.cdga where
  app i := (u.app i).cdga
  naturality g := congrArg TraySh.Arrow.cdga (u.naturality g)

lemma cdga_obj (A : TrayCoeffs S) (i) : A.cdga.obj i = (A.obj i).cdga := rfl

lemma cdga_move (A : TrayCoeffs S) {i j} (g : i ⟶ j) :
    A.cdga.move g = (A.move g).cdga := rfl

lemma Map.cdga_app (u : Map f A B) (i) : u.cdga.app i = (u.app i).cdga := rfl

@[implicit_reducible]
def Arrow.cdga (u : A.Arrow B) : A.cdga.Arrow B.cdga :=
  u.toMap.cdga.arrow

lemma Arrow.cdga_base (u : A.Arrow B) : u.cdga.base = u.base := rfl

lemma Arrow.cdga_toMap (u : A.Arrow B) : u.cdga.toMap = u.toMap.cdga := rfl

lemma Arrow.id_cdga : (Arrow.id A).cdga = .id _ := rfl

lemma Arrow.comp_cdga (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cdga = v.cdga.comp u.cdga := rfl

namespace Map

lemma id_cdga : (id A).cdga = .id _ := rfl

lemma arrow_cdga (u : Map f A B) : u.arrow.cdga = u.cdga.arrow := rfl

lemma comp_cdga (v : Map g B C) (u : Map f A B) :
    (v.comp u).cdga = v.cdga.comp u.cdga := rfl

lemma pre_cdga (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).cdga = u.cdga.pre v.cdga := rfl

lemma post_cdga (u : Map f A B) (v : B.Hom B') :
    (u.post v).cdga = u.cdga.post v.cdga := rfl

lemma congr_cdga {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow) :
    u.cdga.arrow = v.cdga.arrow :=
  congrArg Arrow.cdga h

end Map

lemma reindex_cdga (A : TrayCoeffs S) (F : I ⥤ J) :
    (A.reindex F).cdga = A.cdga.reindex F := rfl

lemma Map.reindex_cdga (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).cdga = u.cdga.reindex F := rfl

lemma preMap_cdga (A : TrayCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).cdga = A.cdga.preMap η := rfl

@[implicit_reducible]
def src (A : TrayCoeffs S) : PLRingCoeffs S where
  obj i := (A.obj i).src
  move g := (A.move g).src
  move_id i := congrArg TraySh.Arrow.src (A.move_id i)
  move_comp g h := congrArg TraySh.Arrow.src (A.move_comp g h)

def Map.src (u : Map f A B) : PLRingCoeffs.Map f A.src B.src where
  app i := (u.app i).src
  naturality g := congrArg TraySh.Arrow.src (u.naturality g)

lemma src_obj (A : TrayCoeffs S) (i) : A.src.obj i = (A.obj i).src := rfl

lemma src_move (A : TrayCoeffs S) {i j} (g : i ⟶ j) :
    A.src.move g = (A.move g).src := rfl

lemma Map.src_app (u : Map f A B) (i) : u.src.app i = (u.app i).src := rfl

@[implicit_reducible]
def Arrow.src (u : A.Arrow B) : A.src.Arrow B.src :=
  u.toMap.src.arrow

lemma Arrow.src_base (u : A.Arrow B) : u.src.base = u.base := rfl

lemma Arrow.src_toMap (u : A.Arrow B) : u.src.toMap = u.toMap.src := rfl

lemma Arrow.id_src : (Arrow.id A).src = .id _ := rfl

lemma Arrow.comp_src (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).src = v.src.comp u.src := rfl

namespace Map

lemma id_src : (id A).src = .id _ := rfl

lemma arrow_src (u : Map f A B) : u.arrow.src = u.src.arrow := rfl

lemma comp_src (v : Map g B C) (u : Map f A B) :
    (v.comp u).src = v.src.comp u.src := rfl

lemma pre_src (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).src = u.src.pre v.src := rfl

lemma post_src (u : Map f A B) (v : B.Hom B') :
    (u.post v).src = u.src.post v.src := rfl

lemma congr_src {u : Map f A B} {v : Map f' A B} (h : u.arrow = v.arrow) :
    u.src.arrow = v.src.arrow :=
  congrArg Arrow.src h

end Map

lemma reindex_src (A : TrayCoeffs S) (F : I ⥤ J) :
    (A.reindex F).src = A.src.reindex F := rfl

lemma Map.reindex_src (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).src = u.src.reindex F := rfl

lemma preMap_src (A : TrayCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).src = A.src.preMap η := rfl

lemma const_cdga : (const S X).cdga = .const S X := rfl

lemma constMap_cdga (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).cdga = CDGACoeffs.constMap f u.toCDGA := rfl

def constSrc (S : Sites J) (X : Tray) : (const S X).src.Hom (.const S X.src) :=
  PLRingCoeffs.vertical (fun _ => TraySh.constSrc _ X) (fun _ _ => rfl)

def constSrcInv (S : Sites J) (X : Tray) :
    (PLRingCoeffs.const S X.src).Hom (const S X).src :=
  PLRingCoeffs.vertical (fun _ => TraySh.constSrcInv _ X) (fun _ _ => rfl)

lemma constSrc_app (i) : (constSrc S X).app i = TraySh.constSrc _ X := rfl

lemma constSrcInv_app (i) : (constSrcInv S X).app i = TraySh.constSrcInv _ X := rfl

lemma constSrc_post : (constSrc S X).post (constSrcInv S X) = .id _ := rfl

lemma constSrcInv_post : (constSrcInv S X).post (constSrc S X) = .id _ := rfl

lemma constMap_src (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).src.post (constSrc T Y) =
      (PLRingCoeffs.constMap f u.src).pre (constSrc S X) := rfl

lemma constMap_src' (f : T.Map S) (u : X.Hom Y) :
    (constMap f u).src.pre (constSrcInv S X) =
      (PLRingCoeffs.constMap f u.src).post (constSrcInv T Y) := rfl

/-! ## Stalkwise conditions -/

def At (A : TrayCoeffs S) (L : ℕ∞) : Prop := ∀ i, (A.obj i).At L

def Safe (A : TrayCoeffs S) (L : ℕ∞) : Prop := ∀ i, (A.obj i).Safe L

variable {L L' : ℕ∞}

@[simp] lemma at_top (A : TrayCoeffs S) : A.At ⊤ := fun i => (A.obj i).at_top

@[simp] lemma safe_coe (A : TrayCoeffs S) (n : ℕ) : A.Safe n := fun i => (A.obj i).safe_coe n

lemma At.mono (h : A.At L) (e : L ≤ L') : A.At L' := fun i => (h i).mono e

lemma Safe.mono (h : A.Safe L) (e : L' ≤ L) : A.Safe L' := fun i => (h i).mono e

lemma const_at (h : X.At L) : (const S X).At L := fun _ _ => h

lemma const_safe (h : X.Safe L) : (const S X).Safe L := fun _ _ => h

lemma At.reindex (h : A.At L) (F : I ⥤ J) : (A.reindex F).At L := fun i => h (F.obj i)

lemma Safe.reindex (h : A.Safe L) (F : I ⥤ J) : (A.reindex F).Safe L := fun i => h (F.obj i)

namespace Map

lemma congr_app {u v : Map f A B} (h : u = v) (i) : u.app i = v.app i := h ▸ rfl

lemma safe (u : Map f A B) (h : A.Safe L) : B.Safe L := fun i => (u.app i).safe (h i)

/-- Isomorphism on stalks. -/
def IsIso (u : Map f A B) : Prop := ∀ i, (u.app i).IsIso

lemma id_isIso : (id A).IsIso := fun _ => TraySh.Map.id_isIso

lemma IsIso.comp {u : Map f A B} {v : Map g B C}
    (k : v.IsIso) (h : u.IsIso) : (v.comp u).IsIso :=
  fun i => (k i).comp (h i)

lemma IsIso.pre {u : Map f A B} {v : A'.Hom A}
    (h : u.IsIso) (k : v.IsIso) : (u.pre v).IsIso :=
  fun i => (h i).pre (k i)

lemma IsIso.post {u : Map f A B} {v : B.Hom B'}
    (h : u.IsIso) (k : v.IsIso) : (u.post v).IsIso :=
  fun i => (h i).post (k i)

attribute [local implicit_reducible] Geom.id Sites.Map.id
lemma IsIso.cancel_pre {u : A'.Hom A} (h : u.IsIso) {v w : Map f A B} :
    v.pre u = w.pre u ↔ v = w :=
  ⟨fun e => Map.ext <| funext fun i => (h i).cancel_pre.mp (congr_app e i), fun e => e ▸ rfl⟩

lemma IsIso.cancel_post {u : B.Hom B'} (h : u.IsIso) {v w : Map f A B} :
    v.post u = w.post u ↔ v = w :=
  ⟨fun e => Map.ext <| funext fun i => (h i).cancel_post.mp (congr_app e i), fun e => e ▸ rfl⟩

lemma isIso {u : A.Hom A'} {v : A'.Hom A}
    (h : u.post v = id A) (k : v.post u = id A') : u.IsIso :=
  fun i => TraySh.Map.isIso (v := v.app i) (congr_app h i) (congr_app k i)

/-- Inverse of a vertical isomorphism. -/
def symm (u : A.Hom A') (h : u.IsIso) : A'.Hom A :=
  vertical (fun i => (u.app i).symm (h i)) <| by
    intro i j g p
    rw [TraySh.Map.symm_app, TraySh.Map.symm_app]
    apply (h i p).cancel_left.mp
    rw [← Tray.Hom.comp_assoc, ← u.comm, Tray.Hom.comp_assoc, Tray.Hom.comp_symm,
      ← Tray.Hom.comp_assoc, Tray.Hom.comp_symm, Tray.Hom.id_comp, Tray.Hom.comp_id]

variable {u : A.Hom A'} (h : u.IsIso)

lemma symm_app (i) : (u.symm h).app i = (u.app i).symm (h i) := rfl

lemma IsIso.symm : (u.symm h).IsIso := fun i => (h i).symm

lemma symm_post : (u.symm h).post u = id A' :=
  Map.ext <| funext fun i => TraySh.Map.symm_post (h i)

lemma post_symm : u.post (u.symm h) = id A :=
  Map.ext <| funext fun i => TraySh.Map.post_symm (h i)

lemma symm_comp_arrow : ((u.symm h).comp u).arrow = .id _ := by
  simpa using congrArg arrow (post_symm h)

lemma comp_symm_arrow : (u.comp (u.symm h)).arrow = .id _ := by
  simpa using congrArg arrow (symm_post h)

include h
lemma IsIso.at_iff : A.At L ↔ A'.At L := by
  exact forall_congr' fun i => (h i).at_iff

lemma IsIso.safe_iff : A.Safe L ↔ A'.Safe L := by
  exact forall_congr' fun i => (h i).safe_iff

end Map
end TrayCoeffs
end OAI.NumberTheory.Transcendence
