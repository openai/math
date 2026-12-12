module

public import OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom

/-!
# Associated log structure and strictness on sites

For a sheaf of pre-log rings we construct its associated log structure.
Apply logification stalkwise; construct sheets via the induced coaction
of the Godement comonad on the family of monoids.
For morphisms over a geometric map we define strictness, prove its
universal mapping property, and construct log pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

namespace Site.G

section

variable {R : X.pt → Type*} [∀ p, CommRing (R p)]
variable (P : ∀ p, Prelog (R p))
variable {p : X.pt}

/-- The Godement comonad applied to a family of pre-log rings. -/
abbrev prelog (p : X.pt) : Prelog (G R p) where
  M := G (fun p => (P p).M) p
  α := mapMulHom (fun p => (P p).α)

lemma prelog_α (m : (prelog P p).M) :
    (prelog P p).α m = map (fun q => (P q).α) m := rfl

abbrev extractPrelog : (prelog P p).Hom (P p) extractRingHom :=
  ⟨extractMulHom, fun m => (extract_map (fun q => (P q).α) m).symm⟩

abbrev dupPrelog : (prelog P p).Hom (prelog (prelog P) p) dupRingHom :=
  ⟨dupMulHom, fun m => (dup_map (fun q => (P q).α) m).symm⟩

variable {P} {S : X.pt → Type*} [∀ q, CommRing (S q)] {Q : ∀ q, Prelog (S q)}

abbrev mapPrelog {a : ∀ q, R q →+* S q} (φ : ∀ q, (P q).Hom (Q q) (a q)) :
    (prelog P p).Hom (prelog Q p) (mapRingHom a) where
  map := mapMulHom (fun q => (φ q).map)
  comm m := by
    simp only [mapRingHom_apply, mapMulHom_apply, map_map, Prelog.Hom.comm]

variable {T : Y.pt → Type*} [∀ q, CommRing (T q)] {U : ∀ q, Prelog (T q)}

abbrev _root_.OAI.NumberTheory.Transcendence.Geom.gOverPrelog (f : Geom Y X)
    {a : ∀ q, R (f q) →+* T q} (φ : ∀ q, (P (f q)).Hom (U q) (a q)) {p : Y.pt} :
    (prelog P (f p)).Hom (prelog U p) (f.gOverRingHom a) where
  map := f.gOverMulHom (fun q => (φ q).map)
  comm m := by
    simp only [mapMulHom_apply, Geom.gOverRingHom_apply, Geom.gOverMulHom_apply,
      f.map_gOver, f.gOver_map, Prelog.Hom.comm]

lemma prelog_isLog (h : ∀ q, (P q).IsLog) (p : X.pt) : (prelog P p).IsLog := by
  classical
  let l (q) (x : R q) := if hx : IsUnit x then (h q).unit hx.unit else 1
  intro u
  have hu : Pred (fun q => IsUnit (M := R q)) (u : G R p) := by
    suffices ∀ v w : G R p, v * w = 1 → Pred (fun q => IsUnit (M := R q)) v from
      this _ _ u.mul_inv
    intro v w
    induction v, w using inductionOn₂ with | _ V s t x =>
    intro e
    rw [← germ_mul, ← germ_one x, germ_eq] at e
    obtain ⟨W, y, i, he, e⟩ := e
    exact (pred_germ_iff ..).mpr ⟨W, y, i, he, fun q z =>
      (Units.mkOfMulEqOne _ _ (e q z)).isUnit⟩
  refine ⟨map l u, ?_, ?_⟩
  · beta_reduce
    rw [prelog_α, map_map]
    refine Eq.trans ?_ (map_id (u : G R p))
    rw [← pred_eq_iff]
    exact hu.mono fun q x hx => by simp [l, hx]
  · intro m hm
    rw [prelog_α] at hm
    rw [← hm, map_map]
    rw [← hm, pred_map_iff] at hu
    exact (map_id m).symm.trans ((pred_eq_iff ..).mp
      (hu.mono fun q x hx => by simp [l, hx]))

end

end Site.G

namespace Sheets

variable {R : X.pt → Type*} [∀ p, MulOneClass (R p)] (a : Sheets R) [h : a.HasMul]

def coactMulHom (p : X.pt) : R p →* G R p where
  toFun := a.coact p
  map_one' := h.one.coact p
  map_mul' := h.mul.coact p

lemma coactMulHom_apply (p : X.pt) (x : R p) :
    a.coactMulHom p x = a.coact p x := rfl

end Sheets

def RingSh.coact (A : RingSh X) (p : X.pt) : A p →+* G A p where
  __ := A.sheets.coactAddHom p
  __ := A.sheets.coactMulHom p

lemma RingSh.coact_apply (A : RingSh X) (p : X.pt) (x : A p) :
    A.coact p x = A.sheets.coact p x := rfl

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}

lemma RingSh.Map.coact (a : RingSh.Map f A B) (p : Y.pt) (x : A (f p)) :
    B.coact p (a p x) = f.gOver (fun p => a p) (A.coact (f p) x) :=
  (f.map_pull_iff_coact ..).mp a.good p x

lemma Prelog.Hom.IsStrict.map_ext {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {P : Prelog R} {Q : Prelog S} {U : Prelog T}
    {f : R →+* S} {g g' : S →+* T} {φ : P.Hom Q f}
    (h : φ.IsStrict) (hu : U.IsLog) (ψ : Q.Hom U g) (τ : Q.Hom U g')
    (hg : ∀ x, g x = g' x) (h' : ∀ m, ψ.map (φ.map m) = τ.map (φ.map m))
    (x) : ψ.map x = τ.map x := by
  obtain rfl := RingHom.ext hg
  rw [h.ext hu h']

namespace PrelogSh

variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}

def coact (P : PrelogSh A) (p : X.pt) :
    (P.stalk p).Hom (G.prelog P.stalk p) (A.coact p) :=
  ⟨P.sheets.coactMulHom p, fun x => (P.good.coact p x).symm⟩

lemma coact_map_apply (P : PrelogSh A) (p : X.pt) (m : P.M p) :
    (P.coact p).map m = P.sheets.coact p m := rfl

lemma Map.coact (φ : P.Map Q a) (p : Y.pt) (m : P.M (f p)) :
    Q.sheets.coact p (φ.map p m) =
      f.gOver (fun p => φ.map p) (P.sheets.coact (f p) m) :=
  (f.map_pull_iff_coact ..).mp φ.good p m

section

variable (P)

def assocCoact (p : X.pt) :
    (P.stalk p).assoc.Hom (G.prelog (fun q => (P.stalk q).assoc) p) (A.coact p) := by
  let φ := (G.mapPrelog (fun q => (P.stalk q).toAssoc)).comp (P.coact p)
  exact (φ.ofEq (f' := A.coact p) (RingHom.ext fun x => G.map_id (A.coact p x))).liftAssoc
    (G.prelog_isLog (fun q => (P.stalk q).assoc_isLog) p)

lemma assocCoact_toAssoc (p : X.pt) (m : P.M p) :
    (P.assocCoact p).map ((P.stalk p).toAssoc.map m) =
      G.map (fun q => (P.stalk q).toAssoc.map) (P.sheets.coact p m) := by
  rw [assocCoact, Prelog.Hom.liftAssoc_toAssoc]; rfl

lemma assocCoact_isCoaction :
    G.IsCoaction (fun p x => (P.assocCoact p).map x) := by
  let L (p : X.pt) := (P.stalk p).assoc
  have hl (p : X.pt) : (L p).IsLog := (P.stalk p).assoc_isLog
  constructor
  · intro p x
    refine (P.stalk p).toAssoc_strict.map_ext (hl p)
      ((G.extractPrelog L).comp (P.assocCoact p)) (.id _)
      (A.sheets.extract_coact p) ?_ x
    intro m
    change G.extract ((P.assocCoact p).map _) = (P.stalk p).toAssoc.map m
    rw [assocCoact_toAssoc, G.extract_map, Sheets.extract_coact]
  · intro p x
    refine (P.stalk p).toAssoc_strict.map_ext (G.prelog_isLog (G.prelog_isLog hl) p)
      ((G.dupPrelog L).comp (P.assocCoact p))
      ((G.mapPrelog P.assocCoact).comp (P.assocCoact p))
      (A.sheets.dup_coact p) ?_ x
    intro m
    change G.dup ((P.assocCoact p).map _) =
      G.map (fun q => (P.assocCoact q).map) ((P.assocCoact p).map _)
    rw [assocCoact_toAssoc, G.dup_map, Sheets.dup_coact, G.map_map, G.map_map]
    exact congrArg (fun f => G.map f (P.sheets.coact p m))
      (funext fun q => funext fun n => (P.assocCoact_toAssoc q n).symm)

/-- Associated log structure. -/
@[implicit_reducible]
def assoc : PrelogSh A where
  stalk p := (P.stalk p).assoc
  sheets := Sheets.ofCoalgebra _ P.assocCoact_isCoaction
  hasMul := {
    one := by
      rw [Sheets.global_iff_coact, Sheets.coact_ofCoalgebra]
      exact fun p => map_one (P.assocCoact p).map
    mul := by
      rw [Sheets.map₂_iff_coact, Sheets.coact_ofCoalgebra]
      exact fun p x y => map_mul (P.assocCoact p).map x y }
  good := by
    rw [Sheets.map_iff_coact, Sheets.coact_ofCoalgebra]
    exact fun p m => ((P.assocCoact p).comm m).symm

lemma assoc_isLog : P.assoc.IsLog := fun _ => Prelog.assoc_isLog _

def toAssoc : P.Map P.assoc (RingSh.Map.id A) where
  stalk p := (P.stalk p).toAssoc
  good := by
    erw [Geom.pull_id, Sheets.map_iff_coact]
    simp only [assoc, Sheets.coact_ofCoalgebra]
    exact P.assocCoact_toAssoc

lemma toAssoc_stalk (p : X.pt) : P.toAssoc.stalk p = (P.stalk p).toAssoc := rfl

end

namespace Map

/-- Strict on every stalk (after logification). -/
def IsStrict (φ : P.Map Q a) : Prop := ∀ p, (φ.stalk p).IsStrict

variable {φ : P.Map Q a} {ψ : Q.Map R b}

namespace IsStrict

lemma stalk' (h : φ.IsStrict) (p : Y.pt) (q : X.pt) (e : f p = q) :
    (φ.stalk' p q e).IsStrict := by subst q; exact h p

lemma id (P : PrelogSh A) : (Map.id P).IsStrict :=
  fun p => Prelog.Hom.IsStrict.id (P.stalk p)

lemma comp (k : ψ.IsStrict) (h : φ.IsStrict) : (ψ.comp φ).IsStrict :=
  fun p => (k p).comp (h (g p))

lemma of_comp (k : (ψ.comp φ).IsStrict) (h : φ.IsStrict) : ψ.IsStrict :=
  fun p => (k p).of_comp (h (g p))

lemma castBase_iff {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (ha : ∀ s, a'.rawMap s = a.rawMap s) :
    (φ.castBase a' e ha).IsStrict ↔ φ.IsStrict := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw ha; rfl

lemma castBase (h : φ.IsStrict) {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (ha : ∀ s, a'.rawMap s = a.rawMap s) : (φ.castBase a' e ha).IsStrict :=
  (castBase_iff ..).mpr h

lemma of_raw (h : φ.IsStrict) {f' : Geom Y X} {a' : RingSh.Map f' A B}
    {φ' : P.Map Q a'} (e : f = f') (ea : ∀ s, a.rawMap s = a'.rawMap s)
    (em : ∀ m, φ.rawMap m = φ'.rawMap m) : φ'.IsStrict := by
  subst f'; cases RingSh.Map.ext_raw ea; cases Map.ext_raw em
  exact h

lemma of_trivial (φ : P.Map Q a) (hq : ∀ p m, IsUnit (Q.α p m)) : φ.IsStrict :=
  fun p => .of_trivial _ (fun m => (φ.comm p m) ▸ hq p _) (hq p)

lemma ext (h : φ.IsStrict) (hr : R.IsLog) {ψ τ : Q.Map R b}
    (he : ∀ m, ψ.rawMap (φ.rawMap m) = τ.rawMap (φ.rawMap m)) :
    ψ = τ := by
  have e : ψ.comp φ = τ.comp φ := Map.ext_raw he
  exact Map.ext (funext fun p => (h (g p)).ext (hr p) fun m =>
    congrArg (fun u => Map.map u p m) e)

lemma raw_ext (h : φ.IsStrict) (hr : R.IsLog) {g' : Geom Z Y} {b' : RingSh.Map g' B C}
    (ψ : Q.Map R b) (τ : Q.Map R b')
    (e : g = g') (eb : ∀ s, b.rawMap s = b'.rawMap s)
    (he : ∀ m, ψ.rawMap (φ.rawMap m) = τ.rawMap (φ.rawMap m))
    (n : Q.Raw) : ψ.rawMap n = τ.rawMap n := by
  subst g'
  cases RingSh.Map.ext_raw eb
  rw [h.ext hr he]

/-- A would-be morphism to a sheaf log ring is regular if it is after
precomposition with a strict morphism. -/
lemma good (h : φ.IsStrict) (hr : R.IsLog)
    (τ : ∀ p, (Q.stalk (g p)).Hom (R.stalk p) (b p))
    (ht : ((f.comp g).pullSheets P.sheets).Map R.sheets
      (fun p x => (τ p).map (φ.map (g p) x))) :
    (g.pullSheets Q.sheets).Map R.sheets (fun p => (τ p).map) := by
  rw [Geom.map_pull_iff_coact] at ht ⊢
  intro p x
  refine (h (g p)).map_ext (G.prelog_isLog hr p)
    ((R.coact p).comp (τ p)) ((g.gOverPrelog τ).comp (Q.coact (g p)))
    (b.coact p) ?_ x
  intro m
  change R.sheets.coact p ((τ p).map (φ.map (g p) m)) =
    g.gOver (fun q => (τ q).map) (Q.sheets.coact (g p) (φ.map (g p) m))
  refine (ht p m).trans ?_
  erw [φ.coact, Geom.gOver_gOver]
  rfl

/-- Descent across a strict map. -/
def desc (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    (τ : P.Map R (b.comp a)) : Q.Map R b where
  stalk p := (h (g p)).desc (hr p) (b p) (τ.stalk p)
  good := h.good hr _ fun _ _ hg => (τ.good hg).congr fun p _ =>
    ((h (g p)).desc_apply (hr p) (b p) (τ.stalk p) _).symm

@[simp] lemma desc_rawMap (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    (τ : P.Map R (b.comp a)) (m : P.Raw) :
    (h.desc hr b τ).rawMap (φ.rawMap m) = τ.rawMap m :=
  funext fun p => (h (g p)).desc_apply (hr p) (b p) (τ.stalk p) _

def descOf (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    {g' : Geom Z X} {c : RingSh.Map g' A C}
    (τ : P.Map R c) (e : g' = f.comp g) (he : ∀ s, b.rawMap (a.rawMap s) = c.rawMap s) :
    Q.Map R b :=
  h.desc hr b (τ.castBase _ e he)

@[simp] lemma descOf_rawMap (h : φ.IsStrict) (hr : R.IsLog) (b : RingSh.Map g B C)
    {g' : Geom Z X} {c : RingSh.Map g' A C}
    (τ : P.Map R c) (e : g' = f.comp g) (he : ∀ s, b.rawMap (a.rawMap s) = c.rawMap s)
    (m : P.Raw) : (h.descOf hr b τ e he).rawMap (φ.rawMap m) = τ.rawMap m := by
  erw [descOf, desc_rawMap, castBase_rawMap]

end IsStrict

end Map

lemma unitsMap_strict (a : RingSh.Map f A B) : (unitsMap a).IsStrict :=
  .of_trivial _ (fun _ _ => Units.isUnit _)

lemma toAssoc_strict (P : PrelogSh A) : P.toAssoc.IsStrict :=
  fun p => (P.stalk p).toAssoc_strict

lemma pushMap_strict (P : PrelogSh A) (a : RingSh.Map f A B) :
    (P.pushMap a).IsStrict :=
  fun p => (P.stalk (f p)).pushHom_strict (a p)

abbrev Vertical (P P' : PrelogSh A) := P.Map P' (RingSh.Map.id A)

namespace Map

lemma good_id {P' : PrelogSh A} (φ : P.Vertical P') :
    P.sheets.Map P'.sheets (fun p => φ.map p) := by
  have h := φ.good
  rw [Geom.pull_id] at h
  exact h

def pre {P' : PrelogSh A} (φ : P.Map Q a) (u : P'.Vertical P) : P'.Map Q a where
  stalk p := (φ.stalk p).comp (u.stalk (f p))
  good := φ.good.comp (f.pull_map u.good_id)

def post {Q' : PrelogSh B} (φ : P.Map Q a) (v : Q.Vertical Q') : P.Map Q' a where
  stalk p := (v.stalk p).comp (φ.stalk p)
  good := v.good_id.comp φ.good

@[simp] lemma pre_rawMap_apply {P' : PrelogSh A} (φ : P.Map Q a) (u : P'.Vertical P)
    (m : P'.Raw) :
    (φ.pre u).rawMap m = φ.rawMap (u.rawMap m) := rfl

@[simp] lemma post_rawMap_apply {Q' : PrelogSh B} (φ : P.Map Q a) (v : Q.Vertical Q')
    (m : P.Raw) :
    (φ.post v).rawMap m = v.rawMap (φ.rawMap m) := rfl

def liftAssoc (φ : P.Map Q a) (hq : Q.IsLog) : P.assoc.Map Q a where
  stalk p := (φ.stalk p).liftAssoc (hq p)
  good := P.toAssoc_strict.good hq _ (by
    rw [Geom.pull_comp, Geom.pull_id]
    exact fun _ _ hg => (φ.good hg).congr fun p _ =>
      ((φ.stalk p).liftAssoc_toAssoc (hq p) _).symm)

lemma liftAssoc_stalk (φ : P.Map Q a) (hq : Q.IsLog) (p : Y.pt) :
    (φ.liftAssoc hq).stalk p = (φ.stalk p).liftAssoc (hq p) := rfl

@[simp] lemma liftAssoc_rawMap (φ : P.Map Q a) (hq : Q.IsLog) (m : P.Raw) :
    (φ.liftAssoc hq).rawMap (P.toAssoc.rawMap m) = φ.rawMap m :=
  funext fun p => (φ.stalk p).liftAssoc_toAssoc _ _

def assoc (φ : P.Map Q a) : P.assoc.Map Q.assoc a :=
  (φ.post Q.toAssoc).liftAssoc Q.assoc_isLog

lemma assoc_stalk (φ : P.Map Q a) (p : Y.pt) :
    φ.assoc.stalk p = (φ.stalk p).assoc := rfl

@[simp] lemma assoc_rawMap (φ : P.Map Q a) (m : P.Raw) :
    φ.assoc.rawMap (P.toAssoc.rawMap m) = Q.toAssoc.rawMap (φ.rawMap m) :=
  liftAssoc_rawMap ..

@[simp] lemma assoc_id (P : PrelogSh A) : (id P).assoc = id P.assoc :=
  Map.ext (funext fun p => Prelog.Hom.assoc_id (P.stalk p))

lemma assoc_comp (ψ : Q.Map R b) (φ : P.Map Q a) :
    (ψ.comp φ).assoc = ψ.assoc.comp φ.assoc :=
  Map.ext (funext fun _ => Prelog.Hom.assoc_comp ..)

end Map

/-- Log pullback (even from pre-log structures). -/
@[implicit_reducible]
def pull (P : PrelogSh A) (a : RingSh.Map f A B) : PrelogSh B :=
  (P.push a).assoc

lemma pull_isLog (P : PrelogSh A) (a : RingSh.Map f A B) : (P.pull a).IsLog :=
  (P.push a).assoc_isLog

def pullMap (P : PrelogSh A) (a : RingSh.Map f A B) : P.Map (P.pull a) a :=
  (P.pushMap a).post (P.push a).toAssoc

lemma pullMap_strict (P : PrelogSh A) (a : RingSh.Map f A B) :
    (P.pullMap a).IsStrict :=
  fun p => ((P.push a).toAssoc_strict p).comp (P.pushMap_strict a p)

lemma pullMap_map (P : PrelogSh A) (a : RingSh.Map f A B) (p : Y.pt) :
    (P.pullMap a).map p = ((P.stalk (f p)).push (a p)).toAssoc.map := rfl

def Map.liftPull (φ : P.Map Q a) (hq : Q.IsLog) : (P.pull a).Vertical Q :=
  φ.push.liftAssoc hq

@[simp] lemma Map.liftPull_rawMap (φ : P.Map Q a) (hq : Q.IsLog) (m : P.Raw) :
    (φ.liftPull hq).rawMap ((P.pullMap a).rawMap m) = φ.rawMap m :=
  liftAssoc_rawMap φ.push hq ((P.pushMap a).rawMap m)

lemma Map.strict_iff (φ : P.Map Q a) (hq : Q.IsLog) :
    φ.IsStrict ↔ ∀ p, Function.Bijective ((φ.liftPull hq).map p) :=
  forall_congr' fun p => Prelog.Hom.IsStrict.iff_lift_bijective (hq p)

end PrelogSh

end OAI.NumberTheory.Transcendence
