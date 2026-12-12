module

public import Mathlib.AlgebraicGeometry.Stalk
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)

/-- The tautological local point at y, valued in its stalk. -/
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩

instance (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))

lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this

lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- Support of a point valued in a local ring. -/
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl

@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint

lemma support_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f := CommRingCat.ofHom f))

lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous

lemma specializes_support_map (x : X.pt A) (f : A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _

/-- Evaluation on the stalk. -/
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

instance (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom


/-- Evaluation at a specified stalk, mitigating casts. -/
def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs

lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl

instance (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance

@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)

@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x

lemma eq_of_evalOs' (x x' : X.pt A) (y : X) (h : x.support = y) (h' : x'.support = y)
    (e : x.evalOs' y h = x'.evalOs' y h') : x = x' := by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))

@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)

@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)

lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _

lemma evalOs_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support) :=
  evalOs'_pt f x _ _ rfl rfl

lemma evalOs'_map (x : X.pt A) (f : A →+* B) (y : X)
    (h : x.support = y) (k : (x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h) := by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs', ← map_map, ptOs_map_evalOs']

/-- Evaluation of raw functions. -/
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

lemma eval_def (x : X.pt A) (s : X.Raw) : x.eval s = x.evalOs (s x.support) := rfl

lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl

lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl

lemma eval_map_of_support_eq (x : X.pt A) (f : A →+* B) (s : X.Raw)
    (k : (x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s) := by
  rw [eval_def' _ _ k, x.evalOs'_map f _ rfl]
  rfl

lemma eval_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] (s : X.Raw) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)

@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]

lemma eq_of_eval_reg (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, X.RegAt x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs

lemma eq_of_eval (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, x.eval s = x'.eval s) : x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)

/-- Lift along an open immersion. -/
def lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩

@[simp] lemma pt_lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)

lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩

def restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) : U.toScheme.pt A :=
  x.lift U.ι (by rwa [U.range_ι])

@[simp] lemma pt_restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) :
    U.ι.pt (x.restrict U h) = x :=
  x.pt_lift _ _

end pt

lemma Hom.ext_ptOs (f g : X ⟶ Y) (h : ∀ x : X, f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply, X.germOs_res]
  have h' : f x ∈ U := by rw [hb]; exact hx
  let t := Y.rawOf U s
  have H : (f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t := by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt, pt.eval_pt, pt.eval_ptOs, pt.eval_ptOs, Hom.rawMap_apply,
    Hom.rawMap_apply, Y.rawOf_apply s h', Y.rawOf_apply s hx,
    Hom.mapOs_germOs, Hom.mapOs_germOs] at H
  exact H

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = g.pt x) :
    f = g :=
  f.ext_ptOs g (fun _ => h _)

lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (x : X.pt A), f.pt x = g.pt x) : f = g :=
  f.ext_local_pt g h

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Sp

/-- Raw function on affine space defined by an element of its ring. -/
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom

lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl

/-- Global section defined by an element of R, via ΓSpecIso. -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl

lemma raw_injective : Function.Injective (raw : R → _) := by
  intro r s h
  apply global.injective
  apply (Sp R).germOs_ext
  intro x hx
  rw [← raw_eq_germ, ← raw_eq_germ, h]

lemma exists_raw (s : (Sp R).Raw) (hs : (Sp R).RegOn Set.univ s) : ∃ r, raw r = s := by
  obtain ⟨t, ht⟩ := Scheme.RegOn.exists_section (U := ⊤) hs
  obtain ⟨r, rfl⟩ := global.surjective t
  exact ⟨r, funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩

lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩

@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl

end Sp

namespace Scheme.Hom

/-- Pull back elements of the affine coordinate ring as raw functions. -/
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw

lemma spCoord_def (f : X ⟶ Sp R) (r : R) :
    f.spCoord r = f.rawMap (Sp.raw r) := rfl

lemma regAt_spCoord (f : X ⟶ Sp R) (r : R) (x : X) : X.RegAt x (f.spCoord r) :=
  (Sp.regAt_raw r (f x)).map f x

@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)

lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)

lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    (f ≫ g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl

lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (f ≫ Sp.map g).spCoord a = f.spCoord (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]

lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl

lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]

lemma exists_spCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, f.spCoord = r := by
  have h' (a : R) : ∃ s, X.toSpecΓ.spCoord s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective X.toSpecΓ.spCoord := by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, e]
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩

def ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose

@[simp] lemma spCoord_ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec

end Scheme.Hom

namespace Scheme.pt

lemma pt_hom (x : X.pt A) (f : A →+* B) : x.hom.pt (Sp.pt f) = x.map f := rfl

lemma pt_hom_id (x : X.pt A) : x.hom.pt (Sp.pt (RingHom.id A)) = x :=
  x.map_id

variable [IsLocalRing A] [IsLocalRing B]

lemma eval_map_of_reg (x : X.pt A) (f : A →+* B)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (x.map f).eval s = f (x.eval s) := by
  have hs' : (Sp A).RegOn Set.univ (x.hom.rawMap s) := by
    obtain ⟨U, hU, h⟩ := hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a, ha⟩ := Sp.exists_raw _ hs'
  have hx : x.eval s = a := calc
    _ = (x.hom.pt (Sp.pt (RingHom.id A))).eval s := by rw [pt_hom_id]
    _ = _ := by rw [eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]; rfl
  rw [hx, ← pt_hom, eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]

end Scheme.pt

end AlgebraicGeometry
