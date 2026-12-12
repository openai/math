module

public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Site.Gen

open OverPoint

variable {X Y Z T : Scheme.{0}} {x y z : X.GeomPt}
variable (g : (EtSite X).Gen x y)

/-- Ring map on strict henselizations induced by a generization. -/
def onO : x.O →+* y.O := g.actRing (EtO X)

/-- Induced map of strict localizations. -/
def onLoc : y.loc ⟶ x.loc := Sp.map g.onO

lemma onO_apply (a : x.O) : g.onO a = g.act (EtO X).sheets a := rfl

variable {U V : X.EtChart}

lemma on_res (t : x.Lift U.hom) (i : U ⟶ V) :
    g.on (t.res i) = (g.on t).res i := g.nat i t

lemma onO_germ (t : x.Lift U.hom) (s : Γ(U.left, ⊤)) :
    g.onO (t.germ s) = (g.on t).germ s :=
  g.act_good (EtO.germ_good _ _) t

lemma onLoc_span (t : x.Lift U.hom) : g.onLoc ≫ t.span = (g.on t).span := by
  have aux (i : x.Idx) (u : x.Lift (x.stage i).hom) :
      g.onLoc ≫ u.span = (g.on u).span := by
    apply (Sp.adj (R := x.basis.ring i)).injective
    refine RingHom.ext fun s => Sp.global.symm.injective ?_
    rw [Sp.adj_comp, onLoc, Sp.global_symm_appTop_map]
    exact g.onO_germ u (Sp.global s)
  obtain ⟨i, f, w, e⟩ := x.basis.exists_factor t
  let j : x.stage i ⟶ U := ⟨f,w⟩
  let u : x.Lift (x.stage i).hom := x.basis.pt i
  rw [← show u.res j = t from Lift.ext e, on_res, span_res, span_res, ← Category.assoc, aux]

@[reassoc (attr := simp)] lemma onLoc_locMap : g.onLoc ≫ x.locMap = y.locMap := by
  obtain ⟨U, ⟨t⟩⟩ := (EtSite X).inhabited x
  rw [← t.span_fac, ← Category.assoc, onLoc_span, Lift.span_fac]

def liftLoc : y.Lift x.locMap :=
  ⟨y.locPt.hom ≫ g.onLoc, by simp⟩

@[simp] lemma span_liftLoc : g.liftLoc.span = g.onLoc :=
  (g.liftLoc.eq_span _ g.onLoc_locMap rfl).symm

instance : StrictUniqueLift g.onLoc := by
  rw [← g.span_liftLoc]
  infer_instance


@[reassoc] lemma liftLoc_down_onLoc :
    g.liftLoc.down ≫ g.onLoc = g.liftLoc.up.locMap := by
  simpa only [span_liftLoc] using g.liftLoc.down_span

instance : Flat g.onLoc := by
  rw [← show inv g.liftLoc.down ≫ g.liftLoc.up.locMap = g.onLoc by
    rw [← liftLoc_down_onLoc, IsIso.inv_hom_id_assoc]]
  infer_instance

lemma hom_on (t : x.Lift U.hom) :
    (g.on t).hom = g.liftLoc.hom ≫ t.span := by
  change _ = (_ ≫ _) ≫ _
  rw [Category.assoc, onLoc_span, Lift.locPt_span]

def ofLift (s : y.Lift x.locMap) : (EtSite X).Gen x y where
  on t := s.post t.span t.span_fac
  nat i t := Lift.ext (show s.hom ≫ (t.res i).span = (s.hom ≫ t.span) ≫ i.left by
    rw [span_res, Category.assoc])

lemma ofLift_on (s : y.Lift x.locMap) (t : x.Lift U.hom) :
    (ofLift s).on t = s.post t.span t.span_fac := rfl

@[simp] lemma ofLift_liftLoc : ofLift g.liftLoc = g :=
  ext fun _ t => Lift.ext (g.hom_on t).symm

@[simp] lemma liftLoc_ofLift (s : y.Lift x.locMap) : (ofLift s).liftLoc = s := by
  refine Lift.ext (x.proj_ext fun i => ?_)
  rw [← span_proj]
  let t : x.Lift (x.stage i).hom := x.basis.pt i
  exact ((ofLift s).hom_on t).symm

@[simp] lemma onLoc_ofLift (s : y.Lift x.locMap) : (ofLift s).onLoc = s.span := by
  rw [← span_liftLoc, liftLoc_ofLift]

def liftLocEquiv (x y : X.GeomPt) : (EtSite X).Gen x y ≃ y.Lift x.locMap where
  toFun := liftLoc
  invFun := ofLift
  left_inv := ofLift_liftLoc
  right_inv := liftLoc_ofLift

lemma liftLoc_injective :
    Function.Injective (liftLoc (x := x) (y := y)) := (liftLocEquiv ..).injective

lemma onLoc_injective :
    Function.Injective (onLoc (x := x) (y := y)) :=
  fun _ _ e => liftLoc_injective (Lift.ext (congrArg (y.locPt.hom ≫ ·) e))

lemma nonempty_et (x y : X.GeomPt) :
    Nonempty ((EtSite X).Gen x y) ↔ y.center ⤳ x.center :=
  (liftLocEquiv x y).nonempty_congr.trans (x.nonempty_lift_locMap y)

include g in
lemma specializes_center : y.center ⤳ x.center := (nonempty_et x y).mp ⟨g⟩

def ofLoc (f : y.loc ⟶ x.loc) (e : f ≫ x.locMap = y.locMap) :
    (EtSite X).Gen x y :=
  ofLift ⟨y.locPt.hom ≫ f, by simp [e]⟩

@[simp] lemma onLoc_ofLoc (f : y.loc ⟶ x.loc) (e : f ≫ x.locMap = y.locMap) :
    (ofLoc f e).onLoc = f := by
  rw [ofLoc, onLoc_ofLift]
  exact (Lift.eq_span _ _ e rfl).symm

lemma eq_ofLift_iff (s : y.Lift x.locMap) :
    g = ofLift s ↔ g.liftLoc = s := by rw [← liftLoc_injective.eq_iff, liftLoc_ofLift]

@[simp] lemma id_onO (x : X.GeomPt) : (id (S := EtSite X) x).onO = RingHom.id _ :=
  RingHom.ext fun a => id_act (EtO X).sheets a

@[simp] lemma id_onLoc (x : X.GeomPt) : (id (S := EtSite X) x).onLoc = 𝟙 _ := by
  rw [onLoc, id_onO, Sp.map_id]

@[simp] lemma id_liftLoc (x : X.GeomPt) : (id (S := EtSite X) x).liftLoc = x.locLift :=
  Lift.ext (show _ ≫ _ = _ by rw [id_onLoc, Category.comp_id]; rfl)

lemma comp_onO (h : (EtSite X).Gen y z) (g : (EtSite X).Gen x y) :
    (h.comp g).onO = h.onO.comp g.onO :=
  RingHom.ext fun a => comp_act h g (EtO X).sheets a

lemma comp_onLoc (h : (EtSite X).Gen y z) (g : (EtSite X).Gen x y) :
    (h.comp g).onLoc = h.onLoc ≫ g.onLoc := by
  rw [onLoc, comp_onO, Sp.map_comp]; rfl

lemma push_onO (f : X ⟶ Y) :
    (y.mapO f).comp (g.push (EtSite.map f)).onO = g.onO.comp (x.mapO f) := by
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, onO_apply, push_act]
  exact (g.act_map (EtO.map f).good a).symm

@[reassoc] lemma push_onLoc (f : X ⟶ Y) :
    y.mapLoc f ≫ (g.push (EtSite.map f)).onLoc = g.onLoc ≫ x.mapLoc f := by
  rw [onLoc, onLoc, ← spMap_mapO, ← spMap_mapO, ← Sp.map_comp, push_onO, Sp.map_comp]

@[reassoc] lemma send_onLoc (f : X ⟶ Y) (x' y' : Y.GeomPt)
    (ex : x.push f = x') (ey : y.push f = y') :
    y.mapLocTo f y' ey ≫ (g.send (EtSite.map f) x' y' ex ey).onLoc =
      g.onLoc ≫ x.mapLocTo f x' ex := by
  subst x' y'; exact g.push_onLoc f

lemma push_eq_iff (f : X ⟶ Y) (h : (EtSite Y).Gen (x.push f) (y.push f)) :
    g.push (EtSite.map f) = h ↔
      y.mapLoc f ≫ h.onLoc = g.onLoc ≫ x.mapLoc f := by
  rw [← push_onLoc]
  constructor
  · rintro rfl; rfl
  · intro e
    refine liftLoc_injective (Lift.ext ?_)
    simpa [liftLoc] using congrArg (y.locPt.hom ≫ ·) e.symm

lemma send_eq_iff (f : X ⟶ Y) (x' y' : Y.GeomPt)
    (ex : x.push f = x') (ey : y.push f = y') (h : (EtSite Y).Gen x' y') :
    g.send (EtSite.map f) x' y' ex ey = h ↔
      y.mapLocTo f y' ey ≫ h.onLoc = g.onLoc ≫ x.mapLocTo f x' ex := by
  subst x' y'; exact g.push_eq_iff f h

lemma push_liftLoc (f : X ⟶ Y) :
    (g.push (EtSite.map f)).liftLoc.hom = g.liftLoc.hom ≫ x.mapLoc f := by
  simpa [liftLoc] using congrArg (y.locPt.hom ≫ ·) (g.push_onLoc f)

end OAI.NumberTheory.Transcendence.Site.Gen

namespace OAI.NumberTheory.Transcendence

variable {X Y Z T : Scheme.{0}} {x y z : X.GeomPt}

lemma lqf_unramified (f : X ⟶ Y) [LocallyOfFiniteType f] [FormallyUnramified f] :
    LocallyQuasiFinite f where
  quasiFinite_appLE {U} hU {V} hV e := by
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := LocallyOfFiniteType.finiteType_appLE f hU hV e
    have : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) :=
      FormallyUnramified.formallyUnramified_appLE f hU hV e
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

lemma eq_of_specializes_lqf (f : X ⟶ Y) [LocallyQuasiFinite f] {a b : X}
    (h : a ⤳ b) (e : f a = f b) : a = b := by
  have : DiscreteTopology (f ⁻¹' {f b}) := (f.isDiscrete_preimage_singleton (f b)).to_subtype
  have : (⟨a, e⟩ : f ⁻¹' {f b}) ⤳ ⟨b, rfl⟩ := (subtype_specializes_iff ..).mpr h
  exact congrArg Subtype.val this.eq

namespace OverPoint

lemma ext_proj (x : X.GeomPt) {a b : x.loc} (h : ∀ i, x.proj i a = x.proj i b) : a = b := by
  refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
  obtain ⟨i,s,rfl⟩ := x.exists_ofStage r
  change s ∈ (x.proj i a).asIdeal ↔ s ∈ (x.proj i b).asIdeal
  rw [h]

lemma eq_of_specializes_loc (x : X.GeomPt) {a b : x.loc}
    (h : a ⤳ b) (e : x.locMap a = x.locMap b) : a = b := by
  refine x.ext_proj fun i => ?_
  have := lqf_unramified (x.basis.map i)
  refine eq_of_specializes_lqf (x.basis.map i) (h.map (x.proj i).continuous) ?_
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, proj_map, e]

lemma locMap_center (x : X.GeomPt) (a : x.loc) :
    x.locMap a = x.center ↔ a = x.locPt.center :=
  ⟨fun h => x.eq_of_specializes_loc
    (by rw [center_locPt]; exact IsLocalRing.specializes_closedPoint _)
    (h.trans x.locLift.apply_center_up.symm), by
      rintro rfl; exact x.locLift.apply_center_up⟩

end OverPoint

namespace Site.Gen

open OverPoint

variable (g : (EtSite X).Gen x y)

lemma isIso_of_onLoc [CategoryTheory.IsIso g.onLoc] : g.IsIso := by
  let h := ofLoc (x := y) (y := x) (inv g.onLoc) (by rw [← g.onLoc_locMap,
    IsIso.inv_hom_id_assoc])
  refine g.isIso_of_inv h (onLoc_injective ?_) (onLoc_injective ?_) <;> simp [h, comp_onLoc]

lemma isIso_onLoc (e : x.center = y.center) : CategoryTheory.IsIso g.onLoc := by
  have ec : g.liftLoc.up.center = x.locPt.center :=
    (x.locMap_center _).mp (g.liftLoc.apply_center_up.trans e.symm)
  have := g.liftLoc.up.locMap_isIso (by rw [ec]; exact x.strict_loc)
  rw [← show inv g.liftLoc.down ≫ g.liftLoc.up.locMap = g.onLoc by
    rw [← liftLoc_down_onLoc, IsIso.inv_hom_id_assoc]]
  infer_instance

theorem isIso_iff_center : g.IsIso ↔ x.center = y.center := by
  constructor
  · intro hg
    exact (hg.inv.specializes_center.antisymm g.specializes_center).eq
  · intro e
    have := g.isIso_onLoc e
    exact g.isIso_of_onLoc

lemma bijective_onO (e : x.center = y.center) : Function.Bijective g.onO :=
  ((g.isIso_iff_center).mpr e).act_bijective (EtO X).sheets

section

variable {f : Y ⟶ X} [StrictUniqueLift f]

/-- The action on lifts extends to maps with the strict unique lifting property. -/
def actLift (t : x.Lift f) : y.Lift f :=
  g.liftLoc.post t.span t.span_fac

lemma on_eq {U : X.EtChart} (t : x.Lift U.hom) : g.on t = g.actLift t :=
  Lift.ext (g.hom_on t)

@[reassoc (attr := simp)]
lemma onLoc_span_actLift (t : x.Lift f) :
    g.onLoc ≫ t.span = (g.actLift t).span := by
  rw [actLift, Lift.span_post, span_liftLoc]

@[simp] lemma id_actLift (t : x.Lift f) : (id (S := EtSite X) x).actLift t = t :=
  (Lift.span_eq_span _).mp (by rw [← onLoc_span_actLift, id_onLoc, Category.id_comp])

lemma comp_actLift (h : (EtSite X).Gen y z) (g : (EtSite X).Gen x y) (t : x.Lift f) :
    (h.comp g).actLift t = h.actLift (g.actLift t) :=
  (Lift.span_eq_span _).mp (by rw [← onLoc_span_actLift, comp_onLoc,
    Category.assoc, onLoc_span_actLift, onLoc_span_actLift])

lemma actLift_post (t : x.Lift f) {k : Z ⟶ X} [StrictUniqueLift k]
    (i : Y ⟶ Z) (e : i ≫ k = f) :
    g.actLift (t.post i e) = (g.actLift t).post i e :=
  (Lift.span_eq_span _).mp (by rw [← onLoc_span_actLift, Lift.span_post,
    ← Category.assoc, onLoc_span_actLift, Lift.span_post])

lemma actLift_map {k : X ⟶ Z} {i : Y ⟶ T} {f' : T ⟶ Z} [StrictUniqueLift f']
    (w : CommSq i f f' k) (t : x.Lift f) :
    (g.push (EtSite.map k)).actLift (t.map w) = (g.actLift t).map w := by
  refine Lift.ext ?_
  rw [actLift, actLift, Lift.hom_post, Lift.hom_map, Lift.hom_post, push_liftLoc,
    Category.assoc, span_map, Category.assoc]

lemma specializes_actLift (t : x.Lift f) :
    (g.actLift t).up.center ⤳ t.up.center := by
  rw [actLift, Lift.up_post, center_push]
  have e : t.span x.locPt.center = t.up.center :=
    congrArg (· default) t.locPt_span
  rw [← e, center_locPt]
  exact (IsLocalRing.specializes_closedPoint _).map t.span.continuous

lemma specializes_on {U : X.EtChart} (t : x.Lift U.hom) :
    (g.on t).up.center ⤳ t.up.center := by rw [on_eq]; exact g.specializes_actLift _

lemma center_actLift (e : x.center = y.center) (t : x.Lift f) :
    (g.actLift t).up.center = t.up.center := by
  have hg := g.isIso_iff_center.mpr e
  have h := hg.inv.specializes_actLift (g.actLift t)
  rw [← comp_actLift, hg.inv_comp, id_actLift] at h
  exact ((g.specializes_actLift t).antisymm h).eq

@[simp] lemma actLift_locLift : g.actLift x.locLift = g.liftLoc :=
  (Lift.span_eq_span _).mp (by rw [← onLoc_span_actLift, span_locLift, Category.comp_id, span_liftLoc])

variable (t : x.Lift f) (u : y.Lift f)

lemma up_exists_iff :
    (∃ h : (EtSite Y).Gen t.up u.up,
      h.send (EtSite.map f) x y t.push_up u.push_up = g) ↔ g.actLift t = u := by
  simp_rw [send_eq_iff, ← Lift.span_eq_span (g.actLift t), ← onLoc_span_actLift]
  change (∃ h : (EtSite Y).Gen t.up u.up, u.down ≫ g.onLoc = h.onLoc ≫ t.down) ↔ _
  constructor
  · rintro ⟨h, he⟩
    rw [← cancel_epi u.down, ← Category.assoc, he, Category.assoc, Lift.down_span,
      Lift.down_span, onLoc_locMap]
  · intro he
    exact ⟨ofLoc (u.down ≫ g.onLoc ≫ inv t.down) (by
        rw [Category.assoc, Category.assoc, ← t.down_span, IsIso.inv_hom_id_assoc, he,
          Lift.down_span]), by rw [onLoc_ofLoc]; simp⟩

def up : (EtSite Y).Gen t.up (g.actLift t).up :=
  ((g.up_exists_iff t _).mpr rfl).choose

lemma up_send :
    (g.up t).send (EtSite.map f) x y t.push_up (g.actLift t).push_up = g :=
  ((g.up_exists_iff t _).mpr rfl).choose_spec

end

lemma push_injective (f : X ⟶ Y) [StrictUniqueLift f] :
    Function.Injective (fun h : (EtSite X).Gen x y => h.push (EtSite.map f)) := by
  intro g h e
  apply onLoc_injective
  dsimp only at e
  rw [← cancel_mono (x.mapLoc f), ← push_onLoc, ← push_onLoc, e]

lemma send_injective (f : X ⟶ Y) [StrictUniqueLift f] (x' y' : Y.GeomPt)
    (ex : x.push f = x') (ey : y.push f = y') :
    Function.Injective (fun h : (EtSite X).Gen x y =>
      h.send (EtSite.map f) x' y' ex ey) := by
  subst x' y'
  exact push_injective f

/-- Field extension induces a generization, in fact an isomorphism since
the centers agree. -/
def ofField (k : Sp y.Ω ⟶ Sp x.Ω) (e : k ≫ x.hom = y.hom) : (EtSite X).Gen x y :=
  ofLift ⟨k ≫ x.locPt.hom, by simp [e]⟩

lemma ofField_actLift {f : Y ⟶ X} [StrictUniqueLift f] (k : Sp y.Ω ⟶ Sp x.Ω)
    (e : k ≫ x.hom = y.hom) (t : x.Lift f) :
    ((ofField k e).actLift t).hom = k ≫ t.hom := by
  simp [actLift, ofField]

lemma ofField_on {U : X.EtChart} (k : Sp y.Ω ⟶ Sp x.Ω)
    (e : k ≫ x.hom = y.hom) (t : x.Lift U.hom) :
    ((ofField k e).on t).hom = k ≫ t.hom := by rw [on_eq, ofField_actLift]

lemma ofField_isIso (k : Sp y.Ω ⟶ Sp x.Ω)
    (e : k ≫ x.hom = y.hom) : (ofField k e).IsIso :=
  (isIso_iff_center _).mpr (by simpa using congrArg (· default) e)

lemma ofField_push (k : Sp y.Ω ⟶ Sp x.Ω)
    (e : k ≫ x.hom = y.hom) (f : X ⟶ Y) :
    (ofField k e).push (EtSite.map f) =
      ofField (x := x.push f) (y := y.push f) k (by simp only [← Category.assoc, e]) := by
  refine liftLoc_injective (Lift.ext ?_)
  simp [push_liftLoc, ofField]

@[simp] lemma ofField_id (x : X.GeomPt) :
    ofField (x := x) (y := x) (𝟙 _) (Category.id_comp _) = .id _ := by
  ext
  simp [ofField_on]

lemma ofField_comp (k : Sp z.Ω ⟶ Sp y.Ω) (l : Sp y.Ω ⟶ Sp x.Ω)
    (e : k ≫ y.hom = z.hom) (d : l ≫ x.hom = y.hom) :
    ofField (x := x) (y := z) (k ≫ l) (by simp [d,e]) =
      (ofField k e).comp (ofField l d) := by
  ext; simp [ofField_on]

lemma ofField_onO (σ : x.Ω →+* y.Ω)
    (e : Sp.map σ ≫ x.hom = y.hom) (a : x.O) :
    y.val ((ofField (Sp.map σ) e).onO a) = σ (x.val a) := by
  have h : y.val.comp ((ofField (Sp.map σ) e).onO) = σ.comp x.val := by
    apply spMap_inj
    rw [Sp.map_comp, Sp.map_comp]
    change (ofField (Sp.map σ) e).liftLoc.hom = _
    rw [ofField, liftLoc_ofLift]; rfl
  exact DFunLike.congr_fun h a

/-- Every point lies under a unique generization off a strict center. -/
lemma unique_of_strict (e : IsStrictCenter x.center) :
    ∃! _g : (EtSite X).Gen x y, True := by
  have := x.locMap_isIso e
  exact ⟨ofLoc (y.locMap ≫ inv x.locMap) (by simp), trivial, fun _ _ =>
    liftLoc_injective (Subsingleton.elim ..)⟩

def strict (x y : X.GeomPt) (e : IsStrictCenter x.center) : (EtSite X).Gen x y :=
  (unique_of_strict e).exists.choose

lemma subsingleton_of_strict (e : IsStrictCenter x.center) : Subsingleton ((EtSite X).Gen x y) :=
  ⟨fun _ _ => (unique_of_strict e).unique trivial trivial⟩

end Site.Gen

namespace EtSite

open OverPoint Site

variable {A : X.GeomPt → Type*} (a : Sheets (S := EtSite X) A)

lemma eval_bijective_of_strict (e : IsStrictCenter x.center) :
    Function.Bijective (fun s : a.Sections => s x ()) := by
  constructor
  · intro s t h
    ext z
    exact ((Gen.strict x z e).act_global s.isGlobal).symm.trans
      ((congrArg _ h).trans ((Gen.strict x z e).act_global t.isGlobal))
  · intro v
    obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good v
    obtain ⟨l, w, k⟩ := StrictUniqueLift.exists_lift U.hom x.hom e (𝟙 _) t.hom (by simp)
    let u (z : X.GeomPt) : z.Lift U.hom := ⟨z.hom ≫ l, by simp [w]⟩
    refine ⟨a.mkGlobal (fun z => s z (u z)) (fun V => ?_), ?_⟩
    · exact hs.map ((chart_global_iff u).mpr ⟨l, w, fun _ => rfl⟩ V)
    · exact congrArg (s x) (Lift.ext k)

lemma global_strict (e : IsStrictCenter x.center) (v : A x) :
    a.Global (fun z => (Gen.strict x z e).act a v) := by
  obtain ⟨s, rfl⟩ := (eval_bijective_of_strict a e).surjective v
  exact fun U => (s.isGlobal U).congr fun z _ => ((Gen.strict x z e).act_global s.isGlobal).symm

def strictEquiv (e : IsStrictCenter x.center) : a.Sections ≃ A x :=
  Equiv.ofBijective _ (eval_bijective_of_strict a e)

lemma global_loc (v : A x) :
    ((map x.locMap).pullSheets a).Global
      (fun y => (Gen.ofLift (y.taut x.locMap)).act a v) := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good v
  intro V
  refine ((map x.locMap).pull_good (OverSite.triangle_global t.span t.span_fac V) hs).congr
    (fun y _ => ?_)
  exact ((Gen.ofLift (y.taut x.locMap)).act_good hs t).symm

def locSection (x : X.GeomPt) (v : A x) : ((map x.locMap).pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (global_loc a v)

lemma locSection_apply (v : A x) (y : x.loc.GeomPt) :
    locSection a x v y () = (Gen.ofLift (y.taut x.locMap)).act a v := rfl

lemma gen_locPt (x : X.GeomPt) :
    Gen.ofLift (x.locPt.taut x.locMap) =
      Gen.ofEq (S := EtSite X) x.push_locPt.symm := by
  refine Gen.liftLoc_injective ?_
  rw [Gen.liftLoc_ofLift]
  apply Lift.up_injective
  exact (show ∀ y (_e : x = y), (Gen.ofEq (S := EtSite X) _e).liftLoc.up = x.locPt by
    rintro _ rfl; rw [Gen.ofEq_rfl, Gen.id_liftLoc]; rfl) _ x.push_locPt.symm |>.symm

lemma locSection_locPt (v : A x) :
    locSection a x v x.locPt () = cast (congrArg A x.push_locPt.symm) v := by
  rw [locSection_apply, gen_locPt, Gen.ofEq_act]
  exact (show ∀ y (h : x = y), (h ▸ v : A y) = cast (congrArg A h) v by
    rintro _ rfl; rfl) _ x.push_locPt.symm

lemma locSection_bijective (x : X.GeomPt) : Function.Bijective (locSection a x) := by
  let e := eval_bijective_of_strict ((map x.locMap).pullSheets a) x.strict_loc
  refine (Function.Bijective.of_comp_iff' e _).mp ?_
  simp only [Function.comp_def, locSection_locPt]
  exact (Equiv.cast _).bijective

end EtSite
end OAI.NumberTheory.Transcendence
