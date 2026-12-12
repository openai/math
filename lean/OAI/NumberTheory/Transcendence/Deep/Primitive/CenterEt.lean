module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.GoodPoints
public import OAI.NumberTheory.Transcendence.Deep.Et.Zar
public import OAI.NumberTheory.Transcendence.Deep.Et.Gen
import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-!
# Étale centers

On a site ringed by strictly henselian local rings, a regular center gives
a geometric map to the étale site. This is the familiar classifying property;
we spell it out for our point-based conventions.

It is strictly natural both ways:

* pushing centers along a scheme morphism;
* changing site, pulling back the ring and center unchanged on stalks.

When instead the ring maps into another ring (and the center pushes forward),
we obtain a transformation of geometric maps. On points this is a generization.

We also supply the local morphism of ring sheaves and compatibility with
forgetting to the Zariski site.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}
variable {A B : Type} [CommRing A] [CommRing B]

namespace OAI.NumberTheory.Transcendence

def etResiduePoint (A : Type) [CommRing A] [IsLocalRing A] : (Sp A).GeomPt :=
  .of (Sp.map ((algebraMap (ResidueField A) (AlgebraicClosure (ResidueField A))).comp (residue A)))

lemma center_etResiduePoint (A : Type) [CommRing A] [IsLocalRing A] :
    (etResiduePoint A).center = closedPoint A :=
  spMap_field_closed _ _

lemma strict_etResiduePoint (A : Type) [CommRing A] [StrictHenselian A] :
    IsStrictCenter ((etResiduePoint A).hom default) :=
  show IsStrictCenter (etResiduePoint A).center from
    (center_etResiduePoint A).symm ▸ isStrictCenter_closedPoint A

end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.pt

section Point
variable [IsLocalRing A]

/-- Geometric point associated to a local point: reduce to the residue field and
pass to the algebraic closure. -/
def etPoint (x : X.pt A) : X.GeomPt :=
  (etResiduePoint A).push x.hom

@[simp] lemma center_etPoint (x : X.pt A) : x.etPoint.center = x.support := by
  rw [etPoint, OverPoint.center_push, center_etResiduePoint]; rfl

lemma etPoint_pt (f : X ⟶ Y) (x : X.pt A) : (f.pt x).etPoint = x.etPoint.push f :=
  OverPoint.push_comp ..

end Point

variable [StrictHenselian A] [StrictHenselian B]
variable {f : Y ⟶ X} [StrictUniqueLift f]

open OverPoint

lemma eq_of_etPoint (y y' : Y.pt A) (he : y.etPoint = y'.etPoint)
    (hc : f.pt y = f.pt y') : y = y' :=
  pt.ext (StrictUniqueLift.ext f _ (strict_etResiduePoint A) (congrArg hom hc)
    ((push_eq_iff ..).mp he))

lemma exists_etLift (x : X.pt A) (t : x.etPoint.Lift f) :
    ∃ y : Y.pt A, f.pt y = x ∧ y.etPoint = t.up := by
  obtain ⟨y, h, e⟩ := StrictUniqueLift.exists_lift f _ (strict_etResiduePoint A)
    x.hom t.hom t.fac
  exact ⟨⟨y⟩, pt.ext h, congrArg (OverPoint.mk (etResiduePoint A).idx) e⟩

/-- Lift of the scheme point corresponding to a lift of the geometric point. -/
def etLift (x : X.pt A) (t : x.etPoint.Lift f) : Y.pt A :=
  (x.exists_etLift t).choose

lemma pt_etLift (x : X.pt A) (t : x.etPoint.Lift f) :
    f.pt (x.etLift t) = x :=
  (x.exists_etLift t).choose_spec.1

lemma etPoint_etLift (x : X.pt A) (t : x.etPoint.Lift f) :
    (x.etLift t).etPoint = t.up :=
  (x.exists_etLift t).choose_spec.2

lemma etLift_eq (x : X.pt A) (t : x.etPoint.Lift f)
    {y : Y.pt A} (h : f.pt y = x) (e : y.etPoint = t.up) : x.etLift t = y :=
  eq_of_etPoint _ _ ((x.etPoint_etLift t).trans e.symm) ((x.pt_etLift t).trans h.symm)

lemma etLift_injective (x : X.pt A) :
    Function.Injective (x.etLift (f := f)) := by
  intro t t' h
  apply Lift.up_injective
  rw [← etPoint_etLift, ← etPoint_etLift, h]

lemma etLift_surjective (x : X.pt A) (y : Y.pt A) (h : f.pt y = x) :
    ∃ t : x.etPoint.Lift f, x.etLift t = y := by
  have e : y.etPoint.push f = x.etPoint := by rw [← etPoint_pt, h]
  exact ⟨e ▸ y.etPoint.taut f, x.etLift_eq _ h (Lift.cast_up e (y.etPoint.taut f)).symm⟩

lemma etLift_map {W : Scheme} {g : W ⟶ Z} [StrictUniqueLift g] {a : Y ⟶ W} {b : X ⟶ Z}
    (sq : CommSq a f g b) {x : X.pt A} {z : Z.pt A} (h : b.pt x = z)
    (e : x.etPoint.push b = z.etPoint) (t : x.etPoint.Lift f) :
    z.etLift (e ▸ t.map sq) = a.pt (x.etLift t) := by
  apply etLift_eq
  · rw [← pt_comp, sq.w, pt_comp, pt_etLift, h]
  · rw [Lift.cast_up, etPoint_pt, etPoint_etLift, Lift.up_map]

lemma etLift_res (x : X.pt A) {U V : X.EtChart} (i : U ⟶ V) (t : x.etPoint.Lift U.hom) :
    x.etLift (t.res i) = i.left.pt (x.etLift t) := by
  apply etLift_eq
  · rw [← pt_comp, i.w, pt_etLift]
  · erw [etPoint_pt, etPoint_etLift, Lift.res_up]

/-! ### Generizations -/

variable (x : X.pt A) (x' : X.pt B) (i : A →+* B)

lemma exists_etGen_on (t : x.etPoint.Lift f) :
    x.map i = x' → ∃ t' : x'.etPoint.Lift f, x'.etLift t' = (x.etLift t).map i :=
  fun h => x'.etLift_surjective _ (by rw [pt_map, pt_etLift, h])

/-- A map of strictly local points induces a generization between étale points,
by lifting to the local rings. -/
def etGen (h : x.map i = x') : (EtSite X).Gen x.etPoint x'.etPoint where
  on t := (exists_etGen_on x x' i t h).choose
  nat j t := by
    apply etLift_injective
    erw [OverSite.site_map, OverSite.site_map]
    refine (exists_etGen_on x x' i (t.res j) h).choose_spec.trans ?_
    rw [etLift_res x', (exists_etGen_on x x' i t h).choose_spec, etLift_res, pt_map]

lemma etLift_etGen (h : x.map i = x') {U : X.EtChart} (t : x.etPoint.Lift U.hom) :
    x'.etLift ((x.etGen x' i h).on (U := U) t) = (x.etLift t).map i :=
  (exists_etGen_on x x' i t h).choose_spec

private lemma cast_on {S : Site} {x y x' y' : S.pt} (g : S.Gen x y)
    (ex : x = x') (ey : y = y') {U : S.Obj} (t : S.ptOver U x) :
    (g.cast ex ey).on (ex ▸ t) = ey ▸ g.on t := by
  subst x' y'; rfl

private lemma cast_surj {S : Site} {x x' : S.pt} (ex : x = x') {U : S.Obj}
    (t : S.ptOver U x') : ∃ s : S.ptOver U x, (ex ▸ s : S.ptOver U x') = t := by
  subst x'; exact ⟨t, rfl⟩

lemma etGen_send (h : x.map i = x') (b : X ⟶ Z) (z : Z.pt A) (z' : Z.pt B)
    (hz : z.map i = z') (hx : b.pt x = z) (hx' : b.pt x' = z')
    (e : x.etPoint.push b = z.etPoint) (e' : x'.etPoint.push b = z'.etPoint) :
    (x.etGen x' i h).send (EtSite.map b) _ _ e e' = z.etGen z' i hz := by
  refine Site.Gen.ext fun U t => ?_
  obtain ⟨s, rfl⟩ := cast_surj e t
  obtain ⟨u, rfl⟩ := (Lift.map_bijective (U.isPullback b)).surjective s
  apply etLift_injective
  rw [etLift_etGen, etLift_map _ hx, Site.Gen.send, cast_on, Site.Gen.push_on]
  rw [(x.etGen x' i h).act_good (OverSite.square_good (U.isPullback b).toCommSq) u,
    etLift_map _ hx', etLift_etGen, pt_map]

end AlgebraicGeometry.Scheme.pt

namespace OAI.NumberTheory.Transcendence.RegularCenter

variable {S : Site} {R : RingSh S} [∀ p, StrictHenselian (R p)] {c : ∀ p, X.pt (R p)}
variable (hc : RegularCenter R c)

/-- The étale site map. -/
@[implicit_reducible]
def et : Geom S (EtSite X) where
  pt p := (c p).etPoint
  over U := hc.liftSheets U.hom (fun p => (c p).etLift)
    (fun p => (c p).pt_etLift)
    (fun p => (c p).etLift_injective)
    (fun p => (c p).etLift_surjective)
  map i _ s hs := by
    change R.GoodPoints (fun p t => (c p).etLift (s p t)) at hs
    exact (hs.post i.left).congr fun p _ => ((c p).etLift_res i _).symm

lemma et_pt (p : S.pt) : hc.et p = (c p).etPoint := rfl

lemma et_center (p : S.pt) : (hc.et p).center = (c p).support :=
  (c p).center_etPoint

lemma et_over_good {U : X.EtChart} {V : S.Obj}
    (s : S.Fam (fun p => (hc.et p).Lift U.hom) V) :
    (hc.et.over U).Good s ↔ R.GoodPoints (fun p t => (c p).etLift (s p t)) :=
  Iff.rfl

open Scheme.pt

lemma et_post (f : X ⟶ Y) :
    (EtSite.map f).comp hc.et = (hc.post f).et := by
  refine Geom.ext (fun p => (etPoint_pt f (c p)).symm) fun U => ?_
  let w := U.isPullback f
  let hw := hc.et.pullSec (OverSite.square _ w.toCommSq)
  refine Sheets.Map.of_surjective hw.map
    (fun p => (OverPoint.Lift.map_bijective w).surjective) ?_
  intro V s hs
  exact (((hc.et_over_good s).mp hs).post (U.fst f)).congr fun p _ =>
    (etLift_map w.toCommSq rfl (etPoint_pt f (c p)).symm _).symm

section Pull
variable {T : Site} (g : Geom T S)

local instance isLocalRingPullStalk (p : T.pt) : IsLocalRing ((g.pullRing R).stalk p) :=
  inferInstanceAs (IsLocalRing (R.stalk (g p)))

local instance strictHenselianPullStalk :
    ∀ p : T.pt, StrictHenselian ((g.pullRing R).stalk p) :=
  fun p => inferInstanceAs (StrictHenselian (R.stalk (g p)))

include hc in
lemma pulled :
    RegularCenter (g.pullRing R) (fun p => c (g p)) := by
  refine of_goodPoints fun U => .locality fun p u => ?_
  obtain ⟨V, ⟨v⟩⟩ := S.inhabited (g p)
  obtain ⟨W, w, j, e, t, ht, -⟩ := (g.over V).exists_good_over u v
  exact ⟨W, w, j, e, (hc.goodPoints V).pull ht⟩

lemma et_pull :
    hc.et.comp g = (hc.pulled g).et := by
  refine Geom.ext (fun p => rfl) fun U => g.from_pull ?_
  intro V s W t ht
  exact ((hc.et_over_good s).mp s.good).pull ht

end Pull

variable {R' : RingSh S} [∀ p, StrictHenselian (R' p)]
  {c' : ∀ p, X.pt (R' p)} (hc' : RegularCenter R' c')

lemma et_congr (e : R = R') (e' : ∀ p, HEq (c p) (c' p)) :
    hc.et = hc'.et := by
  subst R'
  obtain rfl : c = c' := funext fun p => eq_of_heq (e' p)
  rfl

/-- The transformation induced by a map of center rings. -/
def etTrans (i : R.Hom R') (h : ∀ p, (c p).map (i p) = c' p) :
    hc.et.Trans hc'.et where
  app p := etGen _ _ _ (h p)
  good U _ s hs :=
    (hc'.et_over_good _).mpr ((((hc.et_over_good s).mp hs).map i).congr fun p _ =>
      (etLift_etGen _ _ _ (h p) (U := U) _).symm)

lemma etTrans_app (i : R.Hom R') (h : ∀ p, (c p).map (i p) = c' p) (p : S.pt) :
    (hc.etTrans hc' i h).app p = etGen _ _ _ (h p) := rfl

end OAI.NumberTheory.Transcendence.RegularCenter

/-! ### Ring homomorphism -/

namespace AlgebraicGeometry.Scheme.pt

open OverPoint

variable [StrictHenselian A] [StrictHenselian B]
variable (x : X.pt A)

/-- Evaluation from the strict localization. -/
def etEval : x.etPoint.O →+* A :=
  (x.etLift x.etPoint.locLift).toRingHom

lemma pt_etEval : Sp.pt x.etEval = x.etLift x.etPoint.locLift :=
  Sp.pt_toRingHom _

lemma locPoint_etEval : x.etPoint.locPoint.map x.etEval = x := by
  rw [← pt_hom, pt_etEval]
  exact x.pt_etLift x.etPoint.locLift

lemma etPoint_etEval : (Sp.pt x.etEval).etPoint = x.etPoint.locPt := by
  rw [pt_etEval, etPoint_etLift]; rfl

instance : IsLocalHom x.etEval := by
  apply (isLocalHom_iff_comap_closedPoint _).mpr
  change (Sp.pt x.etEval).support = closedPoint x.etPoint.O
  rw [← center_etPoint, etPoint_etEval, center_locPt]

lemma etEval_ofOs (a : X.Os x.etPoint.center) :
    x.etEval (x.etPoint.ofOs a) = x.evalOs' _ x.center_etPoint.symm a := by
  have h : x.etEval.comp x.etPoint.ofOs = x.evalOs' _ x.center_etPoint.symm := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_ofOs, locPoint_etEval, ptOs_map_evalOs']
  exact DFunLike.congr_fun h a

lemma etEval_zar (s : X.Raw) :
    x.etEval ((EtO.zar X).rawMap s x.etPoint) = x.eval s := by
  rw [eval_def' _ _ x.center_etPoint.symm, ← etEval_ofOs]
  rfl

lemma etEval_germ (s : Γ(X, ⊤)) : x.etEval (x.etPoint.germ s) = x.evalΓ s := by
  rw [OverPoint.germ, ← evalΓ_map, locPoint_etEval]

section Lift
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.etPoint.Lift f)

lemma etLift_via_span : x.etLift t = t.spanPt.map x.etEval := by
  apply etLift_eq
  · rw [pt_map, Lift.pt_spanPt, locPoint_etEval]
  · rw [← pt_hom, etPoint_pt, etPoint_etEval]
    exact congrArg (OverPoint.mk x.etPoint.idx) t.locPt_span

lemma etEval_lift_germ (s : Γ(Y, ⊤)) :
    x.etEval (t.germ s) = (x.etLift t).evalΓ s := by
  rw [etLift_via_span, evalΓ_map]; rfl

end Lift

section Push
variable (f : X ⟶ Y) (y : Y.pt A) (h : f.pt x = y) (e : x.etPoint.push f = y.etPoint)

include h in
lemma etEval_mapLocTo :
    (x.etPoint.mapLocTo f _ e).pt (Sp.pt x.etEval) = Sp.pt y.etEval := by
  symm
  rw [pt_etEval y]
  apply etLift_eq
  · rw [← pt_comp, mapLocTo_locMap, pt_comp, pt_etEval, pt_etLift, h]
  · rw [etPoint_pt, etPoint_etEval, push_mapLocTo]; rfl

private lemma mapLocTo_aux (u : X.GeomPt) (v : Y.GeomPt) (ev : u.push f = v)
    (s : (EtO Y).Raw) :
    (EtO.map f).rawMap s u = Sp.pre (u.mapLocTo f v ev) (s v) := by
  subst v
  rfl

include h in
lemma etEval_map (s : (EtO Y).Raw) :
    x.etEval ((EtO.map f).rawMap s x.etPoint) = y.etEval (s y.etPoint) := by
  have e : x.etPoint.push f = y.etPoint := by rw [← etPoint_pt, h]
  rw [mapLocTo_aux f _ _ e s]
  apply DFunLike.congr_fun (F := y.etPoint.O →+* A)
    (f := x.etEval.comp (Sp.pre (x.etPoint.mapLocTo f _ e))) _ (s y.etPoint)
  apply spMap_inj
  rw [Sp.map_comp, Sp.map_pre]
  exact congrArg hom (x.etEval_mapLocTo f y h e)
end Push

lemma etEval_gen (x' : X.pt B) (i : A →+* B) (h : x.map i = x') (a : x.etPoint.O) :
    x'.etEval ((x.etGen x' i h).actRing (EtO X) a) = i (x.etEval a) := by
  obtain ⟨U, t, s, rfl⟩ := Lift.exists_germ a
  rw [Site.Gen.actRing_apply, (x.etGen x' i h).act_good (EtO.germ_good U s) t,
    etEval_lift_germ, etEval_lift_germ, etLift_etGen, evalΓ_map]

end AlgebraicGeometry.Scheme.pt

namespace OAI.NumberTheory.Transcendence

open Scheme.pt
variable {S : Site} {R : RingSh S}

lemma RingSh.GoodPoints.evalΓ {U : S.Obj} {x : S.Fam (fun p => X.pt (R p)) U}
    (h : R.GoodPoints x) (s : Γ(X, ⊤)) :
    R.sheets.Good (fun p t => (x p t).evalΓ s) := by
  simp_rw [← toRingHom_pt_toSpecΓ]
  exact (h.post X.toSpecΓ).sp s

namespace RegularCenter

variable [∀ p, StrictHenselian (R p)] {c : ∀ p, X.pt (R p)}
variable (hc : RegularCenter R c)

lemma zar_et : (EtSite.zar X).comp hc.et = hc.geom :=
  TopSite.geom_ext hc.et_center

/-- Map on étale structure sheaves. -/
def etRing : RingSh.Map hc.et (EtO X) R where
  stalk p := (c p).etEval
  good := hc.et.from_pull (by
    intro U s V t ht
    obtain ⟨r, rfl⟩ := (EtO.secEquiv U).surjective s
    exact (((hc.et_over_good t).mp ht).evalΓ r).congr fun p z =>
      ((c p).etEval_lift_germ (t p z) r).symm)

lemma etRing_stalk (p : S.pt) : hc.etRing p = (c p).etEval := rfl

instance (p : S.pt) : IsLocalHom (hc.etRing p) := by
  change IsLocalHom (c p).etEval
  infer_instance

lemma etRing_sec {U : X.EtChart} {V : S.Obj} (t : (hc.et.over U).Sec V)
    (r : Γ(U.left, ⊤)) (p : S.pt) (z : S.ptOver V p) :
    hc.etRing.sec t (EtO.secEquiv U r) p z = ((c p).etLift (t p z)).evalΓ r :=
  (c p).etEval_lift_germ (t p z) r

lemma etRing_sections (r : Γ(X, ⊤)) (p : S.pt) :
    hc.etRing.sections (EtO.globalEquiv X r) p () = (c p).evalΓ r :=
  (c p).etEval_germ r

lemma etRing_zar (s : X.Raw) :
    hc.etRing.rawMap ((EtO.zar X).rawMap s) = hc.ringMap.rawMap s :=
  funext fun p => (c p).etEval_zar s

lemma etRing_post (f : X ⟶ Y) (s : (EtO Y).Raw) :
    hc.etRing.rawMap ((EtO.map f).rawMap s) = (hc.post f).etRing.rawMap s :=
  funext fun p => (c p).etEval_map f _ rfl s

lemma etRing_trans {R' : RingSh S} [∀ p, StrictHenselian (R' p)] {c' : ∀ p, X.pt (R' p)}
    (hc' : RegularCenter R' c') (i : R.Hom R') (h : ∀ p, (c p).map (i p) = c' p)
    (p : S.pt) (a : (EtO X) (hc.et p)) :
    hc'.etRing p (((hc.etTrans hc' i h).app p).actRing (EtO X) a) = i p (hc.etRing p a) :=
  (c p).etEval_gen _ _ (h p) a

end RegularCenter
end OAI.NumberTheory.Transcendence
