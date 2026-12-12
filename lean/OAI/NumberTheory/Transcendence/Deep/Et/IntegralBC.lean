module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import OAI.NumberTheory.Transcendence.Deep.Et.TuftGlobal

/-!
# Direct image for integral maps

* Base change. Using strict localization it is enough to pass from
  there to an algebraically closed point. Both sources are tufts, and
  closed points correspond bijectively under the base change, so apply
  `CxSh.tuft_pull`.
* Higher acyclicity. After base change this is exactness over tufts.
* If a geometric fiber is finite, its evaluations identify the stalk of
  direct image with the product over lifts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence

public theorem StrictIntegral.assemblyStep : StrictIntegral where
  domain {R _} := Hensel.strict_of_domain R

namespace IntegralProof

universe u v
variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {i : Y' ⟶ Y}
    {j : X' ⟶ X} {g : X' ⟶ Y'}

open EtSite (map cart)
open OverPoint

lemma bijOn (sq : IsPullback j g f i) [IsIntegralHom f] {y : Y'.GeomPt}
    (h : IsStrictCenter y.center) (h' : IsStrictCenter (y.push i).center) :
    Set.BijOn j (closedPoints X') (closedPoints X) := by
  have : IsIntegralHom g :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq inferInstance
  let e := Lift.equiv y sq
  rw [← (h.bijOn g).image_eq, ← Set.bijOn_comp_iff (h.bijOn g).injOn]
  exact (h'.bijOn f).comp (Set.bijOn_univ.mpr e.bijective)

lemma center (sq : IsPullback j g f i) [IsIntegralHom f] {y : Y'.GeomPt}
    (h : IsStrictCenter y.center) (h' : IsStrictCenter (y.push i).center)
    (A : CxSh (EtSite X)) (n : ℤ) :
    Bijective (((Geom.pushBcArrow (cart sq) A).app y).f n) := by
  have : IsIntegralHom g :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq inferInstance
  have := IsTuft.of_integral f h'
  have := IsTuft.of_integral g h
  let B := (map j).pullCx A
  let u := (map j).pullCxArrow A
  apply Function.Bijective.of_comp_iff _
    ((map f).pushToStalk_bijective A h'.etCenter n) |>.mp
  change Bijective ((((u.push _ _ _ (cart sq)).app y).comp
    ((map f).pushToStalk A (map i y))).f n)
  rw [u.pushToStalk]
  exact ((map g).pushToStalk_bijective B h.etCenter n).comp (CxSh.tuft_pull j (bijOn sq h h'))

lemma paste_iff {X'' Y'' : Scheme.{0}} {k : X'' ⟶ X'} {l : Y'' ⟶ Y'} {h : X'' ⟶ Y''}
    (s : IsPullback j g f i) (t : IsPullback k h g l)
    (A : CxSh (EtSite X)) :
    Geom.PushBaseChange (cart (t.paste_horiz s)) A ↔
      Geom.PushBaseChange (Geom.BaseChange.paste_horiz (cart s) (cart t)) A := by
  apply iff_of_eq; congr! 1 <;> exact EtSite.map_comp _ _

lemma field [EtLocalBC.{u}] {y : Y.GeomPt} {g : X' ⟶ Sp y.Ω}
    (sq : IsPullback j g f y.hom) [IsIntegralHom f]
    (A : CxSh.{_,u} (EtSite X)) :
    Geom.PushBaseChange (cart sq) A := by
  have s := IsPullback.of_hasPullback f y.locMap
  obtain ⟨k, hk, hk'⟩ := s.exists_lift j (g ≫ y.locPt.hom)
    (by rw [sq.w, Category.assoc, y.locPt_locMap])
  have t := IsPullback.of_right (by rw [hk, y.locPt_locMap]; exact sq) hk' s
  have hx : Geom.PushBaseChange (cart (t.paste_horiz s)) A := by
    rw [paste_iff s t]
    refine (EtLocalBC.push_bc s A).horiz (h' := cart t) ?_
    intro p n
    have hc : IsStrictCenter (p.push y.locPt.hom).center := by
      rw [center_push, hom_apply]
      exact y.strict_loc
    exact center t (isStrictCenter_field _) hc _ _
  convert hx using 1
  · rw [hk]
  · rw [y.locPt_locMap]

abbrev src (y : Y.GeomPt) : (Sp y.Ω).GeomPt := ⟨y.idx, 𝟙 _⟩

lemma src_push (y : Y.GeomPt) : map y.hom (src y) = y :=
  congrArg (OverPoint.mk _) (Category.id_comp y.hom)

lemma push_bc [EtLocalBC.{u}] (sq : IsPullback j g f i) [IsIntegralHom f]
    (A : CxSh.{_,u} (EtSite X)) :
    Geom.PushBaseChange (cart sq) A := by
  intro y
  have : IsIntegralHom g :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq inferInstance
  have t := IsPullback.of_hasPullback g y.hom
  rw [← src_push y]
  exact (field t _).at_horiz (h := cart sq)
    ((paste_iff sq t A).mp (field (y := y.push i) (t.paste_horiz sq) A)) _

lemma push_qiso [EtLocalBC.{u}] [EtLocalBC.{v}] [IsIntegralHom f]
    {A : CxSh.{_,u} (EtSite X)} {B : CxSh.{_,v} (EtSite X)}
    {c : A.Hom B} (h : c.Qiso) :
    (c.push (map f)).Qiso := by
  intro y
  rw [← src_push y]
  have sq := IsPullback.of_hasPullback f y.hom
  let g := map (pullback.snd f y.hom)
  let j := map (pullback.fst f y.hom)
  let d := j.pullCxHom c
  let z := src y
  have hz := isStrictCenter_field z.center
  have := IsTuft.of_integral (pullback.snd f y.hom) hz
  have q : ((d.push g).app z).Qiso := by
    apply (g.pushToStalk_qiso _ hz.etCenter).cancel_right
    rw [d.pushToStalk]
    exact (g.pushToStalk_qiso _ hz.etCenter).comp (CxSh.tuft_qiso (u := d) (fun p => h (j p)))
  apply (Cx.Hom.qiso_of_bijective _ (field sq B z)).cancel_left
  change (((Geom.pushBcArrow (cart sq) B).comp (c.push (map f)).arrow).app z).Qiso
  rw [← Geom.pushBcArrow_naturality]
  exact q.comp (Cx.Hom.qiso_of_bijective _ (field sq A z))

open EtSite (pushEval)

public lemma pushEval_pushToStalk (A : CxSh (EtSite X)) {y : Y.GeomPt} (t : y.Lift f) :
    (pushEval A t).comp ((map f).pushToStalk A y) = A.globalEval t.up := by
  induction y, t using Lift.induction
  exact (map f).counit_pushToStalk A _

public lemma pushEval_bc (sq : IsPullback j g f i)
    (A : CxSh (EtSite X)) {y : Y'.GeomPt} (t : y.Lift g) :
    (pushEval ((map j).pullCx A) t).comp ((Geom.pushBcArrow (cart sq) A).app y) =
      pushEval A (Lift.equiv y sq t) := by
  let v := Geom.pushBcArrow (cart sq) A
  let u := (map j).pullCxArrow A
  let c := (map f).counitCx A
  let d := (map g).counitCx ((map j).pullCx A)
  have he : d.comp v = u.comp c := u.counit_push (cart sq)
  have te : c.base (u.base t.up) = v.base y := (Lift.equiv y sq t).push_up
  exact (CxSh.Arrow.appAt_comp v d rfl t.push_up).symm.trans
    ((CxSh.Arrow.congr_appAt he).trans (CxSh.Arrow.appAt_comp c u te rfl))

def Evaluates (f : X ⟶ Y) (A : CxSh (EtSite X)) (y : Y.GeomPt) (n : ℤ) :=
  Bijective (fun v (t : y.Lift f) => (pushEval A t).f n v)

lemma strict_evaluates [IsIntegralHom f] (A : CxSh (EtSite X)) {y : Y.GeomPt}
    (h : IsStrictCenter y.center) [Finite (y.Lift f)] (n : ℤ) :
    Evaluates f A y n := by
  have := IsTuft.of_integral f h
  apply Function.Bijective.of_comp_iff _ ((map f).pushToStalk_bijective A h.etCenter n) |>.mp
  convert CxSh.tuft_finite (A := A) (i := n) Lift.up (h.bijOn f) using 1
  funext v t; exact Cx.Hom.congr_f (pushEval_pushToStalk A t) v

lemma evaluates_aux [EtLocalBC.{u}] [IsIntegralHom f]
    (sq : IsPullback j g f i) (A : CxSh.{_,u} (EtSite X)) {y : Y'.GeomPt}
    (h : IsStrictCenter y.center)
    (hf : Finite ((y.push i).Lift f)) (n : ℤ) :
    Evaluates f A (y.push i) n := by
  have : IsIntegralHom g :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq inferInstance
  have := Finite.of_equiv _ (Lift.equiv y sq).symm
  apply ((Lift.equiv y sq).symm.piCongrLeft' _).bijective.of_comp_iff' _ |>.mp
  convert! (strict_evaluates ((map j).pullCx A) h n (f := g)).comp (push_bc sq A y n) using 1
  funext v t; exact Cx.Hom.congr_f (pushEval_bc sq A t).symm v

lemma evaluates [EtLocalBC.{u}] [IsIntegralHom f]
    (A : CxSh.{_,u} (EtSite X)) (y : Y.GeomPt) (hf : Finite (y.Lift f)) (n : ℤ) :
    Evaluates f A y n := by
  rw [← src_push y] at hf ⊢
  exact evaluates_aux (IsPullback.of_hasPullback f y.hom) A (isStrictCenter_field _) hf n

public lemma finite_lift [IsFinite f] (y : Y.GeomPt) : Finite (y.Lift f) := by
  rw [← src_push y]
  let g := pullback.snd f y.hom
  have : Finite (pullback f y.hom : Scheme) := Set.finite_univ_iff.mp (g.finite_preimage Set.finite_univ)
  have hs : IsStrictCenter (src y).center := isStrictCenter_field _
  have : Finite ((src y).Lift g) :=
    Finite.of_injective _ (Set.injOn_univ.mp (hs.bijOn g).injOn)
  exact Finite.of_equiv _ (Lift.equiv _ (IsPullback.of_hasPullback f y.hom))

public lemma subsingleton_lift [UniversallyInjective f] (y : Y.GeomPt) :
    Subsingleton (y.Lift f) :=
  ⟨fun t s => Lift.ext ((((tfae_universallyInjective f).out 1 2 rfl rfl).mp
    (inferInstance : UniversallyInjective f) y.Ω) (t.fac.trans s.fac.symm))⟩

lemma counit [EtLocalBC.{u}] [IsIntegralHom f] [UniversallyInjective f]
    (A : CxSh.{_,u} (EtSite X)) : ((map f).counitCx A).IsPull := by
  intro x n
  have := subsingleton_lift (f := f) (x.push f)
  let : Unique ((x.push f).Lift f) :=
    { default := x.taut f, uniq := fun _ => Subsingleton.elim _ _ }
  exact (Equiv.piUnique (fun t : (x.push f).Lift f => (A.stalk t.up).E n)).bijective.comp
    (evaluates A (x.push f) inferInstance n (f := f))

lemma outside [EtLocalBC.{u}] [IsIntegralHom f]
    (A : CxSh.{_,u} (EtSite X)) {y : Y.GeomPt} (hy : y.center ∉ Set.range f) (i : ℤ) :
    Subsingleton ((((map f).pushCx A).stalk y).E i) := by
  have : IsEmpty (y.Lift f) := ⟨fun t => hy ⟨_, t.apply_center_up⟩⟩
  exact (evaluates (f := f) A y inferInstance i).1.subsingleton

lemma push_toR [EtLocalBC.{u}] [EtLocalBC.{max 1 u}] [IsIntegralHom f]
    {A : CxSh.{_,u} (EtSite X)} (h : A.BoundedBelow) :
    ((map f).pushToR A).Qiso :=
  push_qiso (f := f) (c := A.augment) (A.augment_qiso h)

lemma compare [EtLocalBC.{max 1 u}] [IsIntegralHom f]
    [UniversallyInjective f] [Surjective f] {A : CxSh.{_,u} (EtSite Y)}
    (h : A.BoundedBelow) :
    (map f).Compare A := by
  let B := (map f).pullCx A
  let w := (map f).pullCxArrow A
  let r := (map f).Radjoint w rfl
  have hb : B.BoundedBelow := h.imp fun _ ha x => ha _
  have q : ((map f).Rcounit B).Qiso :=
    fun x => Cx.Hom.qiso_of_bijective _ (counit (f := f) B.god x)
  have qc : (((map f).Rcounit B).comp r.arrow).Qiso := by
    rw [show r = _ from rfl, (map f).Rcounit_Radjoint]
    exact fun x => B.augment_qiso hb x
  have qr : r.Qiso := r.arrow.qiso_of_surjective f (fun x => (q x).cancel_left (qc x))
  exact ((map f).qiso_rg_Radjoint_iff w rfl hb).mp qr.rg

end IntegralProof

universe u

open IntegralProof in
public theorem EtIntegralBC.assemblyStep [EtLocalBC.{u}] [EtLocalBC.{max 1 u}] :
    EtIntegralBC.{u} where
  push_bc sq A := IntegralProof.push_bc sq A
  pushToR _ _ f _ {A} h := IntegralProof.push_toR (f := f) (A := A) h
  finite f _ A y _ n := evaluates (f := f) A y (finite_lift y) n
  counit f _ _ A := IntegralProof.counit (f := f) A
  outside f _ A _ h i := IntegralProof.outside (f := f) A h i
  compare _ _ f _ _ _ {A} h := IntegralProof.compare (f := f) (A := A) h

end OAI.NumberTheory.Transcendence
