module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.PrimitiveSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.Cech
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
public import OAI.NumberTheory.Transcendence.Deep.RZ.Rigidity
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
import OAI.NumberTheory.Transcendence.Deep.Primitive.Criterion
import OAI.NumberTheory.Transcendence.Deep.Primitive.HDescent
import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSlice
import OAI.NumberTheory.Transcendence.Deep.Absolute.Recenter
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-!
# Primitive comparison

Proof of `PrimitiveComparison`. We may discard the proper right side,
by recentering (`via_recenter`). Now apply the criterion for h descent:

* On the étale side, at any W-point, every class becomes constant
  after restriction (as W is strictly local).
* On the valuation side, the constants map is a quasi-isomorphism
  **in the colimit** over models: by continuity, this is rigidity on RZ.

The two constants maps are compatible with comparison, so comparison
is an isomorphism locally and hence globally.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Deep

namespace PrimitiveComparison

private lemma Hcomp {X : Cx} {Y : Cx} {Z : Cx} (f : X ⟶ₖ Y) (g : Y ⟶ₖ Z) (i : ℤ) (x) :
    (g.comp f).H i x = g.H i (f.H i x) := by simp

/-! ### Local constants on the étale side -/

private abbrev toUnit {S : Site} (U : Sh S) : U.Hom (Sh.const S Unit) where
  app _ _ := ()
  map _ _ _ := Sheets.global_const S () _

private lemma chart_eq {S : Site} (A : CxSh S) (p : S.pt) (i : ℤ)
    (x y : A.globalCx.H i)
    (h : (A.sectionEval _ p ()).H i x = (A.sectionEval _ p ()).H i y) :
    ∃ U, Nonempty (S.ptOver U p) ∧
      (A.res (toUnit (S.yon U))).H i x = (A.res (toUnit (S.yon U))).H i y := by
  obtain ⟨U, ⟨t⟩⟩ := S.inhabited p
  let f := A.res (toUnit (S.yon U))
  obtain ⟨V,s,j,-,e⟩ := (A.chartEval_H_eq t i (f.H i x) (f.H i y)).mp (by
    rw [← Hcomp, ← Hcomp]; exact h)
  rw [← Hcomp, ← Hcomp] at e
  exact ⟨V, ⟨s⟩, e⟩

open Et

variable {M : Type} [AddCommGroup M]

private lemma chart_constant {X : Scheme.{0}} (p : X.GeomPt) (i : ℤ)
    (x : (cochain M X).H i) :
    ∃ (U : X.EtChart), Nonempty (p.Lift U.hom) ∧
      ∃ c, (pull M U.hom).H i x = (augMap U.left M).H i c := by
  let e := (coeff M X).god.sectionEval (Sh.const _ Unit) p ()
  obtain ⟨c,hc⟩ := ((coeff M X).augment_qiso ⟨_, coeff_isGE M X⟩ p i).surjective (e.H i x)
  obtain ⟨U,t,h⟩ := chart_eq (coeff M X).god p i x ((augMap X M).H i c) (by
    rw [← Hcomp]; exact hc.symm)
  change X.EtChart at U
  refine ⟨U, t, c, ?_⟩
  let a : (coeff M X).Arrow (coeff M U.left) := .const (EtSite.map U.hom) (.id _)
  let g := a.onCochains (OverSite.tautPiece _ U)
  have hh := congrArg (g.H i) h
  rw [← Hcomp, ← Hcomp, ← Hcomp] at hh
  rw [← pull_augMap U.hom]
  exact hh

open ArPair Model

variable {k : Type} [Field k] (B : ValuationSubring k) (n : ℕ)
variable (w : ArPt k)

private lemma et_model (a : Model B.subtype w)
    (i : ℤ) (x : (cochain M a.obj.X.X).H i) :
    ∃ (b : Model B.subtype w) (h : a ≤ b), ∃ c,
      (pull M (Model.map h).left.hom).H i x = (augMap b.obj.X.X M).H i c := by
  let t := a.x.val
  have := strictHenselian_val w.W
  obtain ⟨U, ⟨s⟩, c, hc⟩ := chart_constant t.etPoint i x
  obtain ⟨y,hy,-⟩ := t.exists_etLift s
  obtain ⟨j,z,hz⟩ := U.left.affineCover.exists_pt y
  let j' := U.left.affineCover.f j
  let f := j' ≫ U.hom
  have fac : f.pt z = t := (Scheme.pt.pt_comp ..).trans ((congrArg _ hz).trans hy)
  have : IsSFT (f ≫ a.obj.X.π) := {}
  let Z : SchFT k := ⟨_, f ≫ a.obj.X.π⟩
  let Q : ArPair B.subtype :=
    ⟨Z, a.obj.Y, f ≫ a.obj.j, by
      rw [Category.assoc, a.obj.comm, ← Category.assoc]⟩
  let g : Q ⟶ a.obj :=
    ⟨⟨f, rfl⟩, 𝟙 _, (Category.comp_id _).symm⟩
  let z' : w.on Q.X :=
    ⟨z, (Scheme.pt.pt_comp ..).trans ((congrArg _ fac).trans a.x.prop)⟩
  obtain ⟨b, q, e⟩ := refine_pt Q z'
  have he : (q ≫ g).left.pt b.x = a.x := by
    rw [comp_left, SFT.pt_comp, e]
    exact Subtype.ext fac
  have h : a ≤ b := ⟨_, he⟩
  refine ⟨b, h, c, ?_⟩
  have hm : (Model.map h).left.hom = (q.left.hom ≫ j') ≫ U.hom := by
    rw [show Model.map h = q ≫ g from ext_pt ((map_pt h).trans he.symm), Category.assoc]
    rfl
  rw [hm, pull_comp, Hcomp, hc, ← Hcomp, pull_augMap]

open ValSite

private lemma isPull {X Y : PairScheme} (f : X ⟶ Y) :
    ((smallModCoeffs n).map f).IsPull := fun _ _ => Function.bijective_id

private abbrev Bmod := B ⧸ Ideal.span {(n : B)}

private abbrev et := Et.via (SFT.forget (Sp k)) (Bmod B n)
private abbrev vc : Coeffs (arSites B.subtype) :=
  (smallModCoeffs n).pre (arSpace B.subtype)

private lemma bd (X : SchFT k) : ((vc B n).obj X).IsGE 0 :=
  fun _ => Cx.single.isGE

private abbrev arrow (X : SchFT k) :
    (coeff (Bmod B n) X.X).Arrow ((vc B n).obj X) :=
  modCompareCx (X := (arSpace B.subtype).obj X) (B := B) (𝟙 _) n

private abbrev cmp : Cx.NatX (et B n) (vc B n).Rsections where
  app X := (arrow B n X.unop).rg
  naturality {X Y} g := by
    have h := natural_modCompareCx (B := B) ((arSpace B.subtype).map g.unop)
      (u := 𝟙 _) (u' := 𝟙 _) (Category.comp_id _) n
    exact (CxSh.Arrow.rg_comp ..).symm.trans
      ((congrArg CxSh.Arrow.rg h).trans (CxSh.Arrow.rg_comp ..))

private theorem h_val : HDescent (vc B n).Rsections :=
  .of_skyscraper
    (arSites.skyscraper_of_isPull (vc B n)
      (fun X => isPull n ((arSpace B.subtype).map X.toBase)))
    ⟨0, fun _ => (bd B n _).Rsections⟩

private theorem h_et [EtCechDescent.{0}] [EtExcision.{0}] (hn : n ≠ 0) :
    HDescent (et B n) := by
  refine HDescent.et fun x => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
  have h : (n : Bmod B n) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(n : B)})), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [nsmul_eq_mul, h, zero_mul]

/-! ### The RZ tip -/

private abbrev rzAb {Ω : Type} [Field Ω] (U : Set (RZ Ω)) :=
  ((RZ.sheaf (RZ.incl U)).mod n).toAbSh

private abbrev rz {Ω : Type} [Field Ω] (U : Set (RZ Ω)) :=
  (rzAb n U).single 0

private abbrev tip := rz n (RZ.over (Set.range (w.baseMap B.subtype)))

private lemma rz_qiso [IsAlgClosed k] [CharZero k]
    (rigid : RZ.Rigidity) (hn : n ≠ 0)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : k →+* Ω)
    {U : Set (RZ Ω)} (h : U = RZ.over (f '' (B : Set k)))
    (g : Cx.single 0 (Bmod B n) ⟶ₖ (rz n U).globalCx)
    (hg : ∀ (x : U) (a : B), ∃ b : x.val.ring, b.val = f a ∧
      ((rz n U).sectionEval _ x ()).f 0
        (g.f 0 (Cx.single.mk 0 (Ideal.Quotient.mk _ a))) =
          Cx.single.mk 0 (Ideal.Quotient.mk _ b)) :
    ((rz n U).intoRsections.comp g).Qiso := by
  subst U
  have e := RZ.baseMap_eq f B n g (fun x a => by
    obtain ⟨b,hb,eq⟩ := hg x a
    have : b = RZ.base f B a x () := Subtype.ext hb
    subst b
    exact eq)
  exact e ▸ rigid f B n hn

private abbrev toTipAb (a : Model B.subtype w) :
    (smallMod a.space n).toAbSh.Arrow
      (rzAb n (RZ.over (Set.range (w.baseMap B.subtype)))) where
  base := ArPt.geom B.subtype a.x
  app _ := .id _
  map := by
    apply Sheets.Map.of_surjective
      ((ArPt.geom B.subtype a.x).pull_map ((small a.space).mkMod n).good)
      (fun _ => (small a.space).mkMod_surjective n _)
    have e : (ArPt.geom B.subtype a.x).pullSheets (small a.space).sheets =
        (RZ.sheaf (w.smallRZ B.subtype)).sheets := ArPt.geom_small ..
    rw [e]
    exact ((RZ.sheaf (w.smallRZ B.subtype)).mkMod n).good

private abbrev toTip (a : Model B.subtype w) :
    ((vc B n).obj a.obj.X).Arrow (tip B n w) :=
  (toTipAb B n w a).single 0

private lemma tip_colimit [SiteTower.Continuity.{1,0,1,0,0}] :
    Cx.IsHColim
      (fun {_ _ : Model B.subtype w} h => ((vc B n).map (Model.map h).left).rg)
      (fun a => (toTip B n w a).rg) := by
  exact vColim w (D := (vc B n).pre (ArPair.left B.subtype))
    (toTip B n w) (fun _ => rfl)
    (fun h => CxSh.Arrow.ext ((vTower B.subtype w).step_proj h) (fun _ => .refl _))
    0 (fun _ => bd B n _) (fun _ => Cx.single.isGE)
    (fun _ _ _ => Function.bijective_id)

private lemma aug_qiso [IsAlgClosed k] [CharZero k]
    (rigid : RZ.Rigidity) (hn : n ≠ 0) (a : Model B.subtype w) :
    ((toTip B n w a).rg.comp
      ((arrow B n a.obj.X).rg.comp (augMap a.obj.X.X _))).Qiso := by
  rw [← Cx.Hom.comp_assoc, ← CxSh.Arrow.rg_comp, augMap, ← Cx.Hom.comp_assoc,
    ← CxSh.Arrow.intoRsections, Cx.Hom.comp_assoc]
  refine rz_qiso B n rigid hn w.genericEmb ?_ _ ?_
  · refine congrArg RZ.over (Set.ext fun z => ?_)
    exact ⟨fun ⟨b,h⟩ => ⟨b,b.prop,h⟩, fun ⟨b,hb,h⟩ => ⟨⟨b,hb⟩,h⟩⟩
  · intro v b
    change w.Space B.subtype at v
    refine ⟨((Scheme.Hom.pt (𝟙 (Sp B)) (Sp.pt v.emb)).toRingHom b), ?_, rfl⟩
    rw [Scheme.pt.pt_id, Sp.toRingHom_pt]
    rfl

/-! ### The comparison -/

private lemma colim {I : Type*} [Preorder I] {X : I → Cx} {Y : I → Cx}
    {f : ∀ ⦃i j⦄, i ≤ j → (X i ⟶ₖ X j)}
    {g : ∀ ⦃i j⦄, i ≤ j → (Y i ⟶ₖ Y j)}
    {u : ∀ i, X i ⟶ₖ Y i}
    (comm : ∀ {i j} (h : i ≤ j), (g h).comp (u i) = (u j).comp (f h))
    {L : Cx} {b : ∀ i, Y i ⟶ₖ L} (hb : Cx.IsHColim g b)
    {A : Cx} (a : ∀ i, A ⟶ₖ X i)
    (loc : ∀ i n (x : (X i).H n), ∃ j, ∃ h : i ≤ j, ∃ c, (f h).H n x = (a j).H n c)
    (consts : ∀ i, ((b i).comp ((u i).comp (a i))).Qiso) :
    Cx.QisoOnColim f g u where
  inj n i x e := by
    obtain ⟨j,h,c,hc⟩ := loc i n x
    have : c = 0 := (consts j n).injective (by
      rw [map_zero, Hcomp, Hcomp, ← hc, ← Hcomp _ (u j), ← comm, Hcomp, e, map_zero, map_zero])
    exact ⟨j, h, by rw [hc, this, map_zero]⟩
  surj n i y := by
    obtain ⟨c,hc⟩ := (consts i n).surjective ((b i).H n y)
    rw [Hcomp, Hcomp] at hc
    obtain ⟨j,h,d⟩ := (hb n).eq hc
    exact ⟨j, h, (f h).H n ((a i).H n c), by rw [← Hcomp, ← comm, Hcomp]; exact d⟩

private lemma loc {F : (SchFT k)ᵒᵖ ⥤ Cx} {G : (SchFT k)ᵒᵖ ⥤ Cx}
    (u : Cx.NatX F G)
    (h : ∀ w, Cx.QisoOnColim
      (fun {_ _ : Model B.subtype w} e => F.map (Model.map e).left.op)
      (fun _ _ e => G.map (Model.map e).left.op)
      (fun a => u.app (op a.obj.X))) :
    LocQiso (u.whisker (ArPair.left B.subtype).op) :=
  locQiso_of_model _ h

attribute [local irreducible] CxSh.Arrow.rg in
private lemma cmp_qiso [IsAlgClosed k] [CharZero k]
    [SiteTower.Continuity.{1,0,1,0,0}] [EtCechDescent.{0}] [EtExcision.{0}]
    (rigid : RZ.Rigidity) (hn : n ≠ 0) : (cmp B n).Qiso := by
  apply HDescent.qiso (ι := B.subtype) _ (h_et B n hn) (h_val B n)
  apply loc
  intro w
  refine colim
    (fun h => (cmp B n).naturality (Model.map h).left.op)
    (tip_colimit B n w) (fun a => augMap a.obj.X.X _) (et_model B w)
    (aug_qiso B n w rigid hn)

private lemma via_inverse {S : Site} {T : Site} {A : CxSh S} {D : CxSh T}
    (u : A.Arrow D) (hu : u.IsPull)
    (g : Geom S T) (l : g.comp u.base = .id _) (r : u.base.comp g = .id _) :
    u.rg.Qiso := by
  let v := hu.factor (.id _) g r.symm
  have h : v.comp u = .id _ := hu.factor_comp ..
  have k : u.comp v = .id _ := hu.cancel l (by
    rw [CxSh.Arrow.comp_assoc, h, CxSh.Arrow.comp_id, CxSh.Arrow.id_comp])
  intro i
  constructor
  · refine Function.LeftInverse.injective (g := v.rg.H i) fun x => ?_
    rw [← Hcomp, ← CxSh.Arrow.rg_comp, h]
    simp
  · exact fun x => ⟨v.rg.H i x, by
      rw [← Hcomp, ← CxSh.Arrow.rg_comp, k]; simp⟩

private lemma via_recenter {X Y : PairScheme} [Y.right.IsSeparated]
    (f : X ⟶ Y) (r : Recenter Y .small X)
    (l : r.left ≫ f.left = 𝟙 _) (k : f.left ≫ r.left = 𝟙 _) :
    ((smallModCoeffs n).map f).rg.Qiso :=
  via_inverse _ (isPull n f) r.geom ((r.geom_pre f k).trans (widen_eq_id (fun _ => rfl)))
    ((r.geom_post f l).trans (widen_eq_id (fun _ => rfl)))

attribute [local irreducible] CxSh.Arrow.rg in
public theorem assemblyStep [SiteTower.Continuity.{1,0,1,0,0}]
    [EtCechDescent.{0}] [EtExcision.{0}] (rigid : RZ.Rigidity) :
    PrimitiveComparison where
  qiso {k} _ _ _ {B X} s hl hr n hn := by
    let l : X.left ⟶ Sp k := s.left
    let v : X.right ⟶ Sp B := s.right
    have : IsSFT l := hl
    have : IsProper v := hr
    let Z : SchFT k := ⟨_, l⟩
    let Y := (arSpace B.subtype).obj Z
    let f : X ⟶ Y :=
      Arrow.homMk (𝟙 X.left) v ((Category.id_comp _).trans (Arrow.w s))
    let r : Recenter Y .small X :=
      ⟨𝟙 _, HasCenter.ofProper (A := B) _ v (𝟙 _) (by
        rw [Category.id_comp, Category.comp_id]; exact (Arrow.w s).symm)⟩
    have : Y.right.IsSeparated := inferInstanceAs ((Sp B).IsSeparated)
    have q := via_recenter n f r (Category.id_comp _) (Category.id_comp _)
    have eq := natural_modCompareCx (B := B) f (Category.comp_id _) n
    have h : (((smallModCoeffs n).map f).comp
        (modCompareCx (X := Y) (B := B) (𝟙 _) n)).rg.Qiso := by
      rw [CxSh.Arrow.rg_comp]
      exact q.comp (cmp_qiso B n rigid hn (op Z))
    rw [eq, CxSh.Arrow.rg_comp] at h
    change ((modCompareCx (B := B) v n).rg.comp (pull _ (𝟙 _))).Qiso at h
    rwa [pull_id, Cx.Hom.comp_id] at h

end PrimitiveComparison
end OAI.NumberTheory.Transcendence.Deep
