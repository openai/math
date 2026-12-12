module

public import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
public import OAI.NumberTheory.Transcendence.Curves.Paths.BarKill
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
import OAI.NumberTheory.Transcendence.Geo.Topos.SliceBC
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology
import OAI.NumberTheory.Transcendence.Geo.Topos.Fiber
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Curves.Scheme.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.Betti.Comparison

/-!
# Comparison on smooth curves

Working at stalks of the derived comparison morphism. The unit
`ℤ/p → R arch_* ℤ/p` will be a quasi-isomorphism because on a basis
of the étale topology:

* analytifications are connected;
* higher cohomology on them is effaced by étale refinement.

These criteria use the connectivity theorem and the affine curve
results (vanishing above one; killing first cohomology using Riemann
existence).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Function (Injective Bijective)

/-- Test quasi-isomorphisms of étale complexes at closed points. -/
public lemma EtSite.qiso_of_kpt {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
    (q : X ⟶ Sp k) [LocallyOfFiniteType q]
    {A : CxSh (EtSite X)} {B : CxSh (EtSite X)} (f : A.Hom B)
    (h : ∀ x : Sp k ⟶ X, x ≫ q = 𝟙 _ → (f.app (Scheme.GeomPt.of x)).Qiso) :
    f.Qiso := by
  intro p
  refine Cx.fiber.acyclic_iff.mp fun i => ?_
  let C := (CxSh.fiber f).H i
  suffices ∀ z : C.stalk p, z = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro z
  obtain ⟨x,hx,g,w,rfl⟩ := act_from_closed q C.sheets p z
  have hw : w = 0 := ((Cx.fiber.acyclic_iff.mpr (h x hx)) i).elim w 0
  rw [hw]
  exact g.act_global C.additive.zero

namespace Arch.CurveProof

open Betti

variable (s : (Sp ℂ).pt ℂ)
  (A : Type) [AddCommGroup A]
  {X Y Z : SchFT ℂ}

abbrev T (X : SchFT ℂ) := TopSite (X.pt s)
abbrev E (X : SchFT ℂ) := EtSite X.X
abbrev K := Cx.single 0 A
abbrev coeff (X : SchFT ℂ) := CxSh.const (T s X) (K A)

abbrev pull (f : Y ⟶ X) : (coeff s A X).Arrow (coeff s A Y) :=
  CxSh.Arrow.const (TopSite.map (f.an s)) (.id (K A))

variable (f : Y ⟶ X) [Etale f.hom]

abbrev chart := Scheme.EtChart.of f.hom
abbrev yon := (E X).yon (chart f)

variable [EtaleAnFacts]

abbrev c (X : SchFT ℂ) := rel X.π s
abbrev R (X : SchFT ℂ) := (c s X).Rpush (coeff s A X)

def piece :
    Sh.Piece (TopSite.map (f.an s)) ((c s X).pullSh (yon f))
      (Sh.const (T s Y) Unit) where
  app y _ := ⟨y.val.hom, rfl⟩
  map := by
    change Sheets.Map _ ((TopSite.map (f.an s)).pullSheets
      ((c s X).pullSheets ((E X).chart (chart f)))) _
    rw [Geom.pull_chart]
    have e := Sheets.pull_ofLift (EtaleAnFacts.isLocalHomeomorph_pt f.hom)
      (⟨_, continuous_subtype_val⟩ : C(X.pt s, X.X.pt ℂ))
      (fun x => liftEquiv f.hom x.val) (f.an s)
    change (TopSite.map (f.an s)).pullSheets ((c s X).over (chart f)) = _ at e
    rw [e]
    exact fun _ _ _ => continuous_subtype_val.comp continuous_subtype_val

lemma piece_bijective : Bijective (piece s f).total := by
  let r (v : Σ x : X.pt s, (c s X x).Lift f.hom) : Y.pt s :=
    ⟨⟨v.2.hom⟩, by
      apply Scheme.pt.ext
      change v.2.hom ≫ Y.π = _
      rw [← f.over, ← Category.assoc, v.2.fac]
      exact congrArg Scheme.pt.hom v.1.property⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun v => ⟨r v, ()⟩, fun _ => rfl, ?_⟩
  rintro ⟨⟨⟨x⟩, _⟩, t⟩
  change Scheme.GeomPt.of x |>.Lift f.hom at t
  obtain ⟨t,e⟩ := t
  change Sp ℂ ⟶ _ at t
  change t ≫ f.hom = x at e
  subst x
  rfl

abbrev ε (X : SchFT ℂ) := (c s X).Rcounit (coeff s A X)

abbrev pc := (Sh.Piece.canonical _ _).trans (piece s f)

/-- Sections over étale charts identify with analytic Godement cochains. -/
def sectionsMap : (R s A X).chartCx (chart f) ⟶ₖ (coeff s A Y).Rsections :=
  (((pull s A f).god).comp (ε s A X)).onSection (pc s f)

lemma sectionsMap_qiso [TopSite.LocalSlice.{0,0}] : (sectionsMap s A f).Qiso := by
  refine Cx.Hom.qiso_of_bijective _ fun i => ?_
  have hb : Bijective (((pull s A f).onCochains (piece s f)).f i) :=
    (pull s A f).bijective_onCochains (piece_bijective s f) i fun p _ =>
      TopSite.LocalSlice.dataMap (pull s A f)
        (Scheme.Hom.isLocalHomeomorph_an f.hom f.over)
        (CxSh.Arrow.isPull_const_id _ _) p i
  exact hb.comp ((c s X).pushSection_bijective (coeff s A X).god (yon f) i)

attribute [local irreducible] CxSh.god Geom.pushCx Cx.Hom.H

local instance (g : Z ⟶ Y) [Etale g.hom] : Etale (g ≫ f).hom :=
  inferInstanceAs (Etale (g.hom ≫ f.hom))

omit [EtaleAnFacts] in
lemma onSection_square {S : Site} {T : Site} {S' : Site} {T' : Site}
    {A : CxSh S} {B : CxSh T} {C : CxSh S'} {D : CxSh T'}
    {t : A.Arrow B} {l : A.Arrow C} {r : B.Arrow D} {b : C.Arrow D}
    {U : Sh S} {V : Sh T} {W : Sh S'} {Z : Sh T'}
    {i : Sh.Piece t.base U V} {j : Sh.Piece l.base U W}
    {k : Sh.Piece r.base V Z} {m : Sh.Piece b.base W Z}
    (e : r.comp t = b.comp l) (he : ∀ x, i.total (k.total x) = j.total (m.total x)) :
    (r.onSection k).comp (t.onSection i) = (b.onSection m).comp (l.onSection j) := by
  rw [← CxSh.Arrow.comp_onSection, ← CxSh.Arrow.comp_onSection]
  exact CxSh.Arrow.onSection_congr_total e he

lemma sectionsMap_natural (g : Z ⟶ Y) [Etale g.hom] :
    (sectionsMap s A (g ≫ f)).comp ((R s A X).chartRes ⟨g.hom,rfl⟩) =
      (pull s A g).rg.comp (sectionsMap s A f) := by
  unfold sectionsMap CxSh.chartRes CxSh.res CxSh.Arrow.rg CxSh.Arrow.global
  refine onSection_square ?_ (fun r => ?_)
  · rw [CxSh.Arrow.comp_id, ← CxSh.Arrow.comp_assoc, ← CxSh.Arrow.god_comp]
    have e : pull s A (g ≫ f) = (pull s A g).comp (pull s A f) := by
      rw [pull, SFT.comp_an, TopSite.map_comp]
      rfl
    rw [e]
  · exact (OverPoint.Lift.sigmaEquiv f.hom).injective rfl

abbrev inc0 (X : SchFT ℂ) :=
  CxSh.Arrow.const (c s X) (.id (K A))
abbrev unit (X : SchFT ℂ) := (c s X).Radjoint (inc0 s A X) rfl

lemma ε_unit :
    (ε s A X).comp (unit s A X).arrow =
      (coeff s A X).augment.arrow.comp (inc0 s A X) :=
  (c s X).Rcounit_Radjoint (inc0 s A X) rfl

def point : K A ⟶ₖ (R s A X).chartCx (chart f) :=
  ((unit s A X).arrow.onSection (.unit _ (yon f))).comp (coeffSection (E X) (K A))

lemma eval_point {p : (E X).pt} (x : p.Lift f.hom) :
    ((R s A X).chartEval (U := chart f) x).comp (point s A f) = (unit s A X).app p :=
  rfl

lemma sections_point :
    (sectionsMap s A f).comp (point s A f) = coeffUnit (T s Y) (K A) := by
  have eq : ((pull s A f).god.comp (ε s A X)).comp (unit s A X).arrow =
      (coeff s A Y).augment.arrow.comp ((pull s A f).comp (inc0 s A X)) := by
    rw [CxSh.Arrow.comp_assoc, ε_unit, ← CxSh.Arrow.comp_assoc, ← CxSh.Arrow.augment,
      CxSh.Arrow.comp_assoc]
  change ((((pull s A f).god.comp (ε s A X)).comp (unit s A X).arrow).global.comp
    (coeffSection (E X) (K A))) = _
  rw [eq]
  rfl

attribute [local irreducible] CxSh.sectionCx CxSh.Arrow.rg

omit [EtaleAnFacts] in
lemma compH {X : Cx} {Y : Cx} {Z : Cx} (g : Y ⟶ₖ Z) (u : X ⟶ₖ Y) (i : ℤ) (x) :
    (g.comp u).H i x = g.H i (u.H i x) := by rw [Cx.Hom.comp_H]; rfl

omit [EtaleAnFacts] in
lemma below (X : SchFT ℂ) : (coeff s A X).BoundedBelow :=
  ⟨0, fun _ => Cx.single.isGE⟩

lemma unit_inj (x : X.pt s) (i) : Injective (((unit s A X).app (c s X x)).H i) := by
  let L (u : (CxSh.const (E X) (K A)).Arrow (coeff s A X).god) :
      K A ⟶ₖ (coeff s A X).god.stalk x := u.app x
  have eq : ((ε s A X).app x).comp ((unit s A X).app (c s X x)) =
      (coeff s A X).augment.app x :=
    (congrArg L (ε_unit s A)).trans (Cx.Hom.comp_id _)
  intro m n h
  apply ((coeff s A X).augment_qiso (below s A X) x i).1
  rw [← eq, compH, compH, h]

/-- Some étale surjection makes all singular cohomology classes constant. -/
def Effaces (Y : SchFT ℂ) : Prop :=
  ∃ (Z : SchFT ℂ) (g : Z ⟶ Y), Etale g.hom ∧ Function.Surjective (g.an s) ∧
    ∀ (i : ℤ) (b : cohom A (Y.pt s) i), ∃ a,
      (SS.augMap A (sing (Z.pt s))).H i a = (Betti.pull A (g.an s)).H i b

variable [AnRegular]

omit [EtaleAnFacts] in
lemma effaces_top (h : Effaces s A Y) :
    ∃ (Z : SchFT ℂ) (g : Z ⟶ Y), Etale g.hom ∧ Function.Surjective (g.an s) ∧
      ∀ (i : ℤ) (b : (coeff s A Y).Rsections.H i), ∃ a,
        (coeffUnit (T s Z) (K A)).H i a = (pull s A g).rg.H i b := by
  obtain ⟨Z,g,hg,hs,h⟩ := h
  refine ⟨Z,g,hg,hs,fun i b => ?_⟩
  let V := Opposite.op (TopCat.of (Y.pt s))
  let W := Opposite.op (TopCat.of (Z.pt s))
  let j : V ⟶ W := (TopCat.ofHom (g.an s)).op
  change ((sheafTheory A).obj V).H i at b
  obtain ⟨d,hd⟩ := ((Y.bettiRegular s).qiso_toMiddle (A := A) i).2
    (((constToMiddle A).app V).H i b)
  obtain ⟨a,ha⟩ := h i d
  refine ⟨a, ((Z.bettiRegular s).qiso_constToMiddle (A := A) i).1 ?_⟩
  change ((constToMiddle A).app W).H i
      ((coeffUnit (TopSite W.unop) (Cx.single 0 A)).H i a) =
    ((constToMiddle A).app W).H i (((sheafTheory A).map j).H i b)
  change (SS.augMap A (sing W.unop)).H i a = ((cochains A).map j).H i d at ha
  rw [← compH, ← compH, ← toMiddle_aug, compH, ha,
    ← compH, ← (toMiddle A).naturality, ← (constToMiddle A).naturality, compH, compH, hd]

variable [TopSite.LocalSlice.{0,0}]

lemma unit_surj_chart (h : Effaces s A Y) (x : X.pt s) (t : (c s X x).Lift f.hom)
    (i) (b : ((R s A X).chartCx (chart f)).H i) :
    ∃ a, ((unit s A X).app (c s X x)).H i a =
      ((R s A X).chartEval (U := chart f) t).H i b := by
  obtain ⟨Z,g,hg,hs,h⟩ := effaces_top s A h
  obtain ⟨a,ha⟩ := h i ((sectionsMap s A f).H i b)
  let y : Y.pt s := ⟨⟨t.hom⟩, Scheme.pt.ext (by
    change t.hom ≫ Y.π = _
    rw [← f.over, ← Category.assoc, t.fac]
    exact congrArg Scheme.pt.hom x.property)⟩
  obtain ⟨z,hz⟩ := hs y
  have hz' : z.val.hom ≫ g.hom = t.hom := congrArg (fun p => p.val.hom) hz
  let j : chart (g ≫ f) ⟶ chart f := ⟨g.hom, rfl⟩
  let v : (c s X x).Lift (g ≫ f).hom := ⟨z.val.hom, by
    change _ ≫ g.hom ≫ f.hom = _
    rw [← Category.assoc, hz', t.fac]⟩
  have hv : (E X).map j _ v = t := OverPoint.Lift.ext hz'
  have e : (point s A (g ≫ f)).H i a = ((R s A X).chartRes j).H i b := by
    apply (sectionsMap_qiso s A (g ≫ f) i).1
    rw [← compH, sections_point, ← compH, sectionsMap_natural, compH]
    exact ha
  refine ⟨a, ?_⟩
  rw [← hv, ← CxSh.chartEval_res_H, ← e, ← compH, eval_point]

def HasBasis (X : SchFT ℂ) : Prop :=
  ∀ (U : X.X.EtChart) (p : U.left), ∃ (Y : SchFT ℂ) (i : Y.X ⟶ U.left),
    Etale i ∧ i ≫ U.hom ≫ X.π = Y.π ∧ p ∈ Set.range i ∧ Effaces s A Y

lemma unit_at (h : HasBasis s A X) (x : X.pt s) :
    ((unit s A X).app (c s X x)).Qiso := by
  refine fun i => ⟨unit_inj s A x i, fun a => ?_⟩
  obtain ⟨U,t,b,rfl⟩ := (R s A X).chartEval_H_surj i a
  change X.X.EtChart at U
  change (c s X x).Lift U.hom at t
  obtain ⟨Y,j,hj,e,r,h⟩ := h U t.up.center
  obtain ⟨w⟩ := (t.up.nonempty_lift_iff j).mpr r
  let k : Y ⟶ X := SFT.Hom.mk (j ≫ U.hom) (by rw [Category.assoc, e])
  have : Etale k.hom := inferInstanceAs (Etale (j ≫ U.hom))
  let v : (c s X x).Lift k.hom := ⟨w.hom, by
    change _ ≫ j ≫ U.hom = _
    rw [← Category.assoc, w.fac]
    exact t.fac⟩
  let g : chart k ⟶ U := ⟨j,rfl⟩
  have hv : (E X).map g _ v = t := OverPoint.Lift.ext w.fac
  rw [← hv, ← CxSh.chartEval_res_H]
  exact unit_surj_chart s A k h x v _ _

lemma compare (h : HasBasis complexBase A X) :
    (c complexBase X).Compare (.const _ (K A)) := by
  have q : (unit complexBase A X).Qiso := by
    refine EtSite.qiso_of_kpt X.π _ fun x hx =>
      unit_at complexBase A h ⟨⟨x⟩, Scheme.pt.ext hx⟩
  exact (Geom.Compare.iff_arrow (inc0 complexBase A X) rfl
    (CxSh.Arrow.isPull_const_id _ _)).mpr
    (((c complexBase X).qiso_rg_Radjoint_iff _ rfl (below ..)).mp q.rg)

end Arch.CurveProof

open Curves Betti

namespace Arch.CurveProof

variable [Analytic.Connectivity]

lemma trivial_case (p : ℕ) (Y : SchFT ℂ) [ConnectedSpace Y.X] [Etale Y.π] :
    Effaces complexBase (ZMod p) Y := by
  have : Subsingleton ((SFT.base (Sp ℂ)).pt complexBase) := inferInstance
  have : DiscreteTopology (Y.pt complexBase) :=
    (Y.π.isLocalHomeomorph_an (Category.comp_id _)).comap_discreteTopology
  have := (Analytic.Connectivity.conn_iff Y complexBase).mpr inferInstance
  have : Subsingleton (Y.pt complexBase) := PreconnectedSpace.trivial_of_discrete
  exact ⟨Y,𝟙 Y,inferInstance, by rw [SFT.id_an]; exact Function.surjective_id,
    fun i _ => (contractible_augMap _ i).2 _⟩

variable [CurveKillOne] [CurveVanish] [AnRegular] (p : ℕ) [Fact p.Prime]

lemma affine_curve (s : ℂ →+* ℂ)
    (A : Type) [CommRing A] [Algebra ℂ A] [SmoothCurve ℂ A]
    [ConnectedSpace (SFT.aff ℂ A).X] :
    Effaces (Sp.pt s) (ZMod p) (SFT.aff ℂ A) := by
  obtain ⟨B,hs,h⟩ := CurveKillOne.kill s A p
  refine ⟨_,B.affProj,?_,?_,fun i b => ?_⟩
  · exact (Sp.etale_map_iff (algebraMap A B)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  · intro x
    obtain ⟨x,rfl⟩ := (Sol.affPtHomeo s A).surjective x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨y.affPt, B.affProj_affPt s y⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · obtain ⟨z,hz,rfl⟩ := Cx.cl_surj b
    exact ⟨0, by rw [(Betti.isGE i hi).elim z 0, Cx.cl_zero, map_zero, map_zero]⟩
  · have := (Analytic.Connectivity.conn_iff (SFT.aff ℂ A) (Sp.pt s)).mpr inferInstance
    have := ((SFT.aff ℂ A).bettiRegular (Sp.pt s)).slc
    have : PathConnectedSpace ((SFT.aff ℂ A).pt (Sp.pt s)) := .of_locallyPathConnectedSpace
    obtain ⟨a,rfl⟩ := constClass_bijective.2 b
    exact ⟨_, by rw [pull_constClass]; exact augMap_constClass _ a⟩
  refine ⟨0, ?_⟩
  rw [map_zero]
  by_cases e : i = 1
  · subst i
    obtain ⟨c,rfl⟩ := (Cell.singleB ..).surjective b
    have e := Cell.singleB_pullB (Sp.pt s) (ZMod p) 1 B.affProj c
    rw [h, map_zero] at e
    exact e
  · exact (CurveVanish.aff s B (ZMod p) (by omega)).elim _ _

lemma affine (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [Smooth (SFT.aff ℂ A).π] [ConnectedSpace (SFT.aff ℂ A).X]
    (hd : ∀ x, (SFT.aff ℂ A).π.rdim x ≤ 1) :
    Effaces complexBase (ZMod p) (SFT.aff ℂ A) := by
  let x : (SFT.aff ℂ A).X := Classical.ofNonempty
  have h y : (SFT.aff ℂ A).π.rdim y = (SFT.aff ℂ A).π.rdim x :=
    Nat.cast_injective (((SFT.aff ℂ A).π.rdim_eq_dim y).trans
      ((SFT.aff ℂ A).π.rdim_eq_dim x).symm)
  rcases (hd x).lt_or_eq with h0 | h1
  · have : Etale (SFT.aff ℂ A).π :=
      Scheme.Hom.etale_iff_forall_etaleAt.mpr fun y =>
        Scheme.Hom.etaleAt_iff_rdim.mpr
          ⟨(SFT.aff ℂ A).π.smoothAt y, by rw [h]; omega⟩
    exact trivial_case p _
  · have : SmoothCurve ℂ A := smoothCurve_iff_aff.mpr ⟨inferInstance, fun y => (h y).trans h1⟩
    rw [show complexBase = Sp.pt (RingHom.id ℂ) from Scheme.pt.ext Sp.map_id.symm]
    exact affine_curve p (RingHom.id ℂ) A

omit [Analytic.Connectivity] [CurveKillOne] [CurveVanish] [AnRegular] in
lemma affine_neighborhood {U : Scheme.{0}} (f : U ⟶ Sp ℂ) [Smooth f] (x : U) :
    ∃ (R : CommRingCat) (i : Sp R ⟶ U), Etale i ∧ x ∈ Set.range i ∧ ConnectedSpace (Sp R) := by
  have c := irreducibleComponent_mem_irreducibleComponents x
  let V : U.Opens := ⟨_, (f.isClopen_component_of_smooth c).isOpen⟩
  have : IrreducibleSpace (V.toScheme) := Subtype.irreducibleSpace c.1
  let y : V.toScheme := ⟨x, mem_irreducibleComponent⟩
  obtain ⟨R,j,hj,⟨z,hz⟩,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y) (U := ⊤) trivial
  have : Nonempty (Sp R) := ⟨z⟩
  have := j.isOpenEmbedding.irreducibleSpace
  exact ⟨R, j ≫ V.ι, inferInstance, ⟨z, congrArg V.ι hz⟩, inferInstance⟩

lemma basis (X : SchFT ℂ) [Smooth X.π] (hd : topologicalKrullDim X.X ≤ 1) :
    HasBasis complexBase (ZMod p) X := by
  intro U x
  obtain ⟨A,i,hi,r,hc⟩ := affine_neighborhood (U.hom ≫ X.π) x
  let f := (i ≫ U.hom) ≫ X.π
  let : Algebra ℂ A := (Sp.pre f).toAlgebra
  have e : Sp.map (algebraMap ℂ A) = f := Sp.map_pre _
  have hs : Smooth (Sp.map (algebraMap ℂ A)) := e.symm ▸ (inferInstance : Smooth f)
  have : Algebra.Smooth ℂ A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  have : ConnectedSpace (SFT.aff ℂ A).X := hc
  have : Smooth (SFT.aff ℂ A).π := hs
  refine ⟨SFT.aff ℂ A, i, hi, (Category.assoc ..).symm.trans e.symm, r,
    affine p _ fun y => ?_⟩
  change (Sp.map _).rdim y ≤ 1
  rw [e, show f = _ from rfl, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
  exact_mod_cast (X.π.smoothAt ((i ≫ U.hom) y)).rdim_le.trans hd

end Arch.CurveProof

public theorem ArtinCurve.assemblyStep
    [Analytic.Connectivity] [CurveKillOne] [CurveVanish]
    [AnRegular] [TopSite.LocalSlice.{0,0}] : ArtinCurve := by
  constructor
  intro _ X π _ _ hd p hp
  have : Fact p.Prime := ⟨hp⟩
  have : IsSFT π := .mk
  let W : SchFT ℂ := ⟨X,π⟩
  have : Smooth W.π := inferInstanceAs (Smooth π)
  exact Arch.CurveProof.compare (ZMod p) (Arch.CurveProof.basis p W hd)

end OAI.NumberTheory.Transcendence
