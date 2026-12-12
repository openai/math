module

public import OAI.NumberTheory.Transcendence.Deep.PBC.DevSpec
import OAI.NumberTheory.Transcendence.Deep.Et.TuftGlobal
import OAI.NumberTheory.Transcendence.Geo.TopSite.Compact
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import OAI.NumberTheory.Transcendence.Deep.Et.Detect
public import OAI.NumberTheory.Transcendence.Deep.Artin.Arch
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
public import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
public import OAI.NumberTheory.Transcendence.Lefschetz.AnCart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Proper relative comparison

* `ArtinProper`: the assertion of derived base change for proper morphisms,
  along the comparison geom from absolute or relative complex points,
  and absolute comparison over a strictly local base.
* `ArtinCurve`: input asserting absolute comparison for smooth proper curves
  over the complex numbers, constant coefficients.
* Reduction of proper relative to absolute on complex fibers via
  étale and topological PBC.

In the proper case we include all bounded below complexes of torsion
sheaves, with no constructibility required.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

universe u
variable {S X Y : Scheme.{0}}

namespace Arch

abbrev complexBase : (Sp ℂ).pt ℂ := ⟨𝟙 _⟩

abbrev absMap (f : X ⟶ Y) :=
  TopSite.map (⟨_, f.continuous_pt⟩ : C(X.pt ℂ, Y.pt ℂ))

abbrev relMap {π : X ⟶ S} {π' : Y ⟶ S} (f : X ⟶ Y) (w : f ≫ π' = π) (s : S.pt ℂ) :=
  TopSite.map ⟨_, f.continuous_an (s := s) w⟩

abbrev inc (π : X ⟶ S) (s : S.pt ℂ) :=
  TopSite.map (⟨_, continuous_subtype_val⟩ : C(π.An s, X.pt ℂ))

lemma center_eq_support (x : X.pt ℂ) : (toGeomPt x).center = x.support :=
  congrArg x.hom (Subsingleton.elim (α := Sp ℂ) _ _)

lemma absComm [EtaleAnFacts] (f : X ⟶ Y) :
    (Arch Y).comp (absMap f) = (EtSite.map f).comp (Arch X) :=
  (naturality f).symm

lemma relComm [EtaleAnFacts] {π : X ⟶ S} {π' : Y ⟶ S} (f : X ⟶ Y)
    (w : f ≫ π' = π) (s : S.pt ℂ) :
    (rel π' s).comp (relMap f w s) = (EtSite.map f).comp (rel π s) :=
  (rel_naturality f _ (fun _ => rfl)).symm

end Arch

class ArtinProper : Prop where
  absolute [EtaleAnFacts] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    {A : CxSh.{_,u} (EtSite X)} (ha : A.BoundedBelow) (ht : A.IsTorsion) :
    Geom.BaseChange (Arch.absComm f) A

class ArtinCurve : Prop where
  compare [EtaleAnFacts] {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [Smooth π] [IsProper π]
    (hd : topologicalKrullDim X ≤ 1) (p : ℕ) (hp : p.Prime) :
    (Arch.rel π Arch.complexBase).Compare (.const _ (Cx.single 0 (ZMod p)))

lemma Geom.BaseChange.congr_horizontal
    {T : Site} {T' : Site} {U : Site} {U' : Site} {f : Geom T U} {g : Geom T' U'}
    {i i' : Geom U' U} {j j' : Geom T' T} {A : CxSh T}
    {h : i.comp g = f.comp j} {h' : i'.comp g = f.comp j'}
    (bc : Geom.BaseChange h A) (hj : j = j') (hi : i = i') :
    Geom.BaseChange h' A := by
  subst j' i'
  exact bc

namespace Arch

lemma inc_cart {π : X ⟶ S} {π' : Y ⟶ S} (f : X ⟶ Y) (w : f ≫ π' = π) (s : S.pt ℂ) :
    TopCart (inc π s) (relMap f w s) (absMap f) (inc π' s) := by
  refine .of_isEmbedding Topology.IsEmbedding.subtypeVal Topology.IsEmbedding.subtypeVal
    f.continuous_pt (fun _ => rfl) ?_
  rintro x ⟨⟨y, hy⟩, e⟩
  change y = f.pt x at e
  exact ⟨⟨x, by simpa [← w, ← e] using hy⟩, rfl⟩

lemma idAn_val (s : S.pt ℂ) (x : Scheme.Hom.An (𝟙 S) s) : x.val = s := by
  simpa using x.property

abbrev idAn (s : S.pt ℂ) : Scheme.Hom.An (𝟙 S) s := ⟨s, by simp⟩

lemma idAn_center (s : S.pt ℂ) (x : Scheme.Hom.An (𝟙 S) s) :
    (TopSite _).IsCenter x := by

  have : Subsingleton (Scheme.Hom.An (𝟙 S) s) :=
    ⟨fun _ _ => Subtype.ext ((idAn_val ..).trans (idAn_val ..).symm)⟩
  exact TopSite.isCenter_subsingleton x

variable [EtaleAnFacts]

lemma rel_of_abs {π : X ⟶ S} {π' : Y ⟶ S} (f : X ⟶ Y) [IsProper f]
    (w : f ≫ π' = π) (s : S.pt ℂ)
    {A : CxSh (EtSite X)} (ha : A.BoundedBelow) (bc : Geom.BaseChange (absComm f) A) :
    Geom.BaseChange (relComm f w s) A :=
  (bc.horiz ((inc_cart f w s).baseChange f.isProperMap_pt f.isSeparatedMap_pt
    (ha.pullCx _))).congr_horizontal (rel_eq π s).symm (rel_eq π' s).symm

end Arch

variable [EtaleAnFacts]

lemma ArtinProper.relative [ArtinProper.{u}] {π : X ⟶ S} {π' : Y ⟶ S}
    (f : X ⟶ Y) [IsProper f] (w : f ≫ π' = π) (s : S.pt ℂ)
    {A : CxSh.{_,u} (EtSite X)} (ha : A.BoundedBelow) (ht : A.IsTorsion) :
    Geom.BaseChange (Arch.relComm f w s) A :=
  Arch.rel_of_abs f w s ha (ArtinProper.absolute f ha ht)

lemma ArtinProper.compare [ArtinProper.{u}] (π : X ⟶ S) [IsProper π]
    (s : S.pt ℂ) (hs : IsStrictCenter s.support)
    {A : CxSh.{_,u} (EtSite X)} (ha : A.BoundedBelow) (ht : A.IsTorsion) :
    (Arch.rel π s).Compare A :=

  (ArtinProper.relative π (Category.comp_id π) s ha ht).compare
    (Arch.idAn_center s (Arch.idAn s)) (IsStrictCenter.etCenter
      (show IsStrictCenter (Arch.toGeomPt s).center from (Arch.center_eq_support s).symm ▸ hs))

namespace Arch

/-- For a proper morphism, to show base change at one complex point,
it suffices to compare cohomology on the complex fiber. -/
lemma abs_at [EtProperBaseChange.{u}] (f : X ⟶ Y) [IsProper f]
    {A : CxSh.{_,u} (EtSite X)} (ha : A.BoundedBelow) (ht : A.IsTorsion)
    (y : Y.pt ℂ)
    {Z : Scheme} {j : Z ⟶ X} {g : Z ⟶ Sp ℂ} (sq : IsPullback j g f y.hom)
    (hc : (rel g complexBase).Compare ((EtSite.map j).pullCx A)) :
    ((Geom.bcArrow (absComm f) A).app y).Qiso := by
  -- topological face
  have tsq : TopCart
      ((absMap j).comp (inc g complexBase))
      (relMap g (Category.comp_id g) complexBase)
      (absMap f)
      ((absMap y.hom).comp (inc (𝟙 _) complexBase)) :=
    (inc_cart g (Category.comp_id g) complexBase).paste_horiz sq.topCart_pt
  have htbc := tsq.baseChange f.isProperMap_pt f.isSeparatedMap_pt (ha.pullCx (Arch X))
  have e : ((absMap y.hom).comp (inc (𝟙 _) complexBase)) (idAn complexBase) = y :=
    Scheme.pt.ext (Category.id_comp y.hom)
  refine e ▸ ?_
  refine htbc.at_horiz (h := absComm f) ?_ (idAn complexBase)

  -- composite square also factors as the étale face and
  -- the comparison face for the fiber
  have mf : Geom.BaseChange (relComm g (Category.comp_id g) complexBase)
      ((EtSite.map j).pullCx A) :=
    fun p => (Geom.qiso_bcArrow_app_iff _ (idAn_center complexBase p)
      (isStrictCenter_field _).etCenter).mpr hc
  refine ((EtProperBaseChange.bc sq ha ht).horiz mf).congr_horizontal ?_ ?_
  · rw [rel_eq, ← Geom.comp_assoc, ← absComm, Geom.comp_assoc]
  · rw [rel_eq, ← Geom.comp_assoc, ← absComm, Geom.comp_assoc]

end Arch

/-! ### Proof by dévissage -/

namespace Arch

lemma center_bijOn (π : X ⟶ S) [IsIntegralHom π]
    (s : S.pt ℂ) (hs : IsStrictCenter (toGeomPt s).center) :
    Set.BijOn (fun x : π.An s => (rel π s x).center) Set.univ (closedPoints X) :=
  (hs.bijOn π).comp (Set.bijOn_univ.mpr (liftEquiv π s).symm.bijective)

lemma finite_compare (π : X ⟶ Sp ℂ) [IsFinite π] {A : CxSh (EtSite X)}
    (ha : A.BoundedBelow) :
    (rel π complexBase).Compare A := by
  have hs := isStrictCenter_field (toGeomPt complexBase).center
  have hp := center_bijOn π complexBase hs
  have := IsTuft.of_integral π hs
  have hx : Finite X := Set.finite_univ_iff.mp (π.finite_preimage (Set.finite_univ))
  have : Finite (π.An complexBase) :=
    Finite.of_injective _ (Set.injOn_univ.mp hp.injOn)
  exact ((rel π complexBase).pullCxArrow A).rg_qiso_of_evals (I := π.An complexBase) id
    ha (ha.pullCx _) (fun _ => Cx.Hom.qiso_id)
    (fun _ => CxSh.tuft_finite _ hp) (CxSh.discrete_globalEval _)

open CategoryTheory.Limits

lemma finite_abs [EtProperBaseChange.{u}] (f : X ⟶ Y) [IsFinite f]
    {A : CxSh.{_,u} (EtSite X)} (ha : A.BoundedBelow) (ht : A.IsTorsion) :
    Geom.BaseChange (absComm f) A :=
  fun y => abs_at f ha ht y (IsPullback.of_hasPullback f y.hom)
    (finite_compare _ (ha.pullCx _))

section Curve

variable [ArtinCurve] [EtProperBaseChange.{0}]

/-- Testing comparison on a one-dimensional proper scheme
with normalizations: by finiteness and normality we reach smooth curves. -/
lemma compare_test (π : X ⟶ Sp ℂ) [IsProper π]
    (hd : topologicalKrullDim X ≤ 1)
    (x : X) (K : Type) [Field K] [Algebra (X.residueField x) K]
    [FiniteDimensional (X.residueField x) K]
    (p : ℕ) (hp : p.Prime) :
    (rel π complexBase).Compare
      (EtSite.test (residExtension x K).fromNormalization p) := by
  let f := residExtension x K
  let g := f.fromNormalization
  have he : (Sp.pre (f ≫ π)).EssFiniteType :=
    π.essFiniteType_of_residue x
  have : IsFinite g := f.finite_fromNormalization π he
  have : Smooth (g ≫ π) := f.smooth_fromNormalization_comp π he hd
  let A := CxSh.const (EtSite f.normalization) (Cx.single 0 (ZMod p))
  have ha : A.BoundedBelow := ⟨0, fun _ => Cx.single.isGE⟩
  have hk : A.KilledBy p := .of_scalar

  have bc := rel_of_abs g (π' := π) rfl complexBase ha
    (finite_abs g ha (hk.isTorsion hp.pos))
  exact (bc.compare_iff ha).mp (ArtinCurve.compare (g ≫ π)
    (g.dim_le_of_locallyQuasiFinite.trans hd) p hp)

lemma compare_curve [EtCompareDevissage.{u,0}]
    (π : X ⟶ Sp ℂ) [IsProper π]
    (hd : topologicalKrullDim X ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    Geom.CompareKilled.{_,_,u} (rel π complexBase) n := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  exact EtCompareDevissage.of_norm _ (TopSite.cohCompactSite _) hn
    (fun x K _ _ _ p hp _ => compare_test π hd x K p hp)

lemma abs_line [EtProperBaseChange.{u}] [EtCompareDevissage.{u,0}]
    {A : CxSh.{_,u} (EtSite (ProjectiveLine Y))} (ha : A.BoundedBelow)
    {n : ℕ} (hn : 0 < n) (hk : A.KilledBy n) :
    Geom.BaseChange (absComm (ProjectiveLine.π Y)) A := by
  intro y
  refine abs_at _ ha (hk.isTorsion hn) y (ProjectiveLine.isPullback_map y.hom)
    (compare_curve _ ?_ hn (ha.pullCx _) (hk.pull _))
  exact (PSpace.dim ℂ (Fin 2)).trans_le (by simp)

variable [EtProperBaseChange.{max 1 u}] [EtCompareDevissage.{max 1 u,0}]
  [EtCompareChow.{u,0}]

lemma compare_killed (π : X ⟶ Sp ℂ) [IsProper π]
    {n : ℕ} (hn : 0 < n) : Geom.CompareKilled.{_,_,u} (rel π complexBase) n :=
  EtCompareChow.chow.{u,0} hn (fun f _ => TopSite (f.An complexBase))
    (fun f _ => rel f complexBase)
    (fun _ _ => TopSite.cohCompactSite _)
    (fun _ ha _ => finite_compare (𝟙 _) ha)
    (fun g _ f _ => ⟨_, relComm (π' := f) g rfl complexBase, fun _ ha hk =>
      rel_of_abs _ rfl _ ha (finite_abs g ha (hk.isTorsion hn))⟩)
    (fun f _ => ⟨_, relComm (π' := f) (ProjectiveLine.π _) rfl complexBase, fun _ ha hk =>
      rel_of_abs _ rfl _ ha (abs_line ha hn hk)⟩)
    π

lemma compare_torsion [EtCompareDevissage.{u,0}] (π : X ⟶ Sp ℂ) [IsProper π] :
    Geom.CompareTorsion.{_,_,u} (rel π complexBase) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  exact EtCompareDevissage.of_killed _ (TopSite.cohCompactSite _)
    (fun _ hn => compare_killed.{u} π hn)

end Curve
end Arch

omit [EtaleAnFacts] in
theorem ArtinProper.assemblyStep
    [ArtinCurve] [EtProperBaseChange.{0}] [EtProperBaseChange.{u}]
    [EtProperBaseChange.{max 1 u}]
    [EtCompareDevissage.{max 1 u,0}] [EtCompareDevissage.{u,0}]
    [EtCompareChow.{u,0}] :
    ArtinProper.{u} := by
  constructor
  intro _ X Y f _ A ha ht y
  refine Arch.abs_at.{u} f ha ht y (IsPullback.of_hasPullback f y.hom) ?_
  refine Arch.compare_torsion.{u} _ (ha.pullCx _) ?_
  intro p
  exact ht _

end OAI.NumberTheory.Transcendence
