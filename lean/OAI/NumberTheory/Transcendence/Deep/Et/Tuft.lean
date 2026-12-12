module

public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Schemes integral over strictly local schemes

Such schemes are "tufts": compact, the closed points are profinite and
have a clopen neighborhood basis, and the local rings there are strictly
henselian. The latter implies that pointed étale neighborhoods are
dominated by clopen neighborhoods via spreading out.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open IsLocalRing

local instance : HasAffineProperty (@IsIntegralHom.{0}) (affineAnd RingHom.IsIntegral) :=
  IsIntegralHom.hasAffineProperty

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

/-- Compact scheme with profinite closed points, strictly local there. -/
class IsTuft (X : Scheme.{0}) : Prop extends CompactSpace X where
  basis : ∀ x ∈ closedPoints X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U
  strict : ∀ x ∈ closedPoints X, StrictHenselian (X.presheaf.stalk x)

section

/-! Spreading out a Spec stalk-based lift of a lfp map to a neighborhood,
using Mathlib's limit lemma. -/

open Opposite TopologicalSpace

universe u

lemma spread_stalk {X Y Z : Scheme.{u}} (x : X)
    (f : Y ⟶ Z) [LocallyOfFinitePresentation f] (g : X ⟶ Z)
    (a : Spec (X.presheaf.stalk x) ⟶ Y) (e : a ≫ f = X.fromSpecStalk x ≫ g) :
    ∃ (U : X.Opens) (h : x ∈ U) (b : (U : Scheme) ⟶ Y),
      U.fromSpecStalkOfMem x h ≫ b = a ∧ b ≫ f = U.ι ≫ g := by
  let F := (OpenNhds.inclusion x).op ⋙ X.presheaf
  let S := F.rightOp ⋙ Scheme.Spec
  let c : Cone S := Scheme.Spec.mapCone (coneRightOpOfCocone (colimit.cocone F))
  let hc : IsLimit c :=
    isLimitOfPreserves _ (isLimitConeRightOpOfCocone F (colimit.isColimit F))
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let i : OpenNhds x := ⟨U, hx⟩
  let D := Over.forget i ⋙ S
  have (j : Over i) : IsAffine (D.obj j) := inferInstanceAs (IsAffine (Spec _))
  have {j k : Over i} (p : j ⟶ k) : IsAffineHom (D.map p) := isAffineHom_of_isAffine _
  let p : S.obj i ⟶ Z := hU.fromSpec ≫ g
  let t : D ⟶ (Functor.const _).obj Z :=
    { app := fun j => S.map j.hom ≫ p
      naturality := fun j k r => by
        change S.map r.left ≫ S.map k.hom ≫ p = (S.map j.hom ≫ p) ≫ 𝟙 Z
        rw [← Category.assoc, ← S.map_comp, Over.w, Category.comp_id] }
  obtain ⟨j, d, hd, hd'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    D t f _ ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) a (by
      ext1; funext j
      change c.π.app j.left ≫ S.map j.hom ≫ p = a ≫ f
      rw [← Category.assoc]
      refine (congrArg (· ≫ p) (c.w j.hom)).trans (Eq.trans ?_ e.symm)
      change Spec.map (X.presheaf.germ U x hx) ≫ hU.fromSpec ≫ g = X.fromSpecStalk x ≫ g
      rw [← Category.assoc]
      exact congrArg (· ≫ g) (hU.fromSpecStalk_eq_fromSpecStalk hx))
  let V : X.Opens := j.left.1
  change Spec Γ(X, V) ⟶ Y at d
  refine ⟨V, j.left.2, V.toSpecΓ ≫ d, ?_, ?_⟩
  · rw [← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_toSpecΓ]
    exact hd
  · have vu : V ≤ U := leOfHom ((OpenNhds.inclusion _).map j.hom)
    change d ≫ f = Spec.map (X.presheaf.map (homOfLE vu).op) ≫ hU.fromSpec ≫ g at hd'
    rw [Category.assoc, hd', Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
    have e := (show IsAffineOpen U from hU).toSpecΓ_fromSpec_assoc g
    rw [e, Scheme.homOfLE_ι_assoc]

end

lemma IsStrictCenter.affine {a : Y} (ha : IsStrictCenter a) : IsAffine Y := by
  obtain ⟨_, _, _, e, -⟩ := (isStrictCenter_iff a).mp ha
  exact isAffine_of_isAffineHom e.inv

namespace IsTuft

section
variable {T : Type*} [TopologicalSpace T] [T0Space T] [CompactSpace T]

lemma all_of_closedPoints {U : Set T} (ho : IsOpen U) (h : closedPoints T ⊆ U)
    (x : T) : x ∈ U := by
  by_contra he
  obtain ⟨y, hy, hc⟩ := ho.isClosed_compl.exists_closed_singleton ⟨x, he⟩
  exact hy (h hc)

lemma closedCompact : IsCompact (closedPoints T) := by
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => all_of_closedPoints (isOpen_iUnion ho) h x)
  exact ⟨s, (Set.subset_univ _).trans hs⟩

end

open PrimeSpectrum

lemma of_ring [IsAffine X] (R : Type) [CommRing R] [StrictHenselian R]
    [Algebra R Γ(X, ⊤)] [Algebra.IsIntegral R Γ(X, ⊤)] :
    IsTuft X := by
  let h := isAffineOpen_top X
  let p (x : X) := h.primeIdealOf ⟨x, trivial⟩
  have pc x : h.fromSpec (p x) = x := h.fromSpec_primeIdealOf _
  have pm (x : X) (hx : x ∈ closedPoints X) : (p x).asIdeal.IsMaximal := by
    apply (isClosed_singleton_iff_isMaximal _).mp
    exact preimage_closedPoints_subset h.fromSpec.isOpenEmbedding.injective
      h.fromSpec.continuous (by change h.fromSpec (p x) ∈ closedPoints X; rwa [pc])
  constructor
  · intro x hx U ho hU
    have hcont : Continuous p :=
      h.fromSpec.isOpenEmbedding.isInducing.continuous_iff.mpr
        (continuous_id.congr fun x => (pc x).symm)
    obtain ⟨_, ⟨b, rfl⟩, hb, hb'⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p x ∈ h.fromSpec ⁻¹' U by change h.fromSpec (p x) ∈ U; rwa [pc])
      (ho.preimage h.fromSpec.continuous)
    obtain ⟨e, he, hd, he'⟩ := Hensel.idempotent_neighbor R b
    have hc := isClopen_basicOpen_of_mul_add e (1 - e)
      (by rw [mul_sub, mul_one, he.eq, sub_self]) (by abel)
    refine ⟨_, hc.preimage hcont, (he' _ (pm x hx)).not.mpr hb, ?_⟩
    intro y hy
    rw [← pc y]
    exact hb' (show b ∉ (p y).asIdeal from fun h => hy ((p y).asIdeal.mem_of_dvd hd h))
  · intro x hx
    have := pm x hx
    let := (X.presheaf.germ ⊤ x trivial).hom.toAlgebra
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (p x).asIdeal :=
      h.isLocalization_stalk _
    exact Hensel.strict_localization R (p x).asIdeal (X.presheaf.stalk x)

lemma of_integral (f : X ⟶ Y) [IsIntegralHom f]
    {a : Y} (ha : IsStrictCenter a) :
    IsTuft X := by
  have := ha.affine
  have := isAffine_of_isAffineHom f
  have := strict_of_center (ha.of_iso Y.isoSpec.hom)
  let := f.appTop.hom.toAlgebra
  have : Algebra.IsIntegral Γ(Y, ⊤) Γ(X, ⊤) :=
    algebraMap_isIntegral_iff.mp
      ((HasAffineProperty.iff_of_isAffine
        (P := @IsIntegralHom) (Q := affineAnd RingHom.IsIntegral)).mp
        (inferInstance : IsIntegralHom f)).2
  exact of_ring Γ(Y, ⊤)

lemma through [IsTuft X] (x : X.GeomPt) (hx : x.center ∈ closedPoints X)
    (f : Y ⟶ X) [Etale f] (t : x.Lift f) :
    ∃ (U : X.Opens) (_ : IsClosed (U : Set X)) (s : (U : Scheme) ⟶ Y), s ≫ f = U.ι ∧
      ∃ r : x.Lift U.ι, r.hom ≫ s = t.hom := by
  let p := x.hom (closedPoint x.Ω)
  have hp : p ∈ closedPoints X := by rw [show p = x.center from x.hom_apply _]; exact hx
  let q : Sp x.Ω ⟶ Spec (X.presheaf.stalk p) :=
    Spec.map (Scheme.stalkClosedPointTo x.hom)
  have hq : q ≫ X.fromSpecStalk p = x.hom := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  have := strict p hp
  have hs : IsStrictCenter (X := Spec (X.presheaf.stalk p)) (closedPoint (X.presheaf.stalk p)) :=
    isStrictCenter_closedPoint (X.presheaf.stalk p)
  obtain ⟨a, ha, hw⟩ := hs.exists_lift f
    (X.fromSpecStalk p) t.hom q (spMap_field_closed (Scheme.stalkClosedPointTo x.hom).hom _)
    (t.fac.trans hq.symm)
  obtain ⟨U, hU, b, hb, hb'⟩ := spread_stalk p f (𝟙 X) a (by rw [ha, Category.comp_id])
  rw [Category.comp_id] at hb'
  obtain ⟨V, hV, hVp, hVU⟩ := basis p hp _ U.isOpen hU
  let W : X.Opens := ⟨V, hV.isOpen⟩
  have le : W ≤ U := hVU
  refine ⟨W, hV.isClosed, X.homOfLE le ≫ b, ?_, ⟨q ≫ W.fromSpecStalkOfMem p hVp, ?_⟩, ?_⟩
  · rw [Category.assoc, hb', Scheme.homOfLE_ι]
  · rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hq]
  · change (q ≫ _) ≫ _ = _
    have ht : W.fromSpecStalkOfMem p hVp ≫ X.homOfLE le = U.fromSpecStalkOfMem p hU := by
      rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [Category.assoc, ← Category.assoc (W.fromSpecStalkOfMem p hVp), ht, hb]
    exact hw

end IsTuft

namespace IsStrictCenter

lemma closed_over (f : X ⟶ Y) [IsIntegralHom f]
    {a : Y} (ha : IsStrictCenter a) (x : X) (hx : f x = a) :
    x ∈ closedPoints X := by
  have := ha.affine
  have := isAffine_of_isAffineHom f
  have cf : Y.isoSpec.hom (f x) ∈ closedPoints _ := by
    rw [hx]
    exact (ha.of_iso Y.isoSpec.hom).isClosed
  rw [← Scheme.Hom.comp_apply, ← Scheme.isoSpec_hom_naturality,
    Scheme.Hom.comp_apply] at cf
  apply preimage_closedPoints_subset X.isoSpec.hom.homeomorph.injective
    X.isoSpec.hom.continuous
  let p : PrimeSpectrum Γ(X, ⊤) := X.isoSpec.hom x
  have hcm : (Ideal.comap f.appTop.hom p.asIdeal).IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp cf
  exact p.isClosed_singleton_iff_isMaximal.mpr
    (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
      ((HasAffineProperty.iff_of_isAffine
        (P := @IsIntegralHom) (Q := affineAnd RingHom.IsIntegral)).mp
        (inferInstance : IsIntegralHom f)).2 _ hcm)

private lemma field_ext {R : Type} [CommRing R] [StrictHenselian R]
    {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω]
    (f : R →+* K) (g : R →+* Ω) [IsLocalHom g]
    (hf : f.IsIntegral) : ∃! h : K →+* Ω, h.comp f = g := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R K := algebraMap_isIntegral_iff.mp hf
  have : IsLocalHom f := Hensel.localHom_of_integral (B := K) R
  let := (ResidueField.lift f).toAlgebra
  let := (ResidueField.lift g).toAlgebra
  have : IsScalarTower R (ResidueField R) K := .of_algebraMap_eq' rfl
  have := Algebra.IsIntegral.tower_top R (S := ResidueField R) (T := K)
  let h : K →ₐ[ResidueField R] Ω := IsAlgClosed.lift
  refine ⟨h.toRingHom, RingHom.ext (fun r => h.commutes (residue R r)), fun k hk => ?_⟩
  let k' : K →ₐ[ResidueField R] Ω :=
    { k with
      commutes' := fun t => by
        obtain ⟨r,rfl⟩ := residue_surjective t
        exact DFunLike.congr_fun hk r }
  exact congrArg AlgHom.toRingHom (Subsingleton.elim k' h)

variable {y : Y.GeomPt}

lemma liftField (hy : IsStrictCenter y.center) {K : Type} [Field K]
    (f : Sp K ⟶ Y) [IsIntegralHom f] :
    ∃! t : Sp y.Ω ⟶ Sp K, t ≫ f = y.hom := by
  obtain ⟨R, _, _, e, he⟩ := (isStrictCenter_iff _).mp hy
  let a := Sp.pre (f ≫ e.inv)
  let b := Sp.pre (y.hom ≫ e.inv)
  have ma : Sp.map a = _ := Sp.map_pre _
  have mb : Sp.map b = _ := Sp.map_pre _
  have bc : Sp.map b (closedPoint y.Ω) = closedPoint R := by
    erw [mb, Scheme.Hom.comp_apply, y.hom_apply, ← he, ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  have : IsLocalHom b := ((local_hom_TFAE b).out 1 5 rfl rfl).mpr
    (congrArg PrimeSpectrum.asIdeal bc)
  have ha : IsIntegralHom (Sp.map a) := by rw [ma]; infer_instance
  obtain ⟨h, hh, hu⟩ := field_ext a b (IsIntegralHom.SpecMap_iff.mp ha)
  change h.comp a = b at hh
  refine ⟨Sp.map h, ?_, fun t ht => ?_⟩
  · change Sp.map h ≫ f = _
    rw [← cancel_mono e.inv, Category.assoc, ← ma, ← mb, ← Sp.map_comp, hh]
  · rw [← Sp.map_pre t]
    exact congrArg Sp.map (hu _ (spMap_inj (by
      rw [Sp.map_comp, ma, mb, Sp.map_pre, ← Category.assoc, ht])))

lemma exists_residue_fac {K : Type} [Field K] (p : Sp K ⟶ X)
    {x : X} (hx : p (closedPoint K) = x) :
    ∃ g, g ≫ X.fromSpecResidueField x = p := by
  subst x
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X p⟩

lemma existsUnique_lift (hy : IsStrictCenter y.center)
    (f : X ⟶ Y) [IsIntegralHom f]
    (x : X) (hx : x ∈ closedPoints X) :
    ∃! t : y.Lift f, t.up.center = x := by
  let i : Sp (X.residueField x) ⟶ X := X.fromSpecResidueField x
  have : IsClosedImmersion i := .of_isPreimmersion _ (by
    dsimp only [i]
    rw [X.range_fromSpecResidueField]; exact hx)
  obtain ⟨h, hh, hu⟩ := hy.liftField (i ≫ f)
  refine ⟨⟨h ≫ i, (Category.assoc ..).trans hh⟩,
    (Scheme.Hom.comp_apply (f := h) (g := i) (x := default)).trans (X.fromSpecResidueField_apply ..),
    fun t ht => OverPoint.Lift.ext ?_⟩
  have he : t.hom (closedPoint y.Ω) = x := (t.up.hom_apply _).trans ht
  obtain ⟨g, hg⟩ := exists_residue_fac t.hom he
  change g ≫ i = t.hom at hg
  exact hg.symm.trans (congrArg (· ≫ i) (hu g (by
    change g ≫ i ≫ f = _
    rw [← Category.assoc, hg]; exact t.fac)))

lemma lifted_closed (hy : IsStrictCenter y.center)
    {f : X ⟶ Y} [IsIntegralHom f] (t : y.Lift f) :
    t.up.center ∈ closedPoints X :=
  hy.closed_over _ _ t.apply_center_up

lemma bijOn (hy : IsStrictCenter y.center)
    (f : X ⟶ Y) [IsIntegralHom f] :
    Set.BijOn (fun t : y.Lift f => t.up.center) Set.univ (closedPoints X) :=
  ⟨fun t _ => hy.lifted_closed t,
    fun _ _ t' _ e => (hy.existsUnique_lift f _ (hy.lifted_closed t')).unique e rfl,
    fun x hx => let ⟨t,e,_⟩ := hy.existsUnique_lift f x hx; ⟨t, trivial, e⟩⟩

end IsStrictCenter

end OAI.NumberTheory.Transcendence
