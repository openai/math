module

public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.Special
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Deep.PBC.DevSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
import OAI.NumberTheory.Transcendence.Geo.Topos.FiberPresentation
import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Geo.Topos.GodColumns
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Vanishing on the special fiber

Here we use the geometric lemmas on the special fiber to prove acyclicity,
completing the key calculation of our approach to proper base change.
We also prove Nisnevich MV for étale cohomology and relate degree zero
with locally constant functions.

* `Et.shortExact_nis`, `Et.isCart_nis` use Godement product shapes.
* `Et.lcEquiv` identifies degree zero, compatibly with pull and constant classes.
* `AICCover.qiso`: acyclic if connected and as in `Special`. Use MV for
  a good pair. Vanishing of a higher class is detected on the two opens,
  by induction on degree or by the good-pair property in degree zero.
  This lets us use our geometric binary induction principle, starting
  with vanishing locally (continuity, with strictly henselian local rings).
* Specialization from a strictly local base to its residue field, on the
  projective line. Via dévissage and integral BC it suffices to compare
  on normalizations with constant coefficients. Both sides then have
  acyclic augmentations (the hard part being the special fiber, as above).
* `LineSpecialization`: extend to an arbitrary geometric closed point.
  The extension of fields is handled via continuity, factoring through
  valuation rings and using specialization to their residue fields
  (algebraic over the ground field, thus purely inseparable). Specifically
  we use a presentation as union of finite type subalgebras, and factor
  each map from such a subalgebra through such a valuation ring.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Function

universe u
variable {X Y Z W : Scheme.{0}} (A : Type u) [AddCommGroup A]

namespace EtSite


lemma excises {i : Z ⟶ X} {f : Y ⟶ X} {g : W ⟶ Z} {j : W ⟶ Y} [Mono i] [Mono j]
    (sq : IsPullback g j i f) (he : ExcisionOnPoints i f) :
    Excises (map g) (map j) (map i) (map f) where
  comm w := congrArg (fun t => t.pt w) (cart sq).symm
  mono := injective_map i
  mono' := injective_map j
  pull := by
    rintro ⟨K,z⟩ ⟨L,y⟩ e
    obtain rfl : K = L := congrArg OverPoint.idx e
    obtain ⟨w, a, b⟩ := sq.exists_lift z y (eq_of_heq (OverPoint.mk.inj e).2)
    exact ⟨⟨K,w⟩, congrArg _ a, congrArg _ b⟩
  lifts := by
    rintro ⟨K,x⟩ hx
    obtain ⟨y,a,b⟩ := he (K := K.carrier) ⟨x⟩ (by
      rintro ⟨z,e⟩; exact hx ⟨⟨K,z.hom⟩, congrArg _ (congrArg Scheme.pt.hom e)⟩)
    refine ⟨⟨K,y.hom⟩, congrArg _ (congrArg Scheme.pt.hom a), ?_⟩
    rintro ⟨L,y'⟩ e
    obtain rfl : L = K := congrArg OverPoint.idx e
    exact congrArg _ (congrArg Scheme.pt.hom (b ⟨y'⟩ (Scheme.pt.ext (eq_of_heq (OverPoint.mk.inj e).2))))

end EtSite

namespace Et
open EtSite


public theorem shortExact_nis {i : Z ⟶ X} {f : Y ⟶ X} {g : W ⟶ Z} {j : W ⟶ Y}
    (sq : IsPullback g j i f) (he : IsNisExcision i f) :
    Cx.ShortExact (Cx.prod.lift (pull A i) (pull A f))
      (Cx.MV.diff (pull A g) (pull A j)) := by
  have := he.openImm
  have := he.etale
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq he.openImm
  have h {S T : Scheme.{0}} (a : S ⟶ T) :
      (CxSh.Arrow.const (map a) (.id (Cx.single 0 A))).IsPull :=
    fun _ _ => bijective_id
  unfold pull
  apply CxSh.Arrow.shortExact_rg
  · exact congrArg (fun t => CxSh.Arrow.const t (.id (Cx.single 0 A))) (cart sq).symm
  · exact excises sq he.lifts
  · exact (h i).dataMap_etale i rfl
  · exact fun y _ => (h f).dataMap_etale f rfl y
  · exact (h j).dataMap_etale j rfl


public theorem isCart_nis {i : Z ⟶ X} {f : Y ⟶ X} {g : W ⟶ Z} {j : W ⟶ Y}
    (sq : IsPullback g j i f) (he : IsNisExcision i f) :
    Cx.IsCart (pull A i) (pull A f) (pull A g) (pull A j) :=
  .of_shortExact (shortExact_nis A sq he)

/-! ## Degree zero -/

attribute [local irreducible] CxSh.Arrow.rg


def lcSec : LocallyConstant X A ≃+ (coeff A X).globalCx.E 0 where
  toEquiv :=
    (LocallyConstant.congrRight (⟨Cx.single.mk 0, Cx.single.val, fun _ => rfl, fun _ => rfl⟩ :
      A ≃ ((Cx.single 0 A).E 0))).trans (constGlobalEquiv X)
  map_add' _ _ := rfl

lemma cyc (x : (coeff A X).globalCx.E 0) : (coeff A X).globalCx.Cycle x := rfl

def lcSecH : LocallyConstant X A ≃+ (coeff A X).globalCx.H 0 := by
  let f : (coeff A X).globalCx.E 0 →+ (coeff A X).globalCx.H 0 :=
    ⟨⟨(coeff A X).globalCx.cl, Cx.cl_zero⟩, fun x y => Cx.cl_add (cyc A x) (cyc A y)⟩
  refine (lcSec A).trans (AddEquiv.ofBijective f ⟨fun x y h => ?_, fun z => ?_⟩)
  · obtain ⟨_,e⟩ := (Cx.cl_eq_cl (cyc A x) (cyc A y)).mp h
    exact sub_eq_zero.mp e.symm
  · obtain ⟨x, -, h⟩ := Cx.cl_surj z
    exact ⟨x, h⟩

variable (X) in
public def lcEquiv : LocallyConstant X A ≃+ cohom A X 0 :=
  (lcSecH A).trans (AddEquiv.ofBijective _ (CxSh.intoRsections_bijective_H (coeff_isGE A X)))

variable {A}

lemma lcEq (x : LocallyConstant X A) :
    lcEquiv X A x = (coeff A X).intoRsections.H 0 ((coeff A X).globalCx.cl (lcSec A x)) :=
  rfl


public theorem pull_lcEquiv (f : X ⟶ Y) (x : LocallyConstant Y A) :
    (pull A f).H 0 (lcEquiv Y A x) =
      lcEquiv X A (x.comap ⟨f, f.continuous⟩) := by
  rw [lcEq, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, pull,
    ← CxSh.Arrow.intoRsections, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    Cx.Hom.H_cl _ (cyc A _), lcEq]
  rfl

public theorem lcEquiv_const (x : A) :
    lcEquiv X A (.const _ x) = constClass X x := by
  rw [lcEq, Cx.Hom.H_cl _ (cyc A _), ← cl_aug]
  rfl


variable (A X)

public theorem bijective_constClass [ConnectedSpace X] :
    Bijective (constClass X (A := A)) := by
  rw [show ⇑(constClass X (A := A)) = lcEquiv X A ∘ LocallyConstant.const X from
    funext fun _ => (lcEquiv_const _).symm]
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact (lcEquiv X A).bijective.comp ⟨fun _ _ e => DFunLike.congr_fun e x,
    fun f => ⟨f x, LocallyConstant.ext fun _ =>
      f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _⟩⟩

public theorem bijective_augMap_H_zero [ConnectedSpace X] :
    Bijective ((augMap X A).H 0) :=
  Bijective.of_comp_iff _ (Cx.single.HEquiv 0 A).symm.bijective |>.mp (bijective_constClass X A)


public theorem augMap_qiso_of_vanish [ConnectedSpace X]
    (h : ∀ i, 0 < i → Subsingleton (cohom A X i)) :
    (augMap X A).Qiso := by
  intro i
  obtain rfl|hi := eq_or_ne i 0
  · exact bijective_augMap_H_zero X A
  refine ⟨augMap_H_injective _ _, fun x => ⟨0, ?_⟩⟩
  rcases hi.lt_or_gt with hi|hi
  · have := (coeff_isGE A X).Rsections i hi
    exact Subsingleton.elim ..
  · exact (h i hi).elim ..

theorem cohom_strict {a : X} (h : IsStrictCenter a) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (cohom A X i) := by
  have : Subsingleton ((Cx.single 0 A).E i) := Cx.single.subsingleton hi
  exact (augMap_qiso A h i).2.subsingleton

public theorem cohom_empty [IsEmpty X] (i : ℤ) : Subsingleton (cohom A X i) := by
  have : Subsingleton ((cochain A X).E i) :=
    ⟨fun _ _ => CxSh.section_ext fun (x : X.GeomPt) => isEmptyElim x.center⟩
  infer_instance

variable {A X}

lemma pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) {i} (x : cohom A Z i) :
    (pull A f).H i ((pull A g).H i x) = (pull A (f ≫ g)).H i x := by
  rw [pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

end Et

namespace Deep.PBC

open Et Spread

attribute [local irreducible] CxSh.Arrow.rg


/-! ## Local vanishing -/

lemma strict_aic {R : Type} [CommRing R] [IsLocalRing R] (h : IsAIC R) :
    StrictHenselian R := by
  have := h.henselianLocalRing
  have := h.residueField
  exact ⟨inferInstance⟩

variable {A} {i : ℤ}

section
open RingTower

variable {R : Type} [CommRing R]
variable [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]


abbrev principal (r : R) : Sp (Localization.Away r) ⟶ Sp R := Sp.map (algebraMap R _)

lemma dies (h : IsAIC R) (hi : i ≠ 0) (x : cohom A (Sp R) i)
    (P : Ideal R) [P.IsPrime] :
    ∃ r ∉ P, (pull A (principal r)).H i x = 0 := by
  let T := (localize P.primeCompl (Localization.AtPrime P)).spec
  have := strict_aic (h.localization P.primeCompl (Localization.AtPrime P))
  have he : Subsingleton (cohom A (T.obj ⊤) i) :=
    cohom_strict _ A (isStrictCenter_closedPoint (Localization.AtPrime P)) hi
  let b : Denom P.primeCompl := ⊥
  obtain ⟨⟨j,hj⟩, hbj, e⟩ := (isHColim T A i).eq (i := ⟨↑b, WithTop.coe_ne_top⟩)
    (x := (pull A (principal b.val)).H i x) (y := 0) (he.elim ..)
  obtain ⟨d,rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  have u : IsUnit (algebraMap R (Localization.Away d.val) b.val) := by
    change IsUnit (algebraMap _ _ 1); simp
  let m : Sp (Localization.Away d.val) ⟶ Sp (Localization.Away b.val) :=
    Sp.map (IsLocalization.Away.lift b.val u)
  have w : m ≫ principal b.val = principal d.val := by
    unfold m principal
    rw [← Sp.map_comp]
    congr 1
    ext t
    exact IsLocalization.Away.lift_eq (S := Localization.Away b.val) b.val u t
  change (pull A m).H i ((pull A (principal b.val)).H i x) = (pull A m).H i 0 at e
  rw [pull_pull, w, map_zero] at e
  exact ⟨_, d.property, e⟩


lemma dies_open {L : X.Opens} (h : AffineAIC L) (hi : i ≠ 0) (x : cohom A L i)
    (z : X) (hz : z ∈ L) :
    ∃ (U : X.Opens) (e : U ≤ L), z ∈ U ∧ (pull A (X.homOfLE e)).H i x = 0 := by
  let z' : (L : Scheme) := ⟨z,hz⟩
  let f : Sp Γ(X, L) ≅ (L : Scheme) := h.1.isoSpec.symm
  let q : PrimeSpectrum Γ(X, L) := f.inv z'
  obtain ⟨r,hr,e⟩ := dies h.2 hi ((pull A f.hom).H i x) q.asIdeal
  have : IsOpenImmersion (principal r) := by unfold principal Sp.map; infer_instance
  let j := principal r ≫ f.hom ≫ L.ι
  refine ⟨j.opensRange, ?_, ?_, ?_⟩
  · rintro _ ⟨w,rfl⟩
    exact (f.hom (principal r w)).2
  · have hw : q ∈ Set.range (principal r) :=
      (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm.subset hr
    obtain ⟨w,hw⟩ := hw
    refine ⟨w, ?_⟩
    change L.ι (f.hom (principal r w)) = L.ι z'
    rw [hw]
    simp [q]
  · have w (h : j.opensRange ≤ L) :
        X.homOfLE h = j.isoOpensRange.inv ≫ principal r ≫ f.hom := by
      rw [← cancel_mono L.ι, X.homOfLE_ι, Category.assoc, Category.assoc]
      exact j.isoOpensRange_inv_comp.symm
    rw [w, ← pull_pull, ← pull_pull (principal r), e, map_zero]

end

/-! ## Binary induction -/

variable {p : ℕ} {U V : X.Opens}

abbrev restrict (h : U ≤ V) := (pull A (X.homOfLE h)).H i


lemma restrict_restrict {L : X.Opens} (h : U ≤ V) (k : V ≤ L) (x : cohom A L i) :
    restrict h (restrict k x) = restrict (h.trans k) x := by
  unfold restrict
  rw [pull_pull, X.homOfLE_homOfLE]

local notation "H" p:arg " (" U ") " i:arg => cohom (ZMod p) (U : Scheme.Opens _) i

lemma GoodPair.detect (h : GoodPair p U V) {j} (e : j + 1 = i)
    (ih : j ≠ 0 → Subsingleton (H p (U ⊓ V) j))
    (x : H p (U ⊔ V) i) (hx : restrict (le_sup_left : U ≤ U ⊔ V) x = 0)
    (hy : restrict le_sup_right x = 0) : x = 0 := by
  have m := isCart_nis (ZMod p)
    (isPullback_opens_inf_le le_sup_left le_sup_right) (IsOpenExcision.union U V).isNisExcision
  obtain ⟨z,rfl⟩ := (m.left_exact e x).mp ⟨hx,hy⟩
  apply (m.right_exact e z).mpr
  obtain rfl|hj := eq_or_ne j 0
  · obtain ⟨z,rfl⟩ := (lcEquiv ..).surjective z
    obtain ⟨a,b,hz⟩ := h.split z
    refine ⟨lcEquiv _ _ a, -lcEquiv _ _ b, ?_⟩
    rw [map_neg, sub_neg_eq_add, pull_lcEquiv, pull_lcEquiv, ← map_add]
    exact congrArg _ (LocallyConstant.ext hz).symm
  · exact ⟨0, 0, (ih hj).elim ..⟩


variable [Fact p.Prime] [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]

lemma affine_vanish {L : X.Opens} (h : AffineAIC L) (hi : 0 < i) :
    Subsingleton (H p (L) i) := by
  have : IsEmpty ((⊥ : X.Opens) : Scheme) := ⟨fun z => z.2⟩
  induction d : i.toNat using Nat.strong_induction_on generalizing i L with
  | h _ ih =>
    refine subsingleton_of_forall_eq 0 fun x => ?_
    let P (U : X.Opens) := ∃ k : U ≤ L, restrict k x = 0
    have g : Induction p L P := {
      bot := ⟨bot_le, (cohom_empty _ _ _).elim ..⟩
      mono := by
        rintro _ _ l ⟨k,hk⟩
        exact ⟨l.trans k, by rw [← restrict_restrict l k, hk, map_zero]⟩
      loc := by
        intro z hz
        obtain ⟨U, k, hz, hk⟩ := dies_open h hi.ne' x z hz
        exact ⟨U, hz, k, hk⟩
      sup := by
        rintro U V h k ⟨_, hu⟩ ⟨_, hv⟩
        refine ⟨k, h.detect (sub_add_cancel i 1) (fun hj => ?_) _
          ((restrict_restrict ..).trans hu) ((restrict_restrict ..).trans hv)⟩
        exact ih _ (by omega) h.2.2.1 (by omega) rfl }
    obtain ⟨k,hk⟩ := g.run h le_rfl
    unfold restrict at hk
    rw [show X.homOfLE k = 𝟙 _ by simp, pull_id, Cx.Hom.id_H] at hk
    exact hk


public theorem AICCover.vanish (h : AICCover p X) (hi : 0 < i) :
    Subsingleton (cohom (ZMod p) X i) := by
  have hs : Subsingleton (H p ((⊤ : X.Opens)) i) := by
    obtain ⟨U, V, e, g⟩ := h.exists_good
    rw [← e]
    refine subsingleton_of_forall_eq 0 fun x => g.detect (sub_add_cancel i 1)
      (fun _ => affine_vanish g.2.2.1 (by omega)) x
      ((affine_vanish g.1 hi).elim ..) ((affine_vanish g.2.1 hi).elim ..)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hz : (pull (ZMod p) (⊤ : X.Opens).ι).H i x = 0 := hs.elim ..
  have : IsIso (⊤ : X.Opens).ι :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, ⟨fun x => ⟨⟨x,trivial⟩, rfl⟩⟩⟩
  have hz' := congrArg ((pull (ZMod p) (inv (⊤ : X.Opens).ι)).H i) hz
  rw [pull_pull, IsIso.inv_hom_id, pull_id, Cx.Hom.id_H, map_zero] at hz'
  exact hz'

public theorem AICCover.qiso (h : AICCover p X) [ConnectedSpace X] :
    (augMap X (ZMod p)).Qiso :=
  augMap_qiso_of_vanish _ _ fun _ => h.vanish


end Deep.PBC

namespace Deep.PBC

/-! ## Specialization for the projective line -/

open ProjectiveLine Limits Et Spread IsLocalRing

-- comparison property
abbrev LineCompare (f : X ⟶ Y) :=
  Geom.CompareTorsion.{_,_,u} (EtSite.map (map f))


def ResidueCompare : Prop :=
  ∀ (R : Type) [CommRing R] [StrictHenselian R], LineCompare.{u} (Sp.map (residue R))

section
variable [StrictIntegral] [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]
  [EtIntegralBC.{0}]
  {R : Type} [CommRing R] [StrictHenselian R]

lemma residue_test (x : (ProjectiveLine (Sp R)).GeomPt) (p : ℕ) [Fact p.Prime] :
    (EtSite.map (map (Sp.map (residue R)))).Compare (EtSite.test x.hom p) := by
  apply (test_geom_norm _ x.hom p).mpr
  let i := map (Sp.map (residue R))
  have sq := IsPullback.of_hasPullback x.hom.fromNormalization i
  have bd := (coeff_isGE (ZMod p) x.hom.normalization).boundedBelow
  apply ((EtIntegralBC.bc sq bd).compare_iff bd).mp
  apply (Geom.Compare.iff_arrow (CxSh.Arrow.const _ (.id _)) rfl
    (fun _ _ => bijective_id)).mpr
  change (pull (ZMod p) (pullback.fst _ i)).Qiso
  apply (augMap_normalization (ZMod p) x.hom).cancel_right
  rw [pull_augMap]
  obtain ⟨hc,h⟩ := special_normalization (by
      intro T _ _ b hb
      let := b.toAlgebra
      have : Algebra.IsIntegral R T := ⟨hb⟩
      have := StrictIntegral.domain (R := R) (B := T)
      infer_instance) p x.hom (sq.paste_vert (isPullback_map _))
  exact h.qiso


lemma residueCompare [EtCompareDevissage.{u,1}]
    [SiteTower.Continuity.{1,1,max 1 u,max 1 u,max 1 u}]
    [SiteTower.Continuity.{1,1,0,u,u}] :
    ResidueCompare.{u} := by
  intro R _ _
  have : CompactSpace (ProjectiveLine (Sp R)) :=
    (quasiCompact_iff_compactSpace (π _)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (π (Sp R))
  have : CompactSpace (ProjectiveLine (Sp (ResidueField R))) :=
    (quasiCompact_iff_compactSpace (π _)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (π (Sp (ResidueField R)))
  refine EtCompareDevissage.of_killed _ (EtSite.cohCompactSite.{0,u} _) fun _ hn =>
    EtCompareDevissage.of_point _ (EtSite.cohCompactSite.{max 1 u,max 1 u} _) hn
      fun x p hp _ => ?_
  have : Fact p.Prime := ⟨hp⟩
  exact residue_test x p

end

lemma LineCompare.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : LineCompare.{u} f)
    (hg : LineCompare.{u} g) : LineCompare.{u} (f ≫ g) := by
  intro A ha ht
  rw [map_comp, EtSite.map_comp]
  exact (hg ha ht).comp (hf (ha.pullCx _) (fun _ => ht _))


lemma LineCompare.cancel {f : X ⟶ Y} {g : Y ⟶ Z} (hf : LineCompare.{u} f)
    (h : LineCompare.{u} (f ≫ g)) : LineCompare.{u} g := by
  intro A ha ht
  have h := h ha ht
  rw [map_comp, EtSite.map_comp] at h
  exact Geom.Compare.cancel_right (hf (ha.pullCx _) (fun _ => ht _)) h

lemma line_univ [EtIntegralBC.{u}] (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [AlgebraicGeometry.Surjective f] :
    LineCompare.{u} f := by
  have sq := (isPullback_map f).flip
  have : IsIntegralHom (map f) :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq inferInstance
  have : UniversallyInjective (map f) :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) sq inferInstance
  have : AlgebraicGeometry.Surjective (map f) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq inferInstance
  exact fun _ h _ => EtIntegralBC.compare _ h


section Continuity
universe v w a b
open SiteTower CxSh.Arrow

attribute [local irreducible] CxSh.Arrow.rg

lemma rg_comp_H {S : Site} {T : Site} {R : Site} {A : CxSh S} {B : CxSh T}
    {D : CxSh R} (s : A.Arrow B) (t : B.Arrow D) (n) (x) :
    t.rg.H n (s.rg.H n x) = (t.comp s).rg.H n x := by
  rw [rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

lemma via {S : Site} {T : Site} {R : Site} {A : CxSh S} {B : CxSh T} {D : CxSh R}
    (s : A.Arrow B) (t : B.Arrow D) (hs : s.IsPull)
    {M : Site} (f : Geom M T) (g : Geom R M) (e : f.comp g = t.base)
    (hf : (s.base.comp f).Compare A) (n : ℤ) :
    Injective (s.rg.H n) ∧
      ∀ x, ∃ y, (t.comp s).rg.H n y = t.rg.H n x := by
  have h := hf.arrow ((f.pullCxArrow B).comp s) rfl
    ((f.isPull_pullCxArrow B).comp hs) n
  refine ⟨fun x y he => h.1 ?_, fun x => ?_⟩
  · rw [← rg_comp_H, ← rg_comp_H, he]
  obtain ⟨y,hy⟩ := h.2 ((f.pullCxArrow B).rg.H n x)
  refine ⟨y, ?_⟩
  rw [← (f.isPull_pullCxArrow B).factor_comp t g e.symm, CxSh.Arrow.comp_assoc, ← rg_comp_H,
    hy, rg_comp_H]

lemma compare_via {I : Type*} [Preorder I] [Nonempty I]
    {T : SiteTower I} {S : Site} {k : Geom T.tip S}
    (e : T.Based k) (hc : IsContinuous.{_,_,_,a,a} T)
    {A : CxSh.{_,a} S} (hA : A.BoundedBelow)
    (fac : ∀ i, ∃ (M : Site.{b}) (f : Geom M (T.obj i)) (g : Geom T.tip M),
      f.comp g = T.proj i ∧ ((e.base i).comp f).Compare A) :
    k.Compare A := by
  intro n
  let t := k.pullCxArrow A
  have h := Based.isHColim t e hc hA (hA.pullCx k) (fun _ => Cx.Hom.qiso_id) n
  constructor
  · intro x y he
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨j, _, w⟩ := h.eq (i := i) (x := ((e.base i).pullCxArrow A).rg.H n x)
      (y := ((e.base i).pullCxArrow A).rg.H n y) (by
        rw [rg_comp_H, rg_comp_H, Based.proj_comp]; exact he)
    obtain ⟨_, f, g, fg, hf⟩ := fac j
    apply (via _ (Based.projArrow t e j) ((e.base j).isPull_pullCxArrow A)
      f g fg hf n).1
    rwa [rg_comp_H, rg_comp_H, Based.step_comp] at w
  · intro x
    obtain ⟨i,y,rfl⟩ := h.surj x
    obtain ⟨_, f, g, fg, hf⟩ := fac i
    obtain ⟨z,w⟩ := (via _ (Based.projArrow t e i) ((e.base i).isPull_pullCxArrow A)
      f g fg hf n).2 y
    rw [Based.proj_comp] at w
    exact ⟨z,w⟩

variable {I : Type} [Preorder I]

abbrev line (T : Tower I) : Tower I where
  obj i := ProjectiveLine (T.obj i)
  map h := ProjectiveLine.map (T.map h)
  map_refl i := by rw [T.map_refl, ProjectiveLine.map_id]
  map_comp _ _ := by rw [← ProjectiveLine.map_comp, T.map_comp]

abbrev el (f : X ⟶ Y) := EtSite.map (ProjectiveLine.map f)

lemma el_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    el (f ≫ g) = (el g).comp (el f) := by
  unfold el
  rw [ProjectiveLine.map_comp, EtSite.map_comp]

variable [OrderTop I] [Stages I]


lemma line_via [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]
    (T : Tower I) [T.Good] (d : T.obj ⊤ ⟶ X) (k : ∀ i : Stage I, T.obj i ⟶ X)
    (step : ∀ {i j : Stage I} (h : i ≤ j), T.map h ≫ k i = k j)
    (proj : ∀ i, T.map le_top ≫ k i = d)
    (fac : ∀ i : Stage I, ∃ (M : Scheme.{0}) (f : M ⟶ T.obj i) (g : T.obj ⊤ ⟶ M),
      g ≫ f = T.map le_top ∧ LineCompare.{u} (f ≫ k i)) :
    LineCompare.{u} d := by
  have cart : (line T).Cartesian T (fun i => π _) := by
    intro i j h
    exact isPullback_map (T.map h)
  have : (line T).Good := cart.good_of_qcqs (fun _ => inferInstance) (fun _ => inferInstance)
  let e : (line T).et.Based (el d) := {
    base i := el (k i)
    step h := (el_comp (T.map h) _).symm.trans (congrArg el (step h))
    proj i := (el_comp (T.map le_top) _).symm.trans (congrArg el (proj i)) }
  intro A ha ht
  refine compare_via e (line T).continuous_et ha fun i => ?_
  obtain ⟨M,f,g,w,h⟩ := fac i
  refine ⟨_, el f, el g, (el_comp g f).symm.trans (congrArg el w), ?_⟩
  rw [show e.base i = el (k i) from rfl, ← el_comp]
  exact h ha ht

end Continuity


/-! ## Interpolating by valuation rings -/

variable {k Ω : Type} [Field k] [Field Ω]

lemma strict_valuation [IsAlgClosed Ω] (V : ValuationSubring Ω) :
    StrictHenselian V :=
  strict_aic (IsAIC.of_isIntegrallyClosedIn ((IsAIC.iff_isAlgClosed Ω).mpr inferInstance))

lemma radicial [Algebra k Ω] [IsPurelyInseparable k Ω] :
    UniversallyInjective (Sp.map (algebraMap k Ω)) := by
  apply ((tfae_universallyInjective _).out 1 2).mpr
  intro K _ f g e
  change Sp K ⟶ Sp Ω at f g
  rw [← Sp.map_pre f, ← Sp.map_pre g]
  apply congrArg _
  apply IsPurelyInseparable.injective_comp_algebraMap k Ω K
  apply spMap_inj
  simp only [Sp.map_comp, Sp.map_pre]
  exact e

variable [IsSepClosed k] [EtIntegralBC.{u}]

lemma line_alg (f : k →+* Ω) (g : Ω →+* AlgebraicClosure k)
    (e : g.comp f = algebraMap k _) :
    LineCompare.{u} (Sp.map f) := by
  let := f.toAlgebra
  let G : Ω →ₐ[k] AlgebraicClosure k := ⟨g, DFunLike.congr_fun e⟩
  have : Algebra.IsAlgebraic k Ω := Algebra.IsAlgebraic.of_injective G G.injective
  have : IsPurelyInseparable k Ω := by infer_instance
  change LineCompare (Sp.map (algebraMap k Ω))
  have : IsIntegralHom (Sp.map (algebraMap k Ω)) :=
    IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := k))
  have : AlgebraicGeometry.Surjective (Sp.map (algebraMap k Ω)) :=
    ⟨fun _ => ⟨default, Subsingleton.elim ..⟩⟩
  have := radicial (k := k) (Ω := Ω)
  exact line_univ _


variable (hres : ResidueCompare.{u})
include hres

lemma line_local {R : Type} [CommRing R] [StrictHenselian R] (a : k →+* R)
    (b : R →+* AlgebraicClosure k) [IsLocalHom b]
    (e : b.comp a = algebraMap k _) :
    LineCompare.{u} (Sp.map a) := by
  apply LineCompare.cancel (hres R)
  rw [← Sp.map_comp]
  apply line_alg _ (ResidueField.lift b)
  rw [← e, ← RingHom.comp_assoc]
  rfl

variable [IsAlgClosed Ω]

lemma interpolates {D : Type} [CommRing D] [Nontrivial D] [Algebra k D]
    [Algebra.FiniteType k D] (i : D →+* Ω) (hi : Injective i) :
    ∃ (M : Scheme.{0}) (f : M ⟶ Sp D) (g : Sp Ω ⟶ M),
      g ≫ f = Sp.map i ∧ LineCompare.{u} (f ≫ Sp.map (algebraMap k D)) := by
  obtain ⟨a⟩ := (RZ.Place.nonempty_algHom : Nonempty (D →ₐ[k] AlgebraicClosure k))
  obtain ⟨p,h⟩ := RZ.Place.exists_maps_of_injective i a.toRingHom hi
  let j : D →+* p.dom := i.codRestrict _ (fun x => (h x).mem)
  refine ⟨_, Sp.map j, Sp.map p.dom.subtype, ?_, ?_⟩
  · rw [← Sp.map_comp]; rfl
  rw [← Sp.map_comp]
  have := strict_valuation p.dom
  apply line_local hres _ p.toHom
  ext x
  exact ((p.maps_toHom _).unique (h _)).trans (a.commutes x)


variable [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]

lemma line_field (a : k →+* Ω) :
    LineCompare.{u} (Sp.map a) := by
  let := a.toAlgebra
  let T := (RingTower.fg k Ω).spec
  let v : ∀ i, T.obj i ⟶ Sp k := fun i => WithTop.recTopCoe (Sp.map a)
    (fun s => Sp.map (algebraMap k (Algebra.adjoin k (s : Set Ω)))) i
  refine line_via T _ (fun i => v i.1) ?_ ?_ ?_
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ h
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp hj
    have e : Algebra.adjoin k (i : Set Ω) ≤ Algebra.adjoin k (j : Set Ω) :=
      Algebra.adjoin_mono (Finset.coe_subset.mpr (WithTop.coe_le_coe.mp h))
    exact (Sp.map_comp (Subalgebra.inclusion e).toRingHom (algebraMap k _)).symm
  · rintro ⟨i,hi⟩
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    exact (Sp.map_comp (Algebra.adjoin k (i : Set Ω)).val.toRingHom (algebraMap k _)).symm
  · rintro ⟨i,hi⟩
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    have := RingTower.finiteType_fg k Ω i
    exact interpolates (k := k) hres _ (Subtype.val_injective (p := (· ∈ Algebra.adjoin k (i : Set Ω))))


lemma line_geom_spec {R : Type} [CommRing R] [StrictHenselian R] (x : Sp Ω ⟶ Sp R)
    (hx : x default = closedPoint R) :
    LineCompare.{u} x := by
  rw [← Sp.map_pre x] at hx ⊢
  have : IsLocalHom (Sp.pre x) := by
    constructor
    intro a ha
    by_contra h
    have hm : a ∈ ((Sp.map (Sp.pre x) default) : PrimeSpectrum R).asIdeal := by
      rw [hx]; exact h
    exact (default : Sp Ω).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hm ha)
  have := StrictHenselian.sepClosed (R := R)
  let f := ResidueField.lift (Sp.pre x)
  rw [show Sp.pre x = f.comp (residue R) from rfl, Sp.map_comp]
  exact (line_field hres f).comp (hres R)

lemma line_geom (x : Sp Ω ⟶ X) (hx : IsStrictCenter (x default)) :
    LineCompare.{u} x := by
  obtain ⟨R, _, _, e, he⟩ := (isStrictCenter_iff _).mp hx
  have h := line_geom_spec hres (x ≫ e.inv)
    (by
      rw [Scheme.Hom.comp_apply, ← he]
      exact congrArg (fun f : Sp R ⟶ Sp R => f (show Sp R from closedPoint R)) e.hom_inv_id)
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    h.comp (line_univ e.hom)

end Deep.PBC


namespace Deep.PBC

/-- Specialization from a strictly local base to a geometric closed point,
on the projective line. -/
public class LineSpecialization : Prop where
  compare {X : Scheme.{0}} (x : X.GeomPt) (hx : IsStrictCenter x.center) :
    Geom.CompareTorsion.{_,_,u} (EtSite.map (ProjectiveLine.map x.hom))

public theorem LineSpecialization.assemblyStep
    [StrictIntegral] [EtCoherence] [EtIntegralBC.{0}] [EtIntegralBC.{u}]
    [EtCompareDevissage.{u,1}]
    [SiteTower.Continuity.{1,1,0,0,0}]
    [SiteTower.Continuity.{1,1,0,u,u}]
    [SiteTower.Continuity.{1,1,max 1 u,max 1 u,max 1 u}] :
    LineSpecialization.{u} where
  compare x hx := line_geom residueCompare x.hom hx

end Deep.PBC
end OAI.NumberTheory.Transcendence
