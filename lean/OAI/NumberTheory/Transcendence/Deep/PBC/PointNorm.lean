module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Acyclic
public import OAI.NumberTheory.Transcendence.Deep.PBC.DevSpec
import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral

/-!
# Skyscrapers and normalization

For a qcqs morphism, consider the underived push of a finite constant. It's
insensitive to replacing the source with the normalization of the target
in the source. Thus in particular we identify a geometric skyscraper
as a derived direct image from the normalization; this is the normalization
appearing in the projective line calculation in `Special`.

* `pushToR_geom`: underived and derived push agree from a geometric point
  (in the étale point-site formalism).
* `augMap_normalization`: for the normalization in a geometric point,
  cohomology of the constant finite group is just that group.
* `test_geom_norm`: equivalence of testing on push from a geometric point
  and from the normalization.
* `EtCompareDevissage.assemblyStep`: dévissage variant testing just on
  normalizations in finite residue extensions. The geometric skyscraper
  is the filtered union of underived pushes from finite extensions, so
  we apply the usual dévissage and continuity of comparison.
-/

noncomputable section
open CategoryTheory Limits Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open CxSh

namespace Geom

variable {S : Site} {T : Site} (f : Geom S T)
  {U : Sh T} {V : Sh S}

public lemma _root_.OAI.NumberTheory.Transcendence.CxSh.bijective_res_of_iso (A : CxSh S) {W : Sh S}
    (g : V.Hom W) (hg : ∀ p, Bijective (g p)) (i : ℤ) : Bijective ((A.res g).f i) := by
  let e (p : S.pt) := Equiv.ofBijective _ (hg p)
  let r : W.Hom V :=
    ⟨fun p => (e p).symm,
     fun _ _ hs => g.map.reflect (fun p => (hg p).1)
       (hs.congr fun p _ => ((e p).apply_symm_apply _).symm)⟩
  refine bijective_iff_has_inverse.mpr ⟨(A.res r).f i, fun x =>
    section_ext fun p w => ?_, fun x => section_ext fun p v => ?_⟩
  · exact congrArg (fun w => (A.sectionEval W p w).f i x) ((e p).apply_symm_apply w)
  · exact congrArg (fun v => (A.sectionEval V p v).f i x) ((e p).symm_apply_apply v)

public lemma counit_onSection_bijective (A : CxSh S) (k : Sh.Piece f U V)
    (hk : ∀ p, Bijective (k.app p)) (i : ℤ) :
    Bijective (((f.counitCx A).onSection k).f i) :=
  (A.bijective_res_of_iso k.hom hk i).comp (f.pushSection_bijective A U i)

end Geom

namespace Deep.PBC

/-- Convenience to state the injective and bijective versions simultaneously. -/
def CoversIf (P : Prop) {M N : Type*} (f : M → N) : Prop :=
  Injective f ∧ (P → Bijective f)

namespace CoversIf

variable {M R T : Type*} {g : M → R} {f : R → T} {P : Prop}

lemma of_bij (h : Bijective f) : CoversIf P f := ⟨h.1, fun _ => h⟩

lemma comp (hf : CoversIf P f) (hg : CoversIf P g) : CoversIf P (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun h => (hf.2 h).comp (hg.2 h)⟩

lemma cancel_left (hf : Bijective f) (h : CoversIf P (f ∘ g)) : CoversIf P g :=
  ⟨Injective.of_comp h.1, fun hp => (hf.of_comp_iff' _).mp (h.2 hp)⟩

lemma cancel_right (hg : Bijective g) (h : CoversIf P (f ∘ g)) : CoversIf P f := by
  refine ⟨?_, fun hp => (hg.of_comp_iff _).mp (h.2 hp)⟩
  intro x y
  obtain ⟨x, rfl⟩ := hg.2 x
  obtain ⟨y, rfl⟩ := hg.2 y
  exact fun e => congrArg g (h.1 e)

end CoversIf

variable {P : Prop}

lemma adj_cover {S : Site} {T : Site} (f : Geom S T) {A : CxSh S} {B : CxSh T}
    (u : B.Arrow A) (hu : u.base = f)
    {U : Sh T} {V : Sh S} (k : Sh.Piece u.base U V)
    (hk : ∀ p, Bijective (k.app p)) (i : ℤ)
    (h : CoversIf P ((u.onSection k).f i)) :
    CoversIf P (((f.adjoint u hu).onSection U).f i) := by
  subst f
  have e := (CxSh.Arrow.comp_onSection (u.base.counitCx A) (u.base.adjoint u rfl).arrow
    (.id U) k).symm.trans
      (CxSh.Arrow.onSection_congr (k' := k) (u.base.counit_adjoint u rfl)
        (fun _ _ _ => rfl))
  apply CoversIf.cancel_left (u.base.counit_onSection_bijective A k hk i)
  rw [← e] at h
  exact h

open EtSite (map)
variable {X Y Z W : Scheme.{0}} (C : Cx)

/-- Push of constant complex. -/
abbrev plain (f : Y ⟶ X) :=
  (map f).pushCx (.const (EtSite Y) C)

namespace plain

abbrev ar (f : Y ⟶ X) := CxSh.Arrow.const (map f) (.id C)

variable {f : Y ⟶ X} {g : Z ⟶ X} {k : W ⟶ X}

abbrev piece (f : Y ⟶ X) (U : X.EtChart) :=
  OverSite.squarePiece EtField.sp (U.isPullback f).toCommSq

lemma bij (f : Y ⟶ X) (U : X.EtChart) (y : Y.GeomPt) :
    Bijective ((piece f U).app y) :=
  OverPoint.Lift.map_bijective (U.isPullback f)

abbrev lc (D : Type*) (f : Y ⟶ X) : LocallyConstant X D → LocallyConstant Y D :=
  LocallyConstant.comap ⟨f, f.continuous⟩

lemma ar_cover (f : Y ⟶ X) (U : X.EtChart) (i : ℤ)
    (h : CoversIf P (lc (C.E i) (U.fst f))) :
    CoversIf P (((ar C f).onSection (piece f U)).f i) := by
  apply CoversIf.cancel_right ((EtSite.constSecEquiv (K := C.E i) U).bijective)
  exact (CoversIf.of_bij (EtSite.constSecEquiv (K := C.E i) (U.pull f)).bijective).comp h

abbrev ε (f : Y ⟶ X) := (map f).counitCx (.const _ C)

def res (j : Z ⟶ Y) (h : j ≫ f = g) : (plain C f).Hom (plain C g) :=
  (map g).adjoint ((ar C j).comp (ε C f)) (by rw [← h, EtSite.map_comp]; rfl)

lemma res_spec (j : Z ⟶ Y) (h : j ≫ f = g) :
    (ε C g).comp (res C j h).arrow = (ar C j).comp (ε C f) :=
  (map g).counit_adjoint _ _

lemma res_comp (l : W ⟶ Z) (e : l ≫ g = k) (j : Z ⟶ Y) (d : j ≫ f = g) :
    (res C l e).comp (res C j d) = res C (l ≫ j) (by rw [Category.assoc, d, e]) := by
  apply Hom.arrow_injective
  refine (map k).intoPush_ext rfl ?_
  change (ε C k).comp _ = (ε C k).comp _
  rw [Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, res_spec, CxSh.Arrow.comp_assoc,
    res_spec, res_spec, ← CxSh.Arrow.comp_assoc, show ar C (l ≫ j) = (ar C l).comp (ar C j)
    by rw [ar, EtSite.map_comp]; rfl]

lemma res_congr {j j' : Z ⟶ Y} (e : j = j') (h : j ≫ f = g) (h') :
    res C j h = res C j' h' := by cases e; rfl

lemma res_onSection (j : Z ⟶ Y) (e : j ≫ f = g) (U : X.EtChart) (i : ℤ)
    (h : CoversIf P (lc (C.E i) ((U.pull f).fst j))) :
    CoversIf P (((res C j e).onSection ((EtSite X).yon U)).f i) := by
  unfold res
  refine adj_cover _ _ _ ((piece f U).trans (piece j _))
    (fun z => (bij f U _).comp (bij j _ z)) i ?_
  exact (ar_cover C j _ _ h).comp (CoversIf.of_bij
    ((map f).counit_onSection_bijective (.const _ C) _ (bij f U) i))

variable (fin : ∀ i, Finite (C.E i))
include fin

lemma lc_bij [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f)
    (U : X.EtChart) (i : ℤ) : CoversIf True (lc (C.E i) (U.fst f)) := by
  have hb := h.base_change (U.isPullback f).flip
  refine CoversIf.of_bij ⟨fun a b e => hb.lc_injective (fun x => DFunLike.congr_fun e x), ?_⟩
  intro a
  obtain ⟨b, hb⟩ := hb.lc_surjective a
  exact ⟨b, LocallyConstant.ext hb⟩

lemma adj_qiso [QuasiCompact f] [QuasiSeparated f] (h : IntegralLLP f) :
    ((map f).adjoint (ar C f) rfl).Qiso :=
  Hom.qiso_of_chart _ fun U => Cx.Hom.qiso_of_bijective _ fun i =>
    (adj_cover (map f) (ar C f) rfl (piece f U) (bij f U) i
      (ar_cover C f U i (lc_bij C fin h U i))).2 trivial

lemma res_qiso (j : Z ⟶ Y) (e : j ≫ f = g) [QuasiCompact j] [QuasiSeparated j]
    (h : IntegralLLP j) : (res C j e).Qiso :=
  Hom.qiso_of_chart _ fun U => Cx.Hom.qiso_of_bijective _ fun i =>
    (res_onSection C j e U i (lc_bij C fin h _ i)).2 trivial

end plain

set_option backward.isDefEq.respectTransparency.types false in
lemma all_center_sky {S : Site} (A : CxSh S)
    (h : ∀ q, S.IsCenter q) (p : S.pt) (i : ℤ) : (A.term i).SkySplit := by
  let f := A.coact.arrow.global
  let g := A.globalEval p
  have b : ∀ i, Bijective (g.f i) := A.globalEval_bijective (h p)
  let r := (g.binv b).comp ((extract A.stalk p).comp (A.sky.globalEval p))
  have hr : r.comp f = .id _ := by
    unfold r
    rw [Cx.Hom.comp_assoc, Cx.Hom.comp_assoc,
      show (A.sky.globalEval p).comp f = (A.coact.app p).comp g from rfl,
      ← Cx.Hom.comp_assoc (extract A.stalk p), extract_coact, Cx.Hom.id_comp, Cx.Hom.binv_comp]
  let t : A.sky.Hom A := A.constCounit.comp ((Hom.const S r).comp
    (A.sky.constCounit.binv fun q => A.sky.globalEval_bijective (h q)))
  have ht : (t.comp A.coact).comp A.constCounit = A.constCounit := by
    unfold t
    rw [Hom.comp_assoc,
      show A.coact.comp A.constCounit = A.sky.constCounit.comp (Hom.const S f) from rfl,
      Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc _ A.sky.constCounit,
      Hom.binv_comp, Hom.id_comp, ← Hom.const_comp, hr, Hom.const_id, Hom.comp_id]
  have ht' := congrArg (fun u => u.comp (A.constCounit.binv fun q =>
    A.globalEval_bijective (h q))) ht
  rw [Hom.comp_assoc, Hom.comp_binv, Hom.comp_id] at ht'
  exact ⟨t.term i, congrArg (fun u => u.term i) ht'⟩

variable {K : Type} [Field K]

public lemma pushToR_geom [IsSepClosed K] (f : Sp K ⟶ X)
    {A : CxSh (EtSite (Sp K))} (h : A.BoundedBelow) :
    ((map f).pushToR A).Qiso :=
  (map f).pushToR_qiso_of_exactOn h fun _ i =>
    (all_center_sky A (fun _ => (isStrictCenter_field _).etCenter)
      (OverPoint.ofPoint default) i).exactOn _

public lemma _root_.OAI.NumberTheory.Transcendence.Cx.single.finite {M : Type*} [AddCommGroup M] [Finite M]
    {n : ℤ} (i : ℤ) : Finite ((Cx.single n M).E i) := by
  by_cases h : i = n
  · subst i
    exact Finite.of_surjective (Cx.single.mk n) fun x => ⟨_, Cx.single.mk_val x⟩
  · have := Cx.single.subsingleton (A := M) h
    infer_instance

universe u v
variable (M : Type u) [AddCommGroup M] [Finite M]

public lemma acyclic_toNorm [IsSepClosed K] (f : Sp K ⟶ X) :
    Et.Acyclic M f.toNormalization :=
  (pushToR_geom f.toNormalization (Et.coeff_isGE M _).boundedBelow).comp
    (plain.adj_qiso _ Cx.single.finite (IntegralLLP.toNormalization f))

public lemma augMap_normalization [IsSepClosed K] (f : Sp K ⟶ X) :
    (Et.augMap f.normalization M).Qiso := by
  apply (acyclic_toNorm M f).qiso.cancel_left
  rw [Et.pull_augMap]
  exact Et.augMap_qiso M (isStrictCenter_field default)

variable {T : Site}

omit [Finite M] in
lemma plain_geom [IsSepClosed K] (j : Geom T (EtSite X)) (f : Sp K ⟶ X) :
    j.Compare (plain (.single 0 M) f) ↔ j.Compare ((map f).Rpush (Et.coeff M _)) :=
  Geom.Compare.of_qiso _ _ (pushToR_geom f (Et.coeff_isGE M _).boundedBelow)

lemma plain_norm [EtIntegralBC.{u}] (j : Geom T (EtSite X)) (f : Sp K ⟶ X) :
    j.Compare (plain (.single 0 M) f) ↔
      j.Compare ((map f.fromNormalization).Rpush (Et.coeff M _)) :=
  (Geom.Compare.of_qiso j _
    (plain.res_qiso _ Cx.single.finite _ f.toNormalization_fromNormalization
      (IntegralLLP.toNormalization f))).symm.trans
    (Geom.Compare.of_qiso j _ (EtIntegralBC.pushToR f.fromNormalization
      (Et.coeff_isGE M _).boundedBelow))

public lemma test_geom_norm [EtIntegralBC.{0}] [IsSepClosed K] (j : Geom T (EtSite X))
    (f : Sp K ⟶ X) (p : ℕ) [NeZero p] :
    j.Compare (EtSite.test f p) ↔ j.Compare (EtSite.test f.fromNormalization p) :=
  (plain_geom (ZMod p) j f).symm.trans (plain_norm _ j f)

/-! For a point with values in K and an algebraically closed extension Ω,
push of a constant (complex) along its composite with Spec Ω is the union
of the pushes for finite subextensions. This calculation is entirely
underived. We get injections checked sectionwise; to cover a given germ,
choose a qc étale chart. Over the point this is finite, and after a finite
stage all Ω-points descend, giving a bijection of the (discrete) spaces of
the chart over Ω and over this finite stage; hence also of locally
constant functions. -/

namespace FieldLimit

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]

abbrev Index := Finset (integralClosure K Ω)
variable {K Ω}

abbrev E (i : Index K Ω) :=
  IntermediateField.adjoin K (Subtype.val '' (i : Set (integralClosure K Ω)))

lemma mono {i l : Index K Ω} (h : i ≤ l) : E i ≤ E l :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono h)

lemma fd (i : Index K Ω) : FiniteDimensional K (E i) := by
  have := ((i.finite_toSet).image (Subtype.val)).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨x, _, rfl⟩; exact x.property)

section
variable (Ω)
variable (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A]

variable (K) in
lemma bound :
    ∃ i : Index K Ω, ∀ (φ : A →ₐ[K] Ω) (x : A), φ x ∈ E i := by
  let b := Module.finBasis K A
  let u : (A →ₐ[K] Ω) × Fin (Module.finrank K A) → integralClosure K Ω :=
    fun (φ, j) => ⟨φ (b j), (Algebra.IsIntegral.isIntegral (b j)).map φ⟩
  refine ⟨(Set.finite_range u).toFinset, fun φ x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  apply sum_mem
  intro j _
  rw [map_smul]
  apply SMulMemClass.smul_mem
  exact IntermediateField.subset_adjoin _ _ ⟨u (φ, j),
    (Set.finite_range u).mem_toFinset.mpr ⟨(φ, j), rfl⟩, rfl⟩

variable (K) in
lemma descend_sp :
    ∃ i : Index K Ω, ∀ (x : Sp Ω ⟶ Sp A),
      x ≫ Sp.map (algebraMap K A) = Sp.map (algebraMap K Ω) →
      ∃ y : Sp (E i) ⟶ Sp A, Sp.map (algebraMap (E i) Ω) ≫ y = x ∧
        y ≫ Sp.map (algebraMap K A) = Sp.map (algebraMap K (E i)) := by
  obtain ⟨i, h⟩ := bound K Ω A
  refine ⟨i, fun x e => ?_⟩
  rw [← Sp.map_pre x, ← Sp.map_comp] at e
  have ep := congrArg Sp.pre e
  rw [Sp.pre_map, Sp.pre_map] at ep
  let φ : A →ₐ[K] Ω := { Sp.pre x with commutes' := fun k => DFunLike.congr_fun ep k }
  let ψ : A →ₐ[K] E i := φ.codRestrict _ (h φ)
  refine ⟨Sp.map ψ.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp]
    exact Sp.map_pre x
  · rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext ψ.commutes)

end

variable (Ω) in
lemma descend (f : X ⟶ Sp K) [IsFinite f] :
    ∃ i : Index K Ω, ∀ (x : Sp Ω ⟶ X),
      x ≫ f = Sp.map (algebraMap K Ω) →
      ∃ y : Sp (E i) ⟶ X, Sp.map (algebraMap (E i) Ω) ≫ y = x ∧
        y ≫ f = Sp.map (algebraMap K (E i)) := by
  have := isAffine_of_isAffineHom f
  let A := Γ(X, ⊤)
  let e : X ≅ Sp A := X.isoSpec
  let := (Sp.pre (e.inv ≫ f)).toAlgebra
  have eq : Sp.map (algebraMap K A) = e.inv ≫ f := Sp.map_pre _
  have : IsFinite (Sp.map (algebraMap K A)) := by rw [eq]; infer_instance
  have : Module.Finite K A :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K A))).mp this)
  obtain ⟨i, h⟩ := descend_sp K Ω A
  refine ⟨i, fun x hx => ?_⟩
  rw [eq] at h
  obtain ⟨y, r, t⟩ := h (x ≫ e.hom) (by rw [Category.assoc, Iso.hom_inv_id_assoc, hx])
  exact ⟨y ≫ e.inv, by rw [← Category.assoc, r]; simp, by rw [Category.assoc, t]⟩

variable [IsAlgClosed Ω]

omit [Algebra K Ω] in
lemma fst_inj (V : (Sp K).EtChart) (j : Sp Ω ⟶ Sp K)
    (h : ∀ x : Sp Ω ⟶ V.left, x ≫ V.hom = j →
      ∃ y : Sp K ⟶ V.left, j ≫ y = x ∧ y ≫ V.hom = 𝟙 _) :
    Injective (V.fst j) := by
  have H := Scheme.exists_fac_of_etale_of_isSepClosed (V.pull j).hom (𝟙 (Sp Ω))
  intro u v
  obtain ⟨p, ep, rfl⟩ := H u (Subsingleton.elim ..)
  obtain ⟨q, eq, rfl⟩ := H v (Subsingleton.elim ..)
  obtain ⟨a, ea, ha⟩ := h (p ≫ V.fst j) (by
    rw [Category.assoc, (V.isPullback j).w, ← Category.assoc, ep, Category.id_comp])
  obtain ⟨b, eb, hb⟩ := h (q ≫ V.fst j) (by
    rw [Category.assoc, (V.isPullback j).w, ← Category.assoc, eq, Category.id_comp])
  intro e
  change (p ≫ V.fst j) default = (q ≫ V.fst j) default at e
  rw [← ea, ← eb] at e
  have : a = b := by
    refine congrArg Scheme.pt.hom (Scheme.pt.rational_ext (a := ⟨a⟩) (b := ⟨b⟩) V.hom
      (Scheme.pt.ext (ha.trans Sp.map_id.symm)) (Scheme.pt.ext (hb.trans Sp.map_id.symm)) ?_)
    change a _ = b _
    change a (j default) = b (j default) at e
    rwa [Subsingleton.elim (j default) (IsLocalRing.closedPoint K)] at e
  rw [show p = q from (V.isPullback j).hom_ext (by rw [← ea, ← eb, this]) (ep.trans eq.symm)]

abbrev tip (Ω) [Field Ω] [Algebra K Ω] (f : Sp K ⟶ X) :=
  Sp.map (algebraMap K Ω) ≫ f
abbrev stage (f : Sp K ⟶ X) (i : Index K Ω) := tip (E i) f
abbrev proj (i : Index K Ω) := Sp.map (algebraMap (E i) Ω)

omit [IsAlgClosed Ω] in
lemma proj_eq (f : Sp K ⟶ X) (i : Index K Ω) :
    proj i ≫ stage f i = tip Ω f := by
  unfold proj stage tip
  rw [← Sp.map_comp_assoc]
  rfl

variable (Ω) in
lemma stage_inj (f : Sp K ⟶ X) (U : X.EtChart) [QuasiCompact U.hom] :
    ∃ i : Index K Ω, Injective ((U.pull (stage f i)).fst (proj i)) := by
  have := lqf_unramified (U.pull f).hom
  have : IsFinite (U.pull f).hom := .of_locallyQuasiFinite _
  obtain ⟨i, h⟩ := descend Ω (U.pull f).hom
  refine ⟨i, fst_inj _ _ (fun x e => ?_)⟩
  let s := U.isPullback (stage f i)
  let t := U.isPullback f
  have w : (x ≫ U.fst (stage f i)) ≫ U.hom = tip Ω f := by
    rw [Category.assoc, s.w, ← Category.assoc, e, proj_eq]
  obtain ⟨y, q, r⟩ := h (t.lift _ _ w) (t.lift_snd ..)

  have q' : (y ≫ U.fst f) ≫ U.hom = 𝟙 _ ≫ stage f i := by
    rw [Category.assoc, t.w, ← Category.assoc, r, Category.id_comp]
  refine ⟨s.lift _ _ q', s.hom_ext ?_ ?_, s.lift_snd ..⟩
  · rw [Category.assoc, s.lift_fst, ← Category.assoc, proj, q, t.lift_fst]
  · rw [Category.assoc, s.lift_snd, Category.comp_id, e]

omit [IsAlgClosed Ω] [Algebra K Ω] in
lemma cover (V : (Sp K).EtChart) (j : Sp Ω ⟶ Sp K) (D : Type*) :
    CoversIf (Injective (V.fst j)) (plain.lc D (V.fst j)) := by
  have : AlgebraicGeometry.Surjective j := ⟨fun _ => ⟨default, Subsingleton.elim ..⟩⟩
  have hs := (V.fst j).surjective
  have hi : Injective (plain.lc D (V.fst j)) := fun a b e =>
    LocallyConstant.ext (hs.forall.mpr (DFunLike.congr_fun e))
  refine ⟨hi, fun h => ⟨hi, fun a => ?_⟩⟩
  have := lqf_unramified V.hom
  have := IsLocallyArtinian.of_locallyQuasiFinite V.hom
  let e := Equiv.ofBijective _ (show Bijective _ from ⟨h, hs⟩)
  exact ⟨⟨a ∘ e.symm, IsLocallyConstant.of_discrete _⟩,
    LocallyConstant.ext fun x => congrArg a (e.symm_apply_apply x)⟩

variable (f : Sp K ⟶ X)

def toTip (i : Index K Ω) : (plain C (stage f i)).Hom (plain C (tip Ω f)) :=
  plain.res C _ (proj_eq f i)

omit [IsAlgClosed Ω] in
lemma toTip_inj (i : Index K Ω) (p) (k) : Injective (((toTip C f i).app p).f k) :=
  Hom.test_of_chart (toTip C f i) (.id _) .inj k
    (fun U => (plain.res_onSection C _ (proj_eq f i) U k (cover ..)).1) p

lemma toTip_surj [QuasiSeparatedSpace X] (p) (k)
    (x : ((plain C (tip Ω f)).stalk p).E k) :
    ∃ i : Index K Ω, ∃ y, (((toTip C f i).app p).f k) y = x := by
  obtain ⟨V, t, s, rfl⟩ := chartEval_surj (plain C (tip Ω f)) k x
  obtain ⟨U, a, b, c, rfl⟩ := EtSite.denseCharts X V p t
  obtain ⟨i, h⟩ := stage_inj Ω f U
  have hs := ((plain.res_onSection C _ (proj_eq f i) U k (cover ..)).2 h).2
  obtain ⟨y, e⟩ := hs (((plain C (tip Ω f)).chartRes a).f k s)
  exact ⟨i, ((plain C (stage f i)).chartEval b).f k y,
    congrArg (((plain C (tip Ω f)).chartEval b).f k) e⟩

omit [IsAlgClosed Ω] in
lemma right {L L' : IntermediateField K Ω} (h : L ≤ L') :
    Sp.map (algebraMap L' Ω) ≫ Sp.map (IntermediateField.inclusion h).toRingHom =
      Sp.map (algebraMap L Ω) := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun x => IntermediateField.coe_inclusion h x)

omit [IsAlgClosed Ω] in
lemma step {i l : Index K Ω} (h : i ≤ l) :
    ∃ g, (toTip C f l).comp g = toTip C f i := by
  let t := IntermediateField.inclusion (mono h)
  have e : Sp.map t.toRingHom ≫ stage f i = stage f l := by
    unfold stage tip
    rw [← Sp.map_comp_assoc]
    exact congrArg (fun m => Sp.map m ≫ f) (RingHom.ext t.commutes)
  refine ⟨plain.res C _ e, (plain.res_comp ..).trans (plain.res_congr C ?_ _ _)⟩
  exact right (mono h)

end FieldLimit

namespace Test

universe w
variable {S : Site} {D : Test.{_, u, v} S}

lemma Continuous.of_union (h : Test.Continuous.{_, u, v, w} D)
    {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{_, u} S} {F : CxSh.{_, u} S}
    (g : ∀ i, (A i).Hom F)
    (step : ∀ {i j}, i ≤ j → ∃ f, (g j).comp f = g i)
    (inj : ∀ i p k, Injective (((g i).app p).f k))
    (surj : ∀ p k x, ∃ i y, ((g i).app p).f k y = x)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (ha : ∀ i, D.Good (A i)) : D.Good F := by
  choose f hf using @step
  have mono {i j} {a b : (A i).Hom (A j)} (e : (g j).comp a = (g j).comp b) : a = b :=
    Hom.ext fun p => Cx.Hom.ext fun k x =>
      inj j p k (congrArg (fun u => (u.app p).f k x) e)
  have r (i : I) : f (le_refl i) = .id _ := mono (by rw [hf, Hom.comp_id])
  have t {i j k : I} (a : i ≤ j) (b : j ≤ k) : f (a.trans b) = (f b).comp (f a) :=
    mono (by rw [← Hom.comp_assoc, hf, hf, hf])
  refine h.of_colim @f g r @t @hf d bdA bdF (fun p => Cx.IsEColim.isHColim fun k => ?_) ha
  refine ⟨(fun i x => congrArg (fun u => (u.app p).f k x) (r i)),
    (fun a b x => congrArg (fun u => (u.app p).f k x) (t a b)),
    (fun a x => congrArg (fun u => (u.app p).f k x) (hf a)), surj p k, ?_⟩
  exact fun {i _ _} e => ⟨i, le_rfl, congrArg _ (inj i p k e)⟩

lemma Continuous.of_union_small (h : Continuous.{_, u, v, w} D)
    {I : Type} [SemilatticeSup I] [Nonempty I]
    {A : I → CxSh.{_, u} S} {F : CxSh.{_, u} S}
    (g : ∀ i, (A i).Hom F)
    (step : ∀ {i j}, i ≤ j → ∃ f, (g j).comp f = g i)
    (inj : ∀ i p k, Injective (((g i).app p).f k))
    (surj : ∀ p k x, ∃ i y, ((g i).app p).f k y = x)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (ha : ∀ i, D.Good (A i)) : D.Good F := by
  refine h.of_union (fun i : ULift.{w} I => g i.down)
    (fun {i j} h => step (i := i.down) (j := j.down) h)
    (fun _ => inj _) ?_ d (fun _ => bdA _) bdF (fun _ => ha _)
  intro p k x
  obtain ⟨i, t⟩ := surj p k x
  exact ⟨⟨i⟩, t⟩

end Test

open FieldLimit

lemma union_field [QuasiSeparatedSpace X]
    (C : Cx.{u}) (hb : C.IsGE 0)
    (f : Sp K ⟶ X) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {D : Test.{_, max 1 u, v} (EtSite X)} (hc : Test.Continuous.{_, _, _, max 1 u} D)
    (h : ∀ i : Index K Ω, D.Good (plain C (stage f i))) :
    D.Good (plain C (tip Ω f)) := by
  classical
  exact hc.of_union_small (toTip C f) (fun h => step C f h)
    (toTip_inj C f) (toTip_surj C f) 0
    (fun _ => (hb.const _).pushCx _) ((hb.const _).pushCx _) h

variable [CompactSpace X] [QuasiSeparatedSpace X]
  [SiteTower.Continuity.{1, 1, max 1 u, max 1 u, max 1 u}]
  [EtIntegralBC.{max 1 u}]

lemma norm_field
    (M : Type (max 1 u)) [AddCommGroup M] [Finite M]
    (j : Geom T (EtSite X)) (hc : CohCompactSite.{_, max 1 u, max 1 u} T)
    (f : Sp K ⟶ X) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (h : ∀ i : Index K Ω,
      j.Compare ((map (stage f i).fromNormalization).Rpush (Et.coeff M _))) :
    j.Compare ((map (tip Ω f)).Rpush (Et.coeff M _)) := by
  classical
  rw [← plain_geom, ← defect_good]
  exact union_field _ Cx.single.isGE f Ω
    (continuous_defect j (EtSite.cohCompactSite X) hc)
    (fun i => (defect_good ..).mpr ((plain_norm M j (stage f i)).mpr (h i)))

omit [CompactSpace X] [QuasiSeparatedSpace X]
    [SiteTower.Continuity.{1, 1, max 1 u, max 1 u, max 1 u}]
    [EtIntegralBC.{max 1 u}] in
lemma lift_test (j : Geom T (EtSite X)) (f : Y ⟶ X) (p : ℕ) :
    j.Compare (EtSite.test f p) ↔
      j.Compare ((map f).Rpush (Et.coeff (ULift.{u} (ZMod p)) _)) :=
  Geom.Compare.of_qiso j _ (((single_equiv AddEquiv.ulift.symm 0).const _).Rpush (map f))

lemma norm_point (j : Geom T (EtSite X)) (hc : CohCompactSite.{_, max 1 u, max 1 u} T)
    (p : ℕ) [NeZero p]
    (h : ∀ (x : X) (L : Type) [Field L] [Algebra (X.residueField x) L]
      [FiniteDimensional (X.residueField x) L],
        j.Compare (EtSite.test (residExtension x L).fromNormalization p))
    (x : X.GeomPt) :
    j.Compare (EtSite.test x.hom p) := by
  let := x.pt.evalRes.toAlgebra
  let f : Sp (X.residueField x.pt.support) ⟶ X :=
    X.fromSpecResidueField x.pt.support
  have e : tip x.Ω f = x.hom := congrArg Scheme.pt.hom x.pt.ptRes_map_evalRes
  rw [← e]
  refine (lift_test ..).mpr (norm_field.{u} (ULift.{max 1 u} (ZMod p)) j hc f x.Ω
    fun i => (lift_test ..).mp ?_)
  have := fd i
  exact h x.pt.support (E i)

end Deep.PBC
open Deep.PBC
universe u v

public theorem EtCompareDevissage.assemblyStep
    [SiteTower.Continuity.{1, 1, max 1 u, max 1 u, max 1 u}]
    [SiteTower.Continuity.{1, 1, 0, u, u}]
    [EtIntegralBC.{max 1 u}]
    [EtRpushContinuous.{max 1 u, max 1 u}] : EtCompareDevissage.{u, v} where
  of_point := compare_of_point
  of_norm j hc _ hn h := by
    refine compare_of_point j hc hn fun x p hp hd => ?_
    have := NeZero.mk hp.ne_zero
    exact norm_point.{u} j hc p (fun y K _ _ _ => h y K p hp hd) x
  of_killed := compare_of_killed

end OAI.NumberTheory.Transcendence
