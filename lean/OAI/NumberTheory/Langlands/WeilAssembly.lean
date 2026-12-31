module

public import OAI.NumberTheory.Langlands.MotionWeil
public import OAI.NumberTheory.Langlands.PicardAssembly
public import OAI.NumberTheory.Langlands.GlobalComparison
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.MotionDensity

/-!
# Assembling the Weil map

We deduce the existence result, including compatible localizations,
from realizing unitary characters at Galois levels. Uses the
Weil comparison theorem and global/local reciprocity inputs.

First control arbitrary central sections by transfer.
-/

public section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands Langlands

open Set Multiplicative

private lemma conn : PreconnectedSpace (Multiplicative ℝ) :=
  inferInstanceAs (PreconnectedSpace ℝ)

private lemma pow_onto {n : ℕ} (hn : n ≠ 0) (t : Multiplicative ℝ) :
    ∃ u, u ^ n = t := by
  refine ⟨ofAdd (t.toAdd / n), toAdd.injective ?_⟩
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

private lemma connected_lift (s : Multiplicative ℝ →ₜ* TimeGroup K) (t) :
    ∃ z : ZF K ι, ZF.subtype K ι z = s t := by
  have ht : TimeGroup.gal K (s t) = 1 := by
    have := conn
    let γ := (TimeGroup.gal K).comp s
    exact (isPreconnected_range γ.continuous).subsingleton ⟨t, rfl⟩ ⟨1, map_one γ⟩
  have hk : (s t).2 ∈ KF K ι :=
    (mem_KF ..).mpr ⟨1, (map_one _).trans ht.symm⟩
  exact ⟨((s t).1, ⟨(s t).2, hk⟩), rfl⟩


open Langlands.GW Langlands.GlobalWeilLaws
section
variable [GlobalWeilLaws]

theorem GW.central_trivial [PicardInputs] (s : Multiplicative ℝ →ₜ* GlobalWeil)
    (hc : ∀ t, s t ∈ Subgroup.center GlobalWeil) (ht : ∀ t, (s t).1 = 1)
    (t : Multiplicative ℝ) : s t = 1 := by
  let i := ClosureHom.id ℚ
  let e := (ZF.rational GlobalWeilCompact i).symm
  have hrat (u) : classArith i (e (s u)) = 1 := by
    have := conn
    have := PicardInputs.rat_disconnected
    let q := (classArith i).comp ((e : _ →ₜ* _).comp s)
    have hq (t) : q t ∈ IdeleClass.modOne ℚ := by
      change classArith i (e (s t)) ∈ _
      rw [IdeleClass.mem_modOne_iff_time, time_classArith]
      exact ht t
    let f := q.codRestrict _ hq
    have : f u = 1 := (isPreconnected_range f.continuous).subsingleton ⟨u, rfl⟩ ⟨1, map_one f⟩
    exact congrArg Subtype.val this
  apply GlobalWeilLaws.model.separates
  intro E _ _ _ ι
  let a : MotionArc GlobalWeilCompact i ι :=
    MotionArc.incl _ ι (ClosureHom.comp_id _)
  obtain ⟨u, rfl⟩ := pow_onto (Subgroup.FiniteIndex.index_ne_zero
    (H := a.map.toMonoidHom.range)) t
  obtain ⟨z, hz⟩ := connected_lift ι s u
  have has : ZF.subtype _ i (a.map z) = s u := by
    rw [a.subtype_map, hz]
    change 1 * s u * 1⁻¹ = _
    simp
  have hcent (g) : g * a.map z = a.map z * g := by
    apply ZF.subtype_injective
    rw [map_mul, map_mul, has]
    exact Subgroup.mem_center_iff.mp (hc _) _
  have eq : a.map z = e (s u) :=
    ZF.subtype_injective _ _ (has.trans (ZF.subtype_rational_symm ..).symm)
  refine ⟨z ^ _, by rw [map_pow, hz, map_pow], ?_⟩
  change classArith ι _ = 1
  rw [map_pow]
  have h := ver_central a.map.toMonoidHom (classArith ι).toMonoidHom a.map_injective z hcent
  refine h.symm.trans ?_
  change ver _ _ (a.map z) = _
  rw [ver_classArith, eq, hrat, map_one]

theorem GW.central_split [PicardInputs] (s : Multiplicative ℝ →ₜ* GlobalWeil)
    (hc : ∀ t, s t ∈ Subgroup.center GlobalWeil) (ht : ∀ t, (s t).1 = t)
    (t : Multiplicative ℝ) : s t = (t, 1) := by
  let r := (ContinuousMonoidHom.inr (Multiplicative ℝ) _).comp
    ((ContinuousMonoidHom.snd _ _).comp s)
  have h := GW.central_trivial r (fun u => Subgroup.mem_center_iff.mpr fun g =>
    Prod.ext (mul_comm ..) (by
      have e := congrArg Prod.snd (Subgroup.mem_center_iff.mp (hc u) g)
      exact e))
    (fun _ => rfl) t
  exact Prod.ext (ht t) (by have e := congrArg Prod.snd h; exact e)

open Langlands.GlobalLanglandsGroup

theorem picardLaws_of_hasWeilMap [Stabilizers K] [PrimeDistribution K] [StabProjection K]
    [LocalReciprocity] [PicardInputs] [HasPicard K] [PicardLoc K] [HasWeilMap K] :
    PicardLaws K := by
  obtain ⟨P, hp⟩ := HasWeilMap.exists_map (K := K)
  have htime (x : TimeGroup K) : (P.hom x).1 = x.1 := by
    obtain ⟨z, rfl⟩ := ZF.subtype_surjective K (.id ℚ) x
    rw [← P.time_pullWeil, hp.pullWeil, (PicardLoc.isPicardMap _).time]
    rfl
  have hcent {F} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      (s : Multiplicative ℝ →ₜ* TimeGroup K)
      (hc : ∀ t, s t ∈ Subgroup.center (TimeGroup K))
      (ht : ∀ t, (s t).1 = t)
      (t : Multiplicative ℝ) (z : ZF K ι) (hz : ZF.subtype K ι z = s t) :
      picard K ι z = IdeleClass.sectionTime F t := by
    have h : P.homF ι z = (t, 1) := by
      apply ZF.subtype_injective
      rw [P.subtype_homF, hz]
      refine GW.central_split (P.hom.comp s) ?_
        (fun u => (htime _).trans (ht u)) t
      intro u
      refine Subgroup.mem_center_iff.mpr fun g => ?_
      obtain ⟨g, rfl⟩ := hp.surjective g
      change P.hom g * P.hom (s u) = _
      rw [← map_mul, Subgroup.mem_center_iff.mp (hc u) g, map_mul]
      rfl
    rw [← hp.classArith_homF, h, classArith_time]
  exact {
    time := fun ι => (PicardLoc.isPicardMap ι).time
    surjective := fun ι => (PicardLoc.isPicardMap ι).surjective
    split := fun ι t => hcent ι (ContinuousMonoidHom.inl _ _)
      (fun _ => Subgroup.mem_center_iff.mpr fun g =>
        Prod.ext (mul_comm ..) ((mul_one g.2).trans (one_mul _).symm))
      (fun _ => rfl) t _ rfl
    central := fun ι s hc ht t => by
      obtain ⟨z, hz⟩ := connected_lift ι s t
      exact ⟨z, hz, hcent ι s hc ht t z hz⟩
    norm := fun a z => by rw [← hp.pullWeil, ← hp.pullWeil, P.pullWeil_map]
    transfer := fun a z => by rw [← hp.pullWeil, ← hp.pullWeil, P.ver_pullWeil] }

end

open Langlands.GlobalLanglandsGroup

variable (K) in
/-- Canonical inclusion from the rational field as arc. -/
@[expose] noncomputable def MotionArc.rationalIncl : MotionArc K (.id ℚ) ι :=
  .incl K ι (ClosureHom.comp_id _)

lemma MotionArc.subtype_rationalIncl_map (x : ZF K ι) :
    ZF.subtype K _ ((MotionArc.rationalIncl K ι).map x) = ZF.subtype K ι x := by
  rw [MotionArc.subtype_map]
  change 1 * _ * 1⁻¹ = _
  rw [inv_one, one_mul, mul_one]

variable [Stabilizers K] [StabProjection K]

section Rational

variable {v : FinPlace ℚ} (Q : Prolong K (.id ℚ) v)
  {l : LocalWeil v.Comp →ₜ* GW (.id ℚ)} (hl : IsWeilLocalization (.id ℚ) v Q.loc l)

include hl

private lemma aligned_gal (z : Q.D) :
    TimeGroup.gal _ (ZF.subtype _ _ (l (Q.toWeil z))) =
      TimeGroup.gal K (ZF.subtype K (.id ℚ) z) := by
  rw [← ZF.galMap_gal, ← ZF.galMap_gal (K := K), hl.gal,
    Q.toGalois_toWeil, Q.galMap_toGal]

/-- Any rational localization aligns the idèle classes at all levels whenever
the element belongs to the corresponding field group. -/
private lemma aligned_class {f : ZF K ι →ₜ* IdeleClass F} (hf : IsPicardMap f)
    (z : Q.D) (y : ZF K ι) (hy : ZF.subtype K ι y = ZF.subtype K (.id ℚ) z)
    (u : GW ι) (hu : ZF.subtype _ _ u = ZF.subtype _ _ (l (Q.toWeil z))) :
    f y = classArith ι u := by
  obtain ⟨w, R, b, hb, -⟩ := LocalArc.exists_above_fin Q (.rationalIncl K ι)
  have e : b.a.map y = z := by
    apply ZF.subtype_injective
    rw [hb, MotionArc.subtype_rationalIncl_map, hy]
  obtain ⟨t, rfl⟩ := (b.mem_range_map z).mpr ⟨y, e⟩
  rw [b.coe_map] at e
  obtain rfl := b.a.map_injective e
  let a := MotionArc.rationalIncl GlobalWeilCompact ι
  have sq : b.g.comp Q.loc = R.loc.comp a.f := by rw [b.square, hb]; rfl
  rw [hf.apply R t]
  refine (hl.square a w R.loc R.loc_base b.g b.continuous sq (R.toWeil t) u ?_).symm
  apply ZF.subtype_injective
  rw [MotionArc.subtype_rationalIncl_map, hu, b.toWeil_map]

variable [WeilComparison] (P : MotionHom K GlobalWeilCompact)

private lemma localized_rat
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
      (ι : ClosureHom ℚ E), IsPicardMap (P.pullWeil ι)) :
    ∃ l', IsWeilLocalization (.id ℚ) v Q.loc l' ∧
      ∀ z : Q.D, l' (Q.toWeil z) = P.homF (.id ℚ) z := by
  let g := (ZF.subtype _ _).comp (l.comp Q.toWeil)
  let f := P.hom.comp ((ZF.subtype K _).comp Q.D.subtypeₜ)
  obtain ⟨w, hw, he⟩ := WeilComparison.conjugate g.toMonoidHom f.toMonoidHom
    (fun z => (aligned_gal Q hl z).trans (P.gal _).symm)
    (fun E _ _ _ ι z y u hy hu => by
      change _ = P.hom (ZF.subtype K (.id ℚ) z) at hu
      obtain ⟨x, hx⟩ := (P.hom_mem_range _ _).mp ⟨u, hu⟩
      have hx' : P.homF _ x = u := by
        apply ZF.subtype_injective
        rw [P.subtype_homF, hx, hu]
      rw [← hx', ← P.pullWeil_apply]
      exact (aligned_class ι Q hl (h E ι) z x hx y hy).symm)
  obtain ⟨w, rfl⟩ := ZF.subtype_surjective GlobalWeilCompact (.id ℚ) w
  have hw' : ZF.gal _ _ w = 1 := by
    rw [← ZF.galMap_gal] at hw
    simpa using hw
  obtain ⟨l', hl', he'⟩ := hl.exists_conj w
  rw [hw', ClosureHom.auto_one, ClosureHom.comp_id] at hl'
  refine ⟨l', hl', fun z => ?_⟩
  apply mul_left_cancel (a := w)
  apply mul_right_cancel (b := w⁻¹)
  rw [← he']
  apply ZF.subtype_injective
  rw [map_mul, map_mul, map_inv, P.subtype_homF]
  exact he z

end Rational

variable [WeilLocalization]

theorem weilAtProlongations_of_agrees [WeilComparison] (P : MotionHom K GlobalWeilCompact)
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
      (ι : ClosureHom ℚ E), IsPicardMap (P.pullWeil ι)) :
    WeilAtProlongations P := by
  intro E _ _ ι w R
  obtain ⟨v, Q, b, -, -⟩ := LocalArc.exists_below_fin R (.rationalIncl K ι)
  obtain ⟨l, hl⟩ := WeilLocalization.exists_loc (.id ℚ) v Q.loc Q.loc_base
  obtain ⟨l', hl', he⟩ := localized_rat Q hl P h
  obtain ⟨r, hr, hr'⟩ := hl'.restrict (P.arc b.a) w R.loc R.loc_base b.g b.continuous b.square
  refine ⟨r, hr, fun z => ?_⟩
  apply (P.arc b.a).map_injective
  rw [hr', ← b.toWeil_map, he, b.coe_map, P.homF_map]

namespace WeilCandidate

variable (C : WeilCandidate K)
  (h : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (ι : ClosureHom ℚ E), IsPicardMap (C.cl ι))

include h

lemma good_rat {v : FinPlace ℚ} (Q : Prolong K (.id ℚ) v) (z : Q.D) :
    C.Good (ZF.subtype K (.id ℚ) z) := by
  obtain ⟨l, hl⟩ := WeilLocalization.exists_loc (.id ℚ) v Q.loc Q.loc_base
  refine ⟨_, aligned_gal Q hl z, ?_⟩
  intro E _ _ _ ι n y hy u hu
  refine aligned_class ι Q hl (h E ι) (z ^ n) y ?_ u ?_
  · rw [hy, ← map_pow]
    rfl
  · rw [hu, map_pow, map_pow, map_pow]

lemma good {w : FinPlace F} (R : Prolong K ι w) (z : R.D) :
    C.Good (ZF.subtype K ι z) := by
  obtain ⟨v, Q, b, hb, -⟩ := LocalArc.exists_below_fin R (.rationalIncl K ι)
  have hz := C.good_rat h Q (b.map z)
  rwa [b.coe_map, hb, MotionArc.subtype_rationalIncl_map] at hz

lemma good_of_frobs {w : FinPlace F} {z : ZF K ι} (hz : z ∈ frobs K ι w) :
    C.Good (ZF.subtype K ι z) := by
  obtain ⟨R, hR⟩ := exists_prolong_of_mem_placeSlice hz
  exact C.good ι h R ⟨z, hR⟩

variable [PrimeDistribution K]

theorem criterion [GlobalWeilLaws] : C.Criterion where
  cl_map := fun a x => IsPicardMap.map (h _ _) (h _ _) a x
  generates := by
    intro E _ _ _ ι
    let S := Subgroup.closure {z | C.Good (ZF.subtype K ι z)}
    have hs : S.topologicalClosure = ⊤ :=
      closed_subgroup_eq_top_of_frobs _ S.isClosed_topologicalClosure
        (Filter.Eventually.of_forall fun _ _ hz =>
          S.le_topologicalClosure (Subgroup.subset_closure (C.good_of_frobs ι h hz)))
    intro x
    exact show x ∈ S.topologicalClosure from hs.symm ▸ trivial
  dense_gal := by
    let i := ClosureHom.id ℚ
    let f := (TimeGroup.gal K).comp (ZF.subtype K i)
    have hhor := horizonHits_frobs (K := K) (ι := i) Filter.univ_mem
    intro x
    apply closure_mono _ (hhor.range_subset_closure_image f
      (((TimeGroup.gal_surjective K).comp (ZF.subtype_surjective K i)) x))
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, -, hv⟩ := mem_iUnion₂.mp hz
    exact ⟨_, C.good_of_frobs i h hv, rfl⟩

end WeilCandidate

variable [GlobalWeilLaws] [WeilComparison] [PrimeDistribution K]

/-- Obtain a Weil map compatible everywhere from Picard maps at Galois
levels. -/
theorem exists_weilAtProlongations
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (ι : ClosureHom ℚ E),
      ∃ f : ZF K ι →ₜ* IdeleClass E, IsPicardMap f) :
    ∃ P : MotionHom K GlobalWeilCompact, WeilAtProlongations P := by
  let C : WeilCandidate K := ⟨fun ι => (h _ ι).choose⟩
  obtain ⟨P, hP⟩ := WeilComparison.lift C
    (C.criterion (fun E _ _ _ ι => (h E ι).choose_spec))
  exact ⟨P, weilAtProlongations_of_agrees P
    (fun E _ _ _ ι => by rw [hP]; exact (h E ι).choose_spec)⟩

variable [LocalReciprocity] [PicardInputs]

/-- The local compatibility result for all fields simultaneously. -/
theorem exists_picardLoc
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (ι : ClosureHom ℚ E)
      (η : IdeleClass E →ₜ* Circle), ∃ f : ZF K ι →ₜ* Circle, PicardRealizes η f) :
    ∃ _inst : HasPicard K, PicardLoc K := by
  obtain ⟨P, hP⟩ := exists_weilAtProlongations
    (fun E _ _ _ ι => exists_isPicardMap K ι (h E ι))
  let p : HasPicard K := ⟨P.pullWeil⟩
  exact ⟨p, ⟨hP.isPicardMap⟩⟩

theorem PicardLoc.hasWeilMap [HasPicard K] [PicardLoc K] : HasWeilMap K where
  exists_map := by
    obtain ⟨P, hP⟩ := exists_weilAtProlongations
      (K := K) (fun _ _ _ _ ι => ⟨_, PicardLoc.isPicardMap ι⟩)
    exact ⟨P, hP.isWeilMap⟩
  conjugate hp hq :=
    WeilComparison.motion_conjugate _ _ (fun _ _ _ _ ι => by rw [hp.pullWeil, hq.pullWeil])
  localize hp :=
    weilAtProlongations_of_agrees _
      (fun _ _ _ _ ι => by rw [hp.pullWeil]; exact PicardLoc.isPicardMap ι)
  onto hp :=
    WeilComparison.onto _
      (fun _ _ _ _ ι => by rw [hp.pullWeil]; exact (PicardLoc.isPicardMap ι).surjective)

end OAI.NumberTheory.Langlands
