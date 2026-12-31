module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Intrinsic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Transports
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.Analysis.Langlands.Pontryagin
import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-! Intrinsic characterization of labels and of local maps at infinity. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open Analysis.Langlands Langlands

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)


open Langlands.URep.Class in
theorem labels [HasCoeff K] [HasPicard K] (h : Forward.Result K) : Labels K ι where
  labels π X := by
    constructor
    · rintro rfl
      exact (h.main ι π).satake
    · exact fun he => ((h.main ι π).unique X (degreeOne_le_cofinite he)).symm
  picard_iff z a := by
    have he (η : HeckeChar F) (hη : η.IsUnitary) :
        (xRep K ι (UCusp.ofChar η hη)).char z = η (picard K ι z) := by
      let X := xRep K ι (UCusp.ofChar η hη)
      have hm := h.main ι (UCusp.ofChar η hη)
      have hd := hm.det z
      rw [UCusp.central_ofChar] at hd
      obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp ((card_roots X z).trans hm.dim)
      rw [← hd]
      change X.char z = X.det z
      rw [← sum_roots, ← prod_roots, hw, Multiset.sum_singleton, Multiset.prod_singleton]
    constructor
    · rintro rfl
      exact he
    · intro ha
      apply (pontryaginAPI.{0, 0}.bidual_homeo _).injective
      apply PontryaginDual.ext
      intro χ
      apply Subtype.ext
      exact (he _ χ.isUnitary_toUnits).symm.trans (ha _ χ.isUnitary_toUnits)

private theorem single_inj (v : Place F) : Function.Injective (IdeleClass.single v) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  rw [← IdeleClass.mk_single, IdeleClass.mk_eq_one] at ha
  obtain ⟨r, hr⟩ := ha
  obtain ⟨w, hw⟩ := exists_ne v
  have : r = 1 := by
    apply Units.ext
    apply (algebraMap F w.Comp).injective
    rw [← Idele.principal_apply_val, hr, Idele.single_of_ne hw, Units.val_one, Units.val_one, map_one]
  rw [← Idele.single_same v a, ← hr, this, map_one]
  rfl

variable (v : InfinitePlace ℚ)

private theorem marking (β : AlgClosure ℚ →+* ℂ) :
    ∃ P : Prolong K (.id ℚ) v, embedding P = β := by
  let f := (archAlgEquiv v.Comp).symm.toRingHom.comp β
  have h : f.comp (algebraMap _ _) =
      (algebraMap _ _).comp (algebraMap ℚ v.Comp) := Subsingleton.elim _ _
  let l : ClosureHom ℚ v.Comp := ⟨_, f, RingHom.congr_fun h⟩
  obtain ⟨P, hp⟩ := Prolong.exists_loc K (.id ℚ) _ l rfl
  refine ⟨P, RingHom.ext fun x => ?_⟩
  rw [embedding, hp]
  exact RingEquiv.apply_symm_apply _ _

private theorem complex_of_i (w : InfinitePlace F) (hi : ∃ i : F, i ^ 2 = -1) :
    absDegree w.Comp = 2 := by
  refine (absDegree_arch _).resolve_left fun h => ?_
  obtain ⟨i, he⟩ := hi
  obtain ⟨x, hx⟩ := surjective_realHom h (algebraMap F _ i)
  have : x ^ 2 = -1 := by
    apply (realHom w.Comp).injective
    rw [map_pow, hx, ← map_pow, he, map_neg, map_neg, map_one, map_one]
  linarith [sq_nonneg x]

variable {K v ι}

private theorem Orients.place {w w' : InfinitePlace F} {β : AlgClosure ℚ →+* ℂ}
    {e : w.Comp →+* ℂ} {f : w'.Comp →+* ℂ}
    (he : Orients ι β w e) (hf : Orients ι β w' f) : w = w' := by
  apply Place.infinite.inj
  apply Place.ext
  intro x
  rw [← Place.norm_algebraMap, ← Place.norm_algebraMap,
      ← he.1.norm_map_of_map_zero (map_zero e),
      ← hf.1.norm_map_of_map_zero (map_zero f),
      he.2, hf.2]

private theorem Orients.eq {w : InfinitePlace F} {β : AlgClosure ℚ →+* ℂ}
    {e f : w.Comp →+* ℂ} (he : Orients ι β w e) (hf : Orients ι β w f) : e = f := by
  apply DFunLike.coe_injective
  apply w.toPlace.denseRange.equalizer he.1.continuous hf.1.continuous
  exact funext fun x => (he.2 x).trans (hf.2 x).symm

open Langlands.LocalWeil

private theorem arc_orients {P : Prolong K (.id ℚ) v} {w : InfinitePlace F}
    {Q : Prolong K ι w} (b : LocalArc P Q) (hb : b.a.f = ι) :
    Orients ι (embedding P) w (b.g.archTwist.comp (archEmb w.Comp)) := by
  refine ⟨(b.g.isometry_archTwist b.continuous).comp (isometry_archEmb _), fun x => ?_⟩
  rw [RingHom.comp_apply, embedding]
  let r := ι.emb ι.finite x
  have h : b.g.bar (P.loc.bar r) = Q.loc.bar (b.a.f.bar r) :=
    congrArg (fun f => f.bar r) b.square
  rw [hb, show ι.bar r = algebraMap _ _ x by exact ClosureHom.bar_emb ..,
      Q.loc.commutes, Q.loc_base] at h
  rw [← archAlgEquiv_algebraMap, ← h, ← b.g.archTwist_archAlgEquiv,
      b.g.archTwist_involutive b.continuous]
  rfl

variable [FullLocal K] [FullLocalLaws K] [HasPicard K] [FullLocalPicard K]

variable (ι) in
private theorem witness (hi : ∃ i : F, i ^ 2 = -1) (P : Prolong K (.id ℚ) v) :
    ∃ w e, Orients ι (embedding P) w e ∧ ∀ z : ℂˣ,
      ∃ (y : ZF K ι) (a : w.Compˣ),
        ZF.subtype K ι y = ZF.subtype K (.id ℚ) (P.locInf (ofComplex _ z)) ∧
        e a = z ∧
        picard K ι y = (IdeleClass.single w a)⁻¹ := by
  obtain ⟨w, Q, b, hb, -⟩ := LocalArc.exists_above_inf P (MotionArc.incl (ι' := ι) K ι rfl)
  have hw := complex_of_i w hi
  refine ⟨w, _, arc_orients b (by rw [hb]; rfl), fun z => ?_⟩
  let t := b.g.archTwistUnits z
  let l := ofComplex w.Comp t
  refine ⟨Q.locInf l, classGeom _ l, ?_, ?_, ?_⟩
  · have he := b.strictArch_of_complex hw l
    have hl : map b.g b.continuous l = ofComplex _ z := by
      rw [show l = ofComplex _ (b.g.archTwistUnits z) from rfl, map_ofComplex,
          b.g.archTwistUnits_involutive b.continuous]
    rw [← hl, ← he, b.a.subtype_map, hb]
    change _ = 1 * _ * 1⁻¹
    rw [one_mul, inv_one, mul_one]
  · rw [RingHom.comp_apply, archEmb_classGeom_complex hw]
    rw [show t = b.g.archTwistUnits z from rfl, b.g.coe_archTwistUnits]
    exact b.g.archTwist_involutive b.continuous z
  · rw [FullLocalPicard.picard_inf, classGeom_apply, map_inv, inv_inv]

variable (K ι v)

theorem archRecovery [ComponentArtin K] [HasCoeff K] (lab : Labels K ι)
    (hi : ∃ i : F, i ^ 2 = -1) :
    ArchRecovery K ι v where
  markings := marking K v
  orients β := by
    obtain ⟨P, rfl⟩ := marking K v β
    obtain ⟨w, e, he, -⟩ := witness ι hi P
    exact ⟨w, e, he⟩
  complex P w e he z x := by
    obtain ⟨w', e', he', h⟩ := witness ι hi P
    obtain rfl := he.place he'
    obtain rfl := he.eq he'
    constructor
    · rintro rfl
      obtain ⟨y, a, hy, ha, hp⟩ := h z
      refine ⟨P.locInf_mem _, ?_, y, a, hy, ha, fun η hη => ?_⟩
      · rw [P.gal_locInf, toGalois_ofComplex, map_one]
      · rw [(lab.picard_iff ..).mp hp η hη, map_inv]
        rfl
    · rintro ⟨hx, hg, y, a, hy, ha, hp⟩
      have ha' : picard K ι y = (IdeleClass.single w a)⁻¹ := by
        apply (lab.picard_iff ..).mpr
        intro η hη
        rw [hp η hη, map_inv]
        rfl
      obtain ⟨t, rfl⟩ := P.exists_locInf_ofComplex hx hg
      obtain ⟨y', b, hy', hb, hb'⟩ := h t
      obtain rfl := ZF.subtype_injective _ _ (hy.trans hy'.symm)
      obtain rfl := single_inj _ (inv_injective (ha'.symm.trans hb'))
      obtain rfl := Units.ext (ha.symm.trans hb)
      rfl
  inner P f hD hg hz := by
    obtain ⟨c, hc, h⟩ := P.locInf_unique f hD hg hz
    refine ⟨ofComplex _ c, isNeutral_of _ _ ?_ ?_, h⟩
    · apply Multiplicative.toAdd.injective
      rw [P.time_locInf, ntime_ofComplex, hc, Real.log_one, mul_zero]
      rfl
    · rw [P.gal_locInf, toGalois_ofComplex, map_one]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
