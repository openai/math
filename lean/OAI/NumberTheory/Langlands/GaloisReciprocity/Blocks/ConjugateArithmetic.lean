module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Conjugate
public import OAI.ArithmeticGeometry.Langlands.Avatar.Realization
public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI
import OAI.NumberTheory.Langlands.AdeleInduction
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Conjugation signs: real line input

Rank-one avatar classification gives balanced labels. Move any
embedding to the real place: it forms a conjugate pair all by
itself, so the label is half the weight. When weight zero, all
labels zero: the avatar correction drops out, so the character is
smooth, hence finite by compactness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open ArithmeticGeometry.Langlands GroupTheory.Langlands

open _root_.NumberField LocalWeil Avatar Filter Topology

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable [LocalReciprocity] [GlobalReciprocity]

private lemma labels_zero_small {χ : AlgHeckeChar F (QpBar p)}
    {X : FRep (QpBar p) (AbsGal F)} (hx : Realizes χ X)
    (hz : ∀ τ, χ.label τ = 0) :
    Small X := by
  have drop (v : Place F) (x : v.Compˣ) :
      (pCorr χ.label (Idele.single v x) : QpBar p) = 1 := by
    cases v with
    | infinite v => simp [pCorr_inf]
    | finite v => simp [pCorr_single,hz]
  let f : AbsGal F →ₜ* (QpBar p)ˣ :=
    ⟨X.det.toHomUnits, Units.isEmbedding_val₀.continuous_iff.mpr
      hx.continuous.continuous_det⟩
  let t := TopAb.lift f
  let a := (artGlobal F).comp (IdeleClass.mk F)
  let u : Idele F →ₜ* (QpBar p)ˣ := ⟨χ.φ,χ.continuous⟩
  have e : t.comp a = u⁻¹ := by
    refine Idele.hom_ext_single _ _ (fun v x => ?_)
    obtain ⟨g,rfl⟩ := LocalReciprocity.surjective_classArith _ x
    change TopAb.lift f (artGlobal F (IdeleClass.single _ _)) = (χ.φ _)⁻¹
    rw [GlobalReciprocity.artGlobal_single_classArith v v.loc rfl, TopAb.lift_mk]
    have h := hx.formula v g
    rw [corrected,drop,mul_one,(FRep.iso_line hx.dim).char,FRep.char_line,
      classGeom_apply,map_inv,map_inv] at h
    exact Units.ext h
  have smooth : ∀ᶠ x in 𝓝 1, t x = 1 := by
    have q : IsOpenQuotientMap a :=
      (GlobalReciprocity.isOpenQuotientMap_artGlobal F).comp (IdeleClass.isOpenQuotientMap_mk F)
    rw [← map_one a, ← q.map_nhds_eq,eventually_map]
    filter_upwards [χ.smooth] with x hx
    change t.comp a x = 1
    rw [e]
    change (χ.φ x)⁻¹ = 1
    rw [hx,inv_one]
  refine IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).mpr ?_)
  intro x
  have lim : Tendsto (fun y => TopAb.mk _ (x⁻¹ * y)) (𝓝 x) (𝓝 1) :=
    ((TopAb.mk _).continuous.comp (continuous_const.mul continuous_id)).tendsto' _ _ (by simp)
  filter_upwards [lim.eventually smooth] with y h
  change TopAb.lift f (TopAb.mk _ _) = 1 at h
  rw [TopAb.lift_mk,map_mul,map_inv,inv_mul_eq_one] at h
  rw [FRep.ρ_of_dim_one hx.dim,FRep.ρ_of_dim_one hx.dim,
    show X.det x = X.det y from congrArg Units.val h]

public theorem realLineParity [PeriodRings] [LocalWDData] [GeoAPI] [LocalAvatar] [AvatarAPI] :
    RealLineParity := by
  intro F _ _ σ p _ X hx _ hd b hb
  obtain ⟨w,balanced,hw⟩ := AvatarAPI.balanced hx hd
  have : w = b := by exact_mod_cast hw.symm.trans hb
  subst b
  obtain ⟨χ,hχ⟩ := classify hx hd
  have eq (τ : F →+* QpBar p) : 2 * χ.label τ = w := by
    have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
    obtain ⟨ι,h⟩ := exists_padic_complex_comparison τ (Complex.ofRealHom.comp σ)
    have t := balanced ι.toRingHom τ τ (fun x => by simp [h])
    simpa [hχ.ht,two_mul] using t
  obtain ⟨τ⟩ := (inferInstance : Nonempty (F →+* QpBar p))
  refine ⟨⟨_,(eq τ).symm⟩,fun hz => labels_zero_small hχ (fun υ => ?_)⟩
  have := eq υ
  omega

end OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks
