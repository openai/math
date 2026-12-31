module

public import OAI.NumberTheory.Langlands.Lines
public import OAI.ArithmeticGeometry.Langlands.Avatar.Balance
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPicard.Loc
public import OAI.NumberTheory.Langlands.GaloisReciprocity.AlgebraicArch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.WeilSatake
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI

/-! # Matching an algebraic Hecke character -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)}

namespace MatchLine

open ArithmeticGeometry.Langlands Langlands

open Langlands.LocalWeil _root_.NumberField Langlands.ArchBlock
open scoped ComplexConjugate

variable [HasPicard K]

variable (K e) in
def attach (χ : AlgHeckeChar F ℂ) : Param (ZF K e) :=
  Param.lineUnit (χ.hecke.comp (picardGeom K e))

variable [LocPicard K]

lemma local_fin (χ : AlgHeckeChar F ℂ) (v : FinPlace F) (x) :
    ((attach K e χ).locFin v).char x = χ.φ (Idele.single v.toPlace (classGeom _ x.1)) := by
  change (χ.hecke (picardGeom K e (locFin K e v x)) : ℂ) = _
  rw [LocPicard.fin, ← χ.hecke_fin]; rfl

lemma local_inf (χ : AlgHeckeChar F ℂ) (v : InfinitePlace F) (x) :
    ((attach K e χ).locInf v).char x =
      χ.hecke.localComponent v.toPlace (classGeom _ x) := by
  change (χ.hecke (picardGeom K e (locInf K e v x)) : ℂ) = _
  rw [LocPicard.inf]; rfl

lemma arch (χ : AlgHeckeChar F ℂ) (σ : F →+* ℂ) :
    (attach K e χ).archWeights σ =
      {algWeight (χ.label σ, χ.label (ComplexEmbedding.conjugate σ))} := by
  generalize hv : InfinitePlace.mk σ = v
  have h : ((attach K e χ).locInf v).weights (archEmb _) =
      {algWeight (χ.label v.oriented, χ.label (ComplexEmbedding.conjugate v.oriented))} := by
    rw [Param.weights_eq_iff_char]
    intro z
    rw [Param.complexIn_archEmb,local_inf,χ.hecke_axis]
    simp only [Multiset.map_singleton,Multiset.sum_singleton,weightChar_alg]
  rcases (v.oriented_pair σ).mp hv with rfl|rfl
  · exact (Param.archWeights_comp _ v _ (isometry_archEmb _)).trans h
  · have he : Isometry ((starRingEnd ℂ).comp (archEmb v.Comp)) :=
      Complex.conjLIE.isometry.comp (isometry_archEmb _)
    refine (Param.archWeights_comp _ _ _ he).trans ?_
    rw [Param.weights_conj_archEmb,h]
    simp [algWeight_flip]

variable {χ : AlgHeckeChar F (QpBar p)} {w : ℤ}

lemma trace_fin [InflateRule] (h : Avatar.Realizes χ X) (v : FinPlace F) (hne : v.p.val ≠ p) :
    WeilTrace ι X (attach K e (χ.map ι.toRingHom)) v := by
  intro g _
  rw [InflateRule.trace _ (fun _ _ => by rw [local_fin,local_fin]),
    local_fin, AlgHeckeChar.val_map_φ, ← h.formula,
    Avatar.corrected_away _ _ v hne]
  rfl

lemma labels (hb : LabelBalanced χ.label (-w)) (ι : QpBar p ≃+* ℂ)
    (σ : F →+* ℂ) :
    (χ.map ι.toRingHom).label σ + (χ.map ι.toRingHom).label (ComplexEmbedding.conjugate σ)
      = -w :=
  hb ι.toRingHom _ _ (fun x => by rw [comp_embComp_symm_apply,comp_embComp_symm_apply]; rfl)

lemma signs (h : Avatar.Realizes χ X) (hb : LabelBalanced χ.label (-w)) :
    Signs ι X (attach K e (χ.map ι.toRingHom)) w := by
  intro v hv
  let a := (χ.map ι.toRingHom).label v.oriented
  have hi : Complex.I ^ w * (-1) ^ a = 1 := by
    have he : w = -(2*a) := by
      have h₀ := labels hb ι v.oriented
      rw [v.oriented_conj.mpr hv] at h₀
      change a + a = -w at h₀
      omega
    rw [he,zpow_neg,zpow_mul]
    rw [show Complex.I ^ (2:ℤ) = -1 from Complex.I_sq,inv_mul_cancel₀]
    exact zpow_ne_zero _ (by simp)
  rw [Param.jTrace,jTraceOf,ite_eq_left hv,local_inf,AlgHeckeChar.hecke_j _ _ hv,
    AlgHeckeChar.val_map_φ, ← h.formula, Avatar.corrected_inf, toGalois_j,
    mul_left_comm, hi, mul_one]
  rfl

variable [PeriodRings] [LocalWDData] [LocalAvatar]

lemma angles (h : Avatar.Realizes χ X) (hb : LabelBalanced χ.label (-w)) :
    Angles ι X (attach K e (χ.map ι.toRingHom)) w := by
  intro τ
  have he := labels hb ι (ι.toRingHom.comp τ)
  rw [arch,algWeight,h.ht,Multiset.map_singleton]
  rw [AlgHeckeChar.label_map_embComp] at *
  congr 2
  · omega
  · congr 1
    exact_mod_cast he

variable [InflateRule] [LocSM1 K] [LocalReciprocity] [SatakeAPI K] [ArchAPI K]

theorem realizable (h : Avatar.Realizes χ X) (hb : LabelBalanced χ.label (-w)) :
    LineMatch ι X (attach K e (χ.map ι.toRingHom)) w := by
  have hs : Satake ι X (attach K e (χ.map ι.toRingHom)) :=
    (satake_iff_weilTrace h.finitelyRamified).mpr (Avatar.eventually_away.mono fun v hv =>
      trace_fin h v hv)
  exact ⟨h.dim,h.geometric,(hs.hasWeight_iff w).mp (angles h hb).hasRadial.hasWeight,
    hs,trace_fin h,angles h hb,signs h hb⟩

variable [GeoAPI] [GlobalReciprocity]

theorem balanced (hg : X.Geometric) (hd : X.dim = 1)
    (hb : LabelBalanced (fun τ => (X.ht τ).sum) (-w)) :
    LineMatch ι X (aut K e ι X) w := by
  obtain ⟨χ,h⟩ := Avatar.classify hg hd
  simp only [h.ht,Multiset.sum_singleton] at hb
  have hh := realizable (K := K) (e := e) (ι := ι) h hb
  rw [hh.satake.aut_eq]
  exact hh

end MatchLine
end OAI.NumberTheory.Langlands.GaloisReciprocity
