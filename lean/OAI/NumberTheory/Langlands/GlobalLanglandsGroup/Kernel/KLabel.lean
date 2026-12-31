module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KMotion
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuGeometry
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
import OAI.NumberTheory.Langlands.Param.EulerOps
import OAI.NumberTheory.Langlands.LocalIndependence
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
import OAI.NumberTheory.Langlands.BZ.RankOne

/-!
# Refining the local dictionary
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open Langlands

open _root_.NumberField Langlands.BZ

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}

open PuProof Langlands.Param

/-- Compatibility of the forgetful map (two facts needed of BZ theory). -/
public structure Operations (L : Type) [NontriviallyNormedField L] [LocalFld L]
    [IsUltrametricDist L] : Prop where
  dual (σ : UPCusp L) : σ.dual.toIrr = σ.toIrr.dual
  twist (σ : UPCusp L) (χ : LocalChar L) (hχ : χ.IsUnitary) :
    (σ.twist χ).toIrr = σ.toIrr.twist χ

variable (P)

/-- Additional properties of a dictionary (after the inverse theorem). -/
public structure Labels (M : UPCusp v.Comp → Param P.W) : Prop
    extends Dictionary ⊤ (Match ⊤ P) M where
  onto (x : URep.Class P.W) : x.Simple → ∃ σ, M σ = x.toParam
  det (σ) (w) : (M σ).det w = σ.toIrr.central (LocalWeil.classGeom _ (P.proj w))
  dual (σ) : M σ.dual = (M σ).dual
  twist (σ) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) :
    M (σ.twist χ) = M σ * χ.toParam.comp P.proj
  artin (σ) : ((M σ).sp 0).artin = (FiniteRS.pairConductor σ.toIrr (.ofChar 1) : ℝ)

variable {P} {M : UPCusp v.Comp → Param P.W} (D : Dictionary ⊤ (Match ⊤ P) M)

include D

section onto

variable [FullLocalBasic K] [Corr K]

omit D in
lemma found (x : URep.Class P.W) (hx : x.Simple) :
    ∃ (n : ℕ) (_ : NeZero n) (π : UCusp F n),
      x.toParam ≤ (coeff K ι π).toParam.comp P.locW := by
  obtain ⟨y,hy⟩ := occurs P x hx
  obtain ⟨z,hz,_,u,hu⟩ := find_comp _ hx hy
  have : NeZero z.dim := ⟨(URep.Class.dim_pos_of_simple hz).ne'⟩
  obtain ⟨π,h⟩ := Corr.surjective K ι z hz rfl
  refine ⟨_,inferInstance,π,?_⟩
  rw [h, ← URep.Class.toParam_comp, hu, URep.Class.toParam_add]
  exact le_self_add

lemma onto (x : URep.Class P.W) (hx : x.Simple) : ∃ σ, M σ = x.toParam := by
  have hs := (URep.Class.simple_toParam x).mpr hx
  obtain ⟨n,_,π,h⟩ := found x hx
  have e : (coeff K ι π).toParam.comp P.locW =
      ((coeff K ι π).toParam.comp P.locFin).comp (.inl ..) := by
    ext
    rw [char_comp,char_comp,char_comp]
    rfl
  rw [e, D.eval (.loc le_top π)] at h
  generalize ((π.loc (.finite v)).toIrr.blocks) = bs at h
  induction bs using Multiset.induction_on with
  | empty =>
    simp at h
    exact (hs.ne_zero h).elim
  | @cons s bs ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,comp_add,hs.le_add_iff,comp_sp_inl] at h
    rcases h with h|h
    · refine ⟨s.base, ((hs.le_simple (D.simple _ le_top)).mp ?_).symm⟩
      generalize s.ht + 1 = k at h
      induction k with
      | zero => simpa using h.trans (by simp)
      | succ k ind =>
        rw [succ_nsmul,hs.le_add_iff] at h
        exact h.elim ind id
    · exact ih h

end onto

variable {n : ℕ} [NeZero n]

lemma at_fin {π : UCusp F n} {σ : UPCusp v.Comp}
    (e : (π.loc (.finite v)).toIrr = σ.toIrr) :
    (coeff K ι π).toParam.comp P.locFin = (M σ).sp 0 :=
  D.single (e ▸ Match.loc le_top π)

lemma at_W {π : UCusp F n} {σ : UPCusp v.Comp}
    (e : (π.loc (.finite v)).toIrr = σ.toIrr) :
    M σ = (coeff K ι π).toParam.comp P.locW := by
  have h : (coeff K ι π).toParam.comp P.locW =
      ((coeff K ι π).toParam.comp P.locFin).comp (.inl ..) := by
    ext
    rw [char_comp,char_comp,char_comp]
    rfl
  rw [h,at_fin D e,comp_sp_inl]
  simp

variable [WeakCorr K] [HasPicard K] [FullLocalPicard K] [TwistCorr K]
    [HasNonarchAdmissibility] [HasFlath]

lemma det (gf : Globalization F) (σ : UPCusp v.Comp) (w) :
    (M σ).det w = σ.toIrr.central (LocalWeil.classGeom _ (P.proj w)) := by
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  obtain ⟨π,e,_⟩ := gf.single v σ
  rw [at_W D e,det_comp,URep.Class.det_toParam,MonoidHom.comp_apply,TwistCorr.det,
      ← congrArg Irr.central e,HilbDual.central_toIrr,UCusp.central_loc]
  change (π.central (picardGeom K ι (P.locFin (w,1))) : ℂ) = _
  rw [picard_fin_geom]
  rfl

lemma get_dual (gf : Globalization F) (op : Operations v.Comp) (σ : UPCusp v.Comp) :
    M σ.dual = (M σ).dual := by
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  obtain ⟨π,e,_⟩ := gf.single v σ
  have e' : (π.dual.loc (.finite v)).toIrr = σ.dual.toIrr := by
    rw [op.dual, UCusp.loc_dual, HilbDual.toIrr_dual, e]
  rw [at_W D e, at_W D e', WeakCorr.dual, URep.Class.toParam_dual,dual_comp]

lemma twist (gf : Globalization F) (op : Operations v.Comp) (he : CharacterExtension F)
    (σ : UPCusp v.Comp) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) :
    M (σ.twist χ) = M σ * χ.toParam.comp P.proj := by
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  obtain ⟨π,e,_⟩ := gf.single v σ
  obtain ⟨μ,hu,hx,_⟩ := he.single v χ hχ
  have e' : ((π.twist μ hu).loc (.finite v)).toIrr = (σ.twist χ).toIrr := by
    rw [op.twist _ _ hχ, UCusp.loc_twist, HilbDual.toIrr_detTwist,e,hx]
  rw [at_W D e, at_W D e', TwistCorr.twist,URep.Class.toParam_mul,comp_mul]
  congr 1
  ext w
  erw [char_comp, URep.Class.char_toParam, URep.Class.char_lineUnit]
  change (μ (picardGeom K ι (P.locFin (w,1))) : ℂ) = _
  rw [picard_fin_geom, char_comp, LocalChar.char_toParam, ← hx]
  rfl

variable [PrimeDistribution K] [FullLocalLaws K] [Pu K]
    [FiniteRS.PairTheory] [Satake.Law] [Satake.Classify] [ParamFamily.EulerTheory]

open Langlands.FiniteRS

section conductor
omit D
variable (K ι)

lemma trivial_char (w : FinPlace F) :
    ((UCusp.trivial F).loc (.finite w)).toIrr = .ofChar 1 := by
  refine (Irr.eq_ofChar_iff ..).mpr ⟨rfl,?_⟩
  rw [HilbDual.central_toIrr, UCusp.central_loc,UCusp.central_trivial]
  rfl

lemma spherical_artin (π : UCusp F n) (w : FinPlace F)
    (h : (π.loc (.finite w)).Spherical) :
    ((coeff K ι π).toParam.fullFamily.finite w).artin = 0 := by
  let X := (coeff K ι π).toParam
  rw [artin_eq_zero,← card_eulerRoots_eq]
  change (X.comp _).eulerRoots.card = (X.comp _).dim
  rw [dim_comp,URep.Class.dim_toParam,WeakCorr.dim]
  change ((coeff K ι π).euler.roots w).card = n
  rw [(Pu.ok ι).standard_roots le_top, PairRoots.symm,
    PairSpherical.roots_std ((HilbDual.spherical_toIrr _).mpr h), h.satake_toIrr]
  exact h.laws.card

variable {K ι} (P)

lemma compare_artin (π : UCusp F n) (hs : ∀ w : FinPlace F, w ≠ v → (π.loc w).Spherical) :
    ((coeff K ι π).toParam.comp P.locFin).artin =
      (FiniteRS.pairConductor (π.loc v).toIrr (.ofChar 1) : ℝ) := by
  have h := (Pu.ok (K := K) ι).pair le_top le_top π (UCusp.trivial F)
  rw [coeff_trivial,mul_one] at h
  have hc := congrArg EulerData.conductor h
  rw [URep.Class.euler,fullEuler_conductor,URep.Class.dim_toParam,WeakCorr.dim,
    UCusp.pair, AutoFamily.pair_conductor,mul_one,
    finprod_eq_single _ v,finprod_eq_single _ v,
    AutoFamily.pairConductor,trivial_char,fullFamily_artin_eq _ P] at hc
  · apply (Real.strictMono_rpow_of_base_gt_one (show (1:ℝ) < v.q by exact_mod_cast v.one_lt_q)).injective
    dsimp only
    rw [Real.rpow_intCast]
    exact mul_left_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr (Int.cast_ne_zero.mpr
      (discr_ne_zero F)))) hc
  · intro w hw
    rw [AutoFamily.pairConductor,trivial_char,
      PairSpherical.conductor_std ((HilbDual.spherical_toIrr _).mpr (hs _ hw)),zpow_zero]
  · intro w hw
    rw [spherical_artin K ι π w (hs _ hw), Real.rpow_zero]

end conductor

public theorem labels [Corr K] (gf : Globalization F) (op : Operations v.Comp)
    (he : CharacterExtension F) : Labels P M where
  toDictionary := D
  onto := onto D
  det := det D gf
  dual := get_dual D gf op
  twist := twist D gf op he
  artin σ := by
    have : NeZero σ.rank := ⟨σ.pos.ne'⟩
    obtain ⟨π,e,hs⟩ := gf.single v σ
    rw [← at_fin D e, compare_artin P π hs,e]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
