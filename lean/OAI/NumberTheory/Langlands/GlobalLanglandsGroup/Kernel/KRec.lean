module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KLabel
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
import OAI.NumberTheory.Langlands.LocalRam
import OAI.NumberTheory.Langlands.Square
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.ParamRoots
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.SU2.Classification

/-!
# Genuine parameter correspondence and Steinberg witness
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open _root_.NumberField BZ

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}

section

variable [FullLocalLaws K] [GenuineWeil K]
  {M : UPCusp v.Comp → Param P.W} (h : Labels P M)

open Param
include h

lemma desc (σ : UPCusp v.Comp) :
    ∃ y : UDual (LocalWeil v.Comp), y.toParam.comp P.proj = M σ := by
  let b : LocalWeil v.Comp →ₜ* P.W := P.projEquiv.symm
  have e : ((M σ).comp b).comp P.proj = M σ := by
    ext x
    rw [char_comp,char_comp]
    exact congrArg _ (P.projEquiv_symm_proj x)
  have hs : ((M σ).comp b).Simple := by
    rw [← simple_comp_of_denseRange _ _ P.proj_surjective.denseRange,e]
    exact h.simple σ le_top
  refine ⟨Param.irrep _ ((h.unitary σ le_top).comp b) hs,?_⟩
  rw [toParam_irrep,e]

lemma rec_exists :
    ∃ r : ScRec v.Comp, ∀ σ, (r.equiv σ).toParam.comp P.proj = M σ := by
  have inj := comp_injective_of_denseRange P.proj P.proj_surjective.denseRange
  choose s f using desc h
  have bi : Function.Bijective s := by
    constructor
    · intro σ τ e
      apply h.inj le_top le_top
      rw [← f, ← f,e]
    · intro y
      let x := y.val.comp P.proj
      have ex : x.toParam = y.toParam.comp P.proj := y.val.toParam_comp _
      obtain ⟨σ,e⟩ := h.onto x (by
        rw [← x.simple_toParam,ex,
          simple_comp_of_denseRange _ _ P.proj_surjective.denseRange]
        exact y.simple_toParam)
      refine ⟨σ, UDual.toParam_injective (inj ?_)⟩
      exact (f σ).trans (e.trans ex)
  refine ⟨⟨Equiv.ofBijective s bi,?_,?_,?_,?_⟩,f⟩
  · intro σ
    have d := h.dim σ le_top
    rw [← f,dim_comp,UDual.dim_toParam] at d
    exact d
  · intro σ
    change (s _).toParam = _
    apply inj
    change (s _).toParam.comp P.proj = (s σ).toParam.dual.comp P.proj
    rw [← dual_comp, f, f,h.dual]
  · intro σ χ hχ
    apply inj
    change (s _).toParam.comp P.proj = ((s σ).toParam * _).comp P.proj
    rw [comp_mul,f,f,h.twist σ χ hχ]
  · intro σ w
    obtain ⟨g,rfl⟩ := P.proj_surjective w
    have d := h.det σ g
    rw [← f,det_comp] at d
    exact d

public theorem rec_site :
    ∃ r : ScRec v.Comp,
      (∀ {n : ℕ} [NeZero n] (π : UCusp F n),
        (coeff K ι π).toParam.comp P.genuineLocFin = r.extend (π.loc v).toIrr) ∧
      (∀ σ, ((r.equiv σ).toParam.sp 0).artin =
        (FiniteRS.pairConductor σ.toIrr (.ofChar 1) : ℝ)) := by
  obtain ⟨r,d⟩ := rec_exists h
  refine ⟨r,?_,?_⟩
  · intro n _ π
    let q := P.proj.prodMap (ContinuousMonoidHom.id SU2)
    have qs : Function.Surjective q := by
      rintro ⟨w,u⟩
      obtain ⟨g,rfl⟩ := P.proj_surjective w
      exact ⟨(g,u),rfl⟩
    have e : ((coeff K ι π).toParam.comp P.genuineLocFin).comp q =
        (coeff K ι π).toParam.comp P.locFin := by
      ext ⟨g,u⟩
      rw [char_comp,char_comp,char_comp]
      exact congrArg _ (P.genuineLocFin_proj g u)
    apply comp_injective_of_denseRange q qs.denseRange
    dsimp only
    rw [e,h.eval (.loc le_top π), ScRec.extend,comp_multiset_sum,Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro b hb
    have ht := h.tempered (.loc le_top π) b hb
    rw [Function.comp_apply, ScRec.block, Param.block, ht, timeBlock_zero,
      comp_sp,d]
  · intro σ
    rw [← artin_comp_of_surjective _ _ P.compatible_proj P.proj_surjective P.map_ram_proj,
      comp_sp,d,h.artin]

end

section steinberg

open Param PuProof

variable [FullLocalLaws K] [GenuineWeil K] [AllClassification]
  {j : ClosureHom ℚ ℚ} (D : FindDict K j ⊤) (hs : StExists)

include D hs

lemma rat_inj {p : FinPlace ℚ} (Q : Prolong K j p) :
    Function.Injective Q.locSU := by
  apply (injective_iff_map_eq_one _).mpr
  intro u e
  obtain ⟨π,_,eπ,_⟩ := hs.untwisted p
  obtain ⟨M,d⟩ := D p Q
  have h := d.eval (.loc le_top π)
  rw [eπ,st₂,Seg.blocks_st,Multiset.map_singleton,Multiset.sum_singleton] at h
  change _ = (M (UPCusp.triv _)).sp 1 at h
  have e' := congrArg (fun x => x.comp (.inr ..)) h
  rw [comp_sp_inr,d.dim _ le_top,show (UPCusp.triv p.Comp).rank = 1 from rfl,one_smul] at e'
  have f (x : SU2) : (coeff K j π).toParam.char (Q.locSU x) = 2 * x.re := by
    have hx := congrArg (fun y => y.char x) e'
    rw [char_comp,char_comp,char_sym,SU2.char_sym_one] at hx
    exact hx
  have hu := f u
  rw [e, ← map_one Q.locSU,f,SU2.re_one,Complex.ofReal_one] at hu
  apply u.re_eq_one.mp
  exact_mod_cast (mul_left_cancel₀ (by norm_num) hu).symm

lemma inj (P : Prolong K ι v) : Function.Injective P.locSU := by
  let f := algebraMap ℚ F
  let Q := Prolong.std K j (Place.finite (v.restrict f))
  obtain ⟨b,_⟩ := LocalArc.exists_mapBar Q P f rfl
  obtain ⟨c,hc⟩ := b.movesFinite.inner
  intro x y e
  have h := rat_inj D hs Q ((hc x).symm.trans ((congrArg _ e).trans (hc y)))
  exact mul_left_cancel (mul_right_cancel h)

/-- With genuine Weil group seen already, use the Steinberg witness. -/
public theorem genuine_of_st : GenuineLocal K where
  locFin_injective P := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨w,u⟩ e
    have h := P.gal_locFin (w,u)
    rw [e,map_one] at h
    have hw : w = 1 := by
      apply P.proj_injective
      apply LocalWeil.injective_toGalois
      apply P.galMap_loc_injective
      rw [map_one,map_one,map_one]
      exact h.symm
    subst w
    exact Prod.ext rfl (inj D hs P (e.trans (map_one _).symm))

end steinberg

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
