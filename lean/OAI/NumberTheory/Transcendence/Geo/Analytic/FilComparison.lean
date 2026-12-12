module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.HolToSmooth
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormShFil
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormComparison
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute

/-! # The filtered comparison arrows

Same zigzag as `derivedOfHol` and `into`, but restricted to Fᵖ.
We prove the latter to be a quasi-isomorphism again, by softness.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X] {x : X} {p i : ℤ}

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

/-! ## Holomorphic comparison respects F -/

theorem isStalkFil_ofHol_Dx (a : HolOs x) :
    IsStalkFil ((ofHol x).f ((holDiffStalk x).Dx a)) 1 := by
  obtain ⟨U,hx,f,hf,rfl⟩ := exists_holGerm a
  rw [ofHol_Dx_holGerm hx hf]
  exact (isFil_d_ofFun hf).germ hx

theorem isStalkFil_ofHol_ι (a : (holDiffStalk x).Omega) :
    IsStalkFil ((ofHol x).f ((holDiffStalk x).ι a)) 1 := by
  induction a using Diff.omega_induction with
  | dx a => exact isStalkFil_ofHol_Dx a
  | dlog u =>
    rw [Diff.ι_dlog, Diff.units_Dlog, map_mul]
    exact (isStalkFil_ofHol_Dx _).mul_left _
  | add _ _ ha hb =>
    rw [map_add,map_add]
    exact ha.add hb
  | smul _ _ ha =>
    rw [map_smul,Diff.smul_def,map_mul]
    exact ha.mul_left _

theorem isStalkFil_ofHol {a : (holDiffStalk x).Forms}
    (h : a ∈ (holDiffStalk x).cdga.deg i) :
    IsStalkFil ((ofHol x).f a) i := by
  refine GA.Exterior.deg_induction h ?_ ?_ ?_ ?_
  · intro i
    rw [map_zero]; exact isStalkFil_zero i
  · intro
    exact isStalkFil_nonpos le_rfl _
  · intro m j a _ ih
    rw [map_mul, add_comm j]
    exact (isStalkFil_ofHol_ι m).mul ih
  · intro j a b _ _ ha hb
    rw [map_add]
    exact ha.add hb

variable (X p)

theorem shOfHol_mapsTo :
    (shOfHol X).cxHom.MapsTo ((holDiff X).cdga.cx.cut p) (shFil X p) := by
  intro x i a h
  by_cases hi : p ≤ i
  · exact (isStalkFil_ofHol a.property).mono hi
  · rw [h hi,map_zero]
    exact zero_mem _

def shOfHolFil :
    ((holDiff X).cdga.cx.cut p).cx.Hom (shFil X p).cx :=
  (shOfHol X).cxHom.restrict (shOfHol_mapsTo X p)

theorem shOfHolFil_ι :
    (shFil X p).ι.comp (shOfHolFil X p) =
      (shOfHol X).cxHom.comp ((holDiff X).cdga.cx.cut p).ι := rfl

theorem shOfHolFil_linear : (shOfHolFil X p).Linear ℂ :=
  (show (shOfHol X).cxHom.Linear ℂ from (shOfHol_const X).linear).restrict (shOfHol_mapsTo X p)

theorem derivedOfHol_fil :
    (shFil X p).ι.rg.comp (shOfHolFil X p).rg =
      (derivedOfHol X).comp ((holDiff X).cdga.cx.cut p).ι.rg := by
  rw [← CxSh.Hom.rg_comp, shOfHolFil_ι, CxSh.Hom.rg_comp]
  rw [← CxSh.Hom.rg_arrow (shOfHol X).cxHom]
  rfl

/-! ## Global to derived -/

variable {X p}

def topGermFil (x : X) (p : ℤ) :
    (cxFil X p).cx ⟶ₖ (shFil X p).cx.stalk x :=
  (topGerm x).restrict (germHom_mapsTo _)

theorem topGermFil_linear (x : X) (p : ℤ) : (topGermFil x p).Linear ℂ :=
  (topGerm_linear x).restrict (germHom_mapsTo _)

variable (X p)

def toGlobalFil : (cxFil X p).cx ⟶ₖ (shFil X p).cx.globalCx :=
  CxSh.toSection _ _ (fun x _ => topGermFil x p)
    (fun _ a U _ _ => global_topGerm a.val U)

theorem toGlobalFil_linear : (toGlobalFil X p).Linear ℂ :=
  fun i c a => CxSh.section_ext (fun x _ => topGermFil_linear x p i c a)

theorem toGlobal_fil :
    (shFil X p).ι.onGlobal.comp (toGlobalFil X p) =
      (toGlobal X).comp (cxFil X p).ι := rfl

theorem toGlobalFil_bijective (i : ℤ) : Function.Bijective ((toGlobalFil X p).f i) := by
  constructor
  · intro a b h
    exact Subtype.ext ((toGlobal_bijective i).injective
      (congrArg ((shFil X p).ι.onGlobal.f i) h))
  · intro s
    obtain ⟨a,e⟩ := (toGlobal_bijective i).surjective ((shFil X p).ι.onGlobal.f i s)
    have g (x : X) : (topGerm x).f i a =
        ((shFil X p).ι.app x).f i (((shFil X p).cx.gEval x).f i s) :=
      congrArg (((sh X).cx.gEval x).f i) e
    have ha : a ∈ cxFil X p ⊤ i := by
      rw [mem_cxFil, isFil_iff_germ]
      intro x _
      change (topGerm x).f i a ∈ shFil X p x i
      rw [g]
      exact (((shFil X p).cx.gEval x).f i s).property
    exact ⟨⟨a,ha⟩, CxSh.section_ext fun x _ => Subtype.ext (g x)⟩

def intoFil : (cxFil X p).cx ⟶ₖ (shFil X p).cx.Rsections :=
  (shFil X p).cx.intoRsections.comp (toGlobalFil X p)

theorem into_fil :
    (shFil X p).ι.rg.comp (intoFil X p) = (into X).comp (cxFil X p).ι := by
  rw [intoFil, ← Cx.Hom.comp_assoc, ← CxSh.Hom.intoRsections,
    Cx.Hom.comp_assoc, toGlobal_fil]
  rfl

theorem intoFil_linear : (intoFil X p).Linear ℂ :=
  (CxSh.intoRsections_linear _).comp (toGlobalFil_linear X p)

theorem soft_fil [ParacompactSpace X] [T2Space X] [HasBump X] :
    (shFil X p).cx.Soft := by
  intro i
  refine Sheets.soft_of_cutoff fun _ _ hk hl hd => ?_
  obtain ⟨s,hs,hk',hl'⟩ := exists_deg0_bump (X:=X) hk hl hd
  refine ⟨fun x v => ⟨s x • (show (sh X).piece i x from v.val), IsStalkFil.mul_left v.property _⟩,
    fun U _ h => ((sh X).piece i).good_smul (hs U) h, ?_, ?_⟩
  · intro x hx v
    apply Subtype.ext
    change s x • (show (sh X).piece i x from v.val) = _
    rw [hk' x hx,one_smul]
  · intro x hx v
    apply Subtype.ext
    change s x • (show (sh X).piece i x from v.val) = 0
    rw [hl' x hx,zero_smul]

theorem intoFil_qiso_of_paracompact [ParacompactSpace X] [T2Space X] [HasBump X] :
    (intoFil X p).Qiso :=
  ((soft_fil X p).qiso_intoRsections ⟨p,shFil_isGE⟩).comp
    ((toGlobalFil X p).qiso_of_bijective (toGlobalFil_bijective X p))

open TopologicalSpace in
theorem intoFil_qiso [MetrizableSpace X] [HasBump X] : (intoFil X p).Qiso :=
  letI := metrizableSpaceMetric X
  intoFil_qiso_of_paracompact X p

end Form
end OAI.NumberTheory.Transcendence.Analytic
