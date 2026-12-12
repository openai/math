module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PathPeriods
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.RationalForm
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairExtract
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds

/-!
# Relative Hodge classes for cusp forms

For a modular curve model, identify weight and Hodge filtration in
H¹ relative to the cusps and show detection by symbols. Deduce the
absolute period transport formula.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry UpperHalfPlane CongruenceSubgroup
open scoped ComplexConjugate MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

open OAI.NumberTheory.Transcendence.MixedTate.Modular Analytic Geo Cell

attribute [local irreducible] toForm asForm Cell.coh Cx.Hom.H Deligne.extend
  DiffSpace.sections LogFam.space SFT.extractD SFT.extractB pairExtractD

variable {M : ℕ} (S : CurveModel M)

local notation "qι" => algebraMap ℚ ℂ
local notation "W'" => S.pairCell.W qι ℂ 1
local notation "F'" => S.pairCell.F qι 1 1
local notation "conjB" => S.pairCell.barB qι 1

theorem symTest_bar (γ : SL(2,ℤ)) (x : S.H) :
    S.symTest γ (conjB x) = conj (S.symTest γ x) :=
  S.symTest_post γ (starRingEnd ℂ).toAddMonoidHom _

theorem detect_class (f g : Forms M)
    (h : ∀ γ ∈ Gamma1 M, S.symTest γ (S.cuspClass f + conjB (S.cuspClass g)) = 0) :
    f = 0 ∧ g = 0 := by
  have := S.neZero
  simp only [map_add, symTest_bar, symTest_cuspClass] at h
  obtain ⟨hf,hg⟩ := detect (of_gamma1 f) (of_gamma1 g) (invAt f) (invAt g) h
  exact ⟨DFunLike.coe_injective hf, DFunLike.coe_injective hg⟩

theorem detect_forget (f g : Forms M)
    (h : S.forget (S.cuspClass f + conjB (S.cuspClass g)) = 0) :
    f = 0 ∧ g = 0 :=
  S.detect_class f g fun _ hγ => S.symTest_loop hγ h

theorem cuspClass_injective : Function.Injective S.cuspClass := by
  refine (injective_iff_map_eq_zero S.cuspClass).mpr fun f h =>
    (S.detect_forget f 0 ?_).1
  simp [h]

variable [Mixed]

/-- Boundary detected by weight zero. -/
theorem mem_W_zero (x : S.H) : x ∈ W' 0 ↔ S.forget x = 0 := by
  constructor
  · intro hx
    have : S.forget x ∈ (single S.X).W qι ℂ 1 0 := pullB_mem_W (inCone (singleMap S.bd)) hx
    rwa [projective_W_bot _ _ _ zero_lt_one, Submodule.mem_bot] at this
  · intro hx
    obtain ⟨y,rfl⟩ :=
      (exact_δS_pullS (SFT.anFunctor Qc) ℂ (singleMap S.bd) (show (0:ℤ)+1=1 from rfl) x).mp hx
    apply δB_mem_W
    rw [projective_W_top _ _ _ le_rfl]
    trivial

theorem W_top : W' 1 = ⊤ := by
  refine top_unique (fun x _ => ?_)
  have hf : MapsHodge qι qι S.forget :=
    mapsHodge_pullB _ _ (inCone (singleMap S.bd))
  have : S.forget x ∈ (W' 1).map S.forget := by
    rw [hf.map_W 1, projective_W_top _ _ _ le_rfl, inf_top_eq]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy,e⟩ := this
  have : x-y ∈ W' 0 := by rw [mem_W_zero, map_sub, e, sub_self]
  exact sub_add_cancel x y ▸ (W' 1).add_mem
    ((S.pairCell.isOpposed qι 1).monoW zero_le_one this) hy

theorem decompF (x : S.H) :
    ∃ y z : F', ∃ w, S.forget w = 0 ∧ x = w + y.val + conjB z.val := by
  have h := (S.pairCell.isOpposed qι 1).spanning 1 1 1 rfl
  rw [S.W_top, top_inf_eq, top_inf_eq] at h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (h (Submodule.mem_top (x := x)))
  obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
  refine ⟨⟨y,hy⟩, ⟨conjB v,hv⟩, w, (S.mem_W_zero w).mp hw, ?_⟩
  rw [barB_barB]

/-- Differential of a top relative class via forgetting. -/
def extract : F' →ₗ[ℂ] Form (S.X.pt Qc) :=
  (S.X.extractB qι 1).comp (S.forget.restrict fun _ hx =>
    pullB_mem_F (inCone (singleMap S.bd)) hx)

theorem extract_val (x : F') :
    S.extract x = S.X.extractB qι 1 ⟨S.forget x.val,
      pullB_mem_F (inCone (singleMap S.bd)) x.property⟩ := rfl

open ModularForm
variable [Extraction]

/-- A relative class in F¹ with rational de Rham coordinates comes from
a cusp form with rational Fourier coefficients. -/
theorem periodF_cuspClass (x : S.pairCell.FD 1 1) :
    ∃ f : Forms M, S.pairCell.period qι 1 x.val = S.cuspClass f ∧
      S.extract (S.pairCell.periodF qι 1 1 x) = S.df f ∧
      ∀ (σ : ℂ ≃+* ℂ) (n : ℕ),
        σ ((qExpansion 1 f).coeff n) = (qExpansion 1 f).coeff n := by
  obtain ⟨f,hf,hq⟩ := S.rational_df (pairExtractD S.bd 1 x)
  refine ⟨f, S.bijective_readSmooth.injective ?_, ?_, hq⟩
  · rw [read_cuspClass, hf]
    have e := relRestrictSmooth_period_pairForm qι (pairFormCycle_pairExtractD qι x)
    rw [map_zero, pairForm_pairExtractD qι] at e
    exact e
  · rw [hf, pairExtractD_apply, ← SFT.extractB_periodF, extract_val]
    congr 1
    exact Subtype.ext (period_pullD qι 1 (inCone (singleMap S.bd)) x.val).symm

theorem exists_form (y : F') :
    ∃ f, y.val = S.cuspClass f ∧ S.extract y = S.df f := by
  induction y using (S.pairCell.isBC_periodF qι 1 1).induction with
  | smul c x =>
    obtain ⟨f,hf,he,-⟩ := S.periodF_cuspClass x
    exact ⟨c • f, by rw [map_smul, ← hf]; rfl,
      by rw [map_smul, map_smul, he]⟩
  | add x y hx hy =>
    obtain ⟨f,hf,he⟩ := hx
    obtain ⟨g,hg,he'⟩ := hy
    exact ⟨f + g, by rw [map_add, ← hf, ← hg]; rfl,
      by rw [map_add, map_add, he, he']⟩

theorem cuspClass_mem (f : Forms M) : S.cuspClass f ∈ F' := by
  obtain ⟨y,z,w,hw,e⟩ := S.decompF (S.cuspClass f)
  obtain ⟨g,hg,-⟩ := S.exists_form y
  obtain ⟨h,hh,-⟩ := S.exists_form z
  have eq : g - f = 0 := (S.detect_forget (g-f) h (by
    rw [map_sub, e, ← hg, ← hh]
    simp only [map_add,map_sub,hw]; abel)).1
  rw [← sub_eq_zero.mp eq, ← hg]
  exact y.prop

theorem forget_cuspClass_mem (f : Forms M) :
    S.forget (S.cuspClass f) ∈ (single S.X).F qι 1 1 :=
  pullB_mem_F (inCone (singleMap S.bd)) (S.cuspClass_mem f)

theorem extractB_cuspClass (f : Forms M) :
    S.X.extractB qι 1 ⟨_, S.forget_cuspClass_mem f⟩ = S.df f := by
  obtain ⟨g,hg,he⟩ := S.exists_form ⟨_,S.cuspClass_mem f⟩
  obtain rfl : f = g := S.cuspClass_injective hg
  rw [extract_val] at he
  exact he

theorem decomp (x : S.H) :
    ∃ w f g, S.forget w = 0 ∧ x = w + (S.cuspClass f + conjB (S.cuspClass g)) := by
  obtain ⟨y,z,w,hw,rfl⟩ := S.decompF x
  obtain ⟨_,hf,-⟩ := S.exists_form y
  obtain ⟨_,hg,-⟩ := S.exists_form z
  rw [hf,hg,add_assoc]
  exact ⟨_,_,_,hw,rfl⟩

theorem symTest_inj {x : S.H} (h : ∀ γ, S.symTest γ x = 0) : x = 0 := by
  refine S.symTest_detect ?_ h
  obtain ⟨w,f,g,hw,rfl⟩ := S.decomp x
  obtain ⟨rfl,rfl⟩ := S.detect_class f g (fun γ hγ => by
    simpa only [map_add,S.symTest_loop hγ hw,zero_add] using h γ)
  simpa using hw

include S in
theorem symbols_gal [GaloisTheory] [Weight.Theory] (σ : Gal(ℂ/ℚ))
    (f : Newform) (h : f.level ∣ M) :
    ∃ a b : ℂ, ∀ γ, σ (symbol γ f) =
      a * symbol γ (f.gal σ) + b * conj (symbol γ (f.gal σ).bar) := by
  have := S.neZero
  let g : Forms M := f.global.bundle ((invAt f.form).mono (gamma1_le h))
  obtain ⟨w,u,v,hw,e⟩ := S.decomp
    (S.pairCell.postS (SFT.anFunctor Qc) 1 σ.toRingHom.toAddMonoidHom (S.cuspClass g))
  refine Transport.symbols σ f h u v (fun γ hγ => ?_)
  have a := congrArg (S.symTest γ) e
  rw [symTest_post, symTest_cuspClass, map_add, map_add, S.symTest_loop hγ hw,
    symTest_bar, symTest_cuspClass, symTest_cuspClass, zero_add] at a
  exact a

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Elliptic

/-- Transport on the absolute period lattice generators. -/
theorem PeriodsGal.assemblyStep [Geo.Mixed] [Geo.Extraction]
    [GaloisTheory] [Weight.Theory] [Models] : PeriodsGal := by
  intro σ f
  obtain ⟨S⟩ := Models.exists_model _ f.level_ge_five
  obtain ⟨a,b,e⟩ := S.toCurveModel.symbols_gal σ f dvd_rfl
  refine ⟨a,b,fun γ hγ => ?_⟩
  rw [f.period_eq hγ, e, (f.gal σ).period_eq, (f.gal σ).bar.period_eq]
  · rwa [Newform.bar, GaloisTheory.gal_level,GaloisTheory.gal_level]
  · rwa [GaloisTheory.gal_level]

end OAI.NumberTheory.Transcendence.MixedTate.Modular
