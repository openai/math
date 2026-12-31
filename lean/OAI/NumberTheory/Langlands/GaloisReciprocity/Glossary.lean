module

public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Interpret
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Simultaneous

import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic

import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Some interpretation lemmas

For real twists we verify the a.e. criterion is indifferent to
which parameter model or geometric Frobenius lift is used.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.Filter GlobalLanglandsGroup _root_.NumberField WeilDegree
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {p : ℕ} [Fact p.Prime]

/-- L-algebraicity in character terms. -/
lemma lAlg_iff_character (σ : RealCusp F n) :
    σ.LAlg ↔
    ∀ τ : F →+* ℂ, ∃ t : Multiset (ℤ × ℤ), ∀ z : ℂˣ,
      (σ.params.infinite (InfinitePlace.mk τ)).char (Param.complexIn (archExtension τ) z) =
        (t.map fun a => z.val ^ a.1 * conj z.val ^ a.2).sum := by
  simp_rw [← algebraic_weights_iff, ← all_lIntegral_iff]
  rfl

section

variable [NeZero n]

lemma almost_always_unramified [IsobarSatake] (σ : RealCusp F n) :
    ∀ᶠ v in cofinite, (σ.params.finite v).Unramified := by
  filter_upwards [IsobarSatake.unramified (Isobar.of σ.π)] with v hv
  simpa [RealCusp.params, IsobarSatake.iff_unramified, Isobar.params_of] using hv


lemma wd_eval {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [TotallyDisconnectedSpace W]
    (P : Param (W × SU2)) (hP : P.Unramified)
    (D : WD ℂ W) (h : D.cl = P.wd) (g : W) (hg : deg g = -1) :
    D.r.euler g = P.rep.euler ((frob W)⁻¹, 1) := by
  have ht : D.toParam = P := by simpa using congrArg WD.Class.toParam h
  have hr : P.weilPart = D.r.toParam D.openKer.isContinuous := by rw [← ht, WD.weilPart_toParam]
  rw [FRep.euler_eq, FRep.euler_eq]
  have eq : D.r.roots g = P.roots ((frob W)⁻¹, 1) := by
    rw [← hP.eulerRoots_frob, P.eulerRoots_of_frob g hg, hP.eulerPart_eq,
      hr, FRep.roots_toParam]
  rw [eq]
  rfl

/-- Literal WD version of the criterion, for fixed decomposition maps as
usual and any choices of geometric Frobenius on each side. -/
theorem reciprocal_iff_wd [IsobarSatake]
    (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) (h : X.FinitelyRamified)
    (σ : RealCusp F n)
    (D : ∀ v : FinPlace F, WD ℂ (LocalWeil v.Comp))
    (hD : ∀ v, (D v).cl = (σ.params.finite v).wd)
    (g : ∀ v : FinPlace F, LocalWeil v.Comp) (hg : ∀ v, deg (g v) = -1)
    (y : ∀ v : FinPlace F, AbsGal v.Comp)
    (hy : ∀ v, AbsGal.degree _ (y v) = Multiplicative.ofAdd (-1)) :

    Reciprocal ι X σ ↔
      ∀ᶠ v in cofinite,
        (D v).r.euler (g v) = ((X.loc v).euler (y v)).map ι.toRingHom := by
  apply eventually_congr
  filter_upwards [almost_always_unramified σ, h] with v hσ hv
  have he : (X.loc v).ρ (y v) = (X.loc v).ρ (AbsGal.gFrob _) :=
    FRep.Unramified.eq_of_degree hv (by simp [hy])
  rw [wd_eval _ hσ _ (hD v) _ (hg v)]
  have : (X.loc v).euler (y v) = X.euler v.gFrob := by
    rw [FRep.euler, FRep.charpoly, he]; rfl
  rw [this]

/-- Hilbert realization of the real norm twist of the chosen unitary
representative. -/
noncomputable abbrev cuspModel (σ : RealCusp F n) :
    HilbRep (MGL n (Adele F)) :=
  σ.π.rep.twist ((HeckeChar.normPow F σ.exponent).comp (MGL.classDet n F))

lemma norm_model (σ : RealCusp F n) (t : Multiplicative ℝ) (x : σ.π.rep) :
    ‖(cuspModel σ).ρ (MGL.split n F t) x‖ = Real.exp (t.toAdd * σ.exponent) * ‖x‖ := by
  unfold cuspModel
  rw [HilbRep.twist_ρ, norm_smul, σ.π.unitary]
  change ‖(HeckeChar.normPow F σ.exponent (MGL.classDet n F _) : ℂ)‖ * _ = _
  rw [HeckeChar.norm_normPow, Complex.ofReal_re,
    MGL.classDet_apply, IdeleClass.modulus_mk]
  change MGL.detNorm (MGL.split n F t) ^ σ.exponent * _ = _
  rw [MGL.detNorm_split, ← Real.exp_mul]

lemma iso_model_exponent {σ τ : RealCusp F n}
    (h : (cuspModel σ).IsIso (cuspModel τ)) : σ.exponent = τ.exponent := by
  obtain ⟨e, he⟩ := h
  obtain ⟨x, hx⟩ := exists_ne (0 : σ.π.rep)
  have hn := congrArg norm (he (MGL.split n F (Multiplicative.ofAdd 1)) x)
  rw [e.norm_map, norm_model, norm_model, e.norm_map] at hn
  simpa using mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) hn

/-- No overcounting: the pair convention classifies up to isometric
intertwining isomorphism. -/
lemma model_iso_iff (σ τ : RealCusp F n) :
    (cuspModel σ).IsIso (cuspModel τ) ↔ σ = τ := by
  refine ⟨fun h => ?_, by rintro rfl; exact ⟨.refl ℂ _, fun _ _ => rfl⟩⟩
  have he := iso_model_exponent h
  obtain ⟨e, hι⟩ := h
  have hu : σ.π.rep.Intertwines τ.π.rep e := by
    intro g x
    have hg := hι g x
    rw [HilbRep.twist_ρ, map_smul, HilbRep.twist_ρ, he] at hg
    exact smul_right_injective _ (Units.ne_zero _) hg
  have hd : σ.π.base.diagonal = τ.π.base.diagonal := by
    rw [← HilbDual.diagonal_rep, ← HilbDual.diagonal_rep]
    unfold HilbRep.diagonal
    rw [← e.surjective.range_comp]
    congr 1
    funext x g
    dsimp [Function.comp]
    rw [← hu, e.inner_map_map]
  rcases σ with ⟨⟨⟨⟩, _⟩, _⟩
  rcases τ with ⟨⟨⟨⟩, _⟩, _⟩
  dsimp at hd he
  subst hd
  subst he
  rfl

end

variable [PeriodRings]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [HasCoeff K]
  {e : ClosureHom ℚ F} {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)} {π : UCusp F n} {w : ℤ} {R : Param (ZF K e)}

/-- Uniqueness under the every-good criterion. -/
lemma ForwardSpec.unique_good (h : ForwardSpec K e ι X w π R)
    (hg : X.Geometric) {τ : UCusp F n}
    (ht : ∀ v, X.Good v → τ.satake v = normalizedRoots ι X w v) :
    τ = π :=
  h.unique τ (hg.eventually_good.mono ht)

end OAI.NumberTheory.Langlands.GaloisReciprocity
