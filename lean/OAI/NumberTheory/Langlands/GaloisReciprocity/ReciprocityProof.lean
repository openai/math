module

public import OAI.NumberTheory.Langlands.CoreReciprocity
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Proof of the reciprocity formulation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

open _root_.NumberField

variable [HasCoeff K] [ParamCorr K] [RealCuspCorr K] [LocCompatible K] {n : ℕ} [NeZero n]

variable (K e)

lemma realCusp_params (σ : RealCusp F n) :
    σ.params = (σ.coeff K e).locFamily := by
  unfold RealCusp.params RealCusp.coeff
  rw [ParamCorr.cusp K e]
  apply ParamFamily.ext
  · exact (RealCuspCorr.dim (K := K) e σ).symm
  · funext v
    exact (Param.locFin_twist (coeff K e σ.π).toParam v _).symm
  · funext v
    exact (Param.locInf_twist (coeff K e σ.π).toParam v _).symm

open _root_.Polynomial in
lemma euler_map_eq_roots_iff
    {G H : Type} [Group G] [Group H] (A : FRep ℂ G) (B : FRep (QpBar p) H)
    (f : QpBar p →+* ℂ) (g : G) (h : H) :
    A.euler g = (B.euler h).map f ↔ A.roots g = (B.roots h).map f := by
  have hr (P : Polynomial (QpBar p)) : (P.map f).reverse = P.reverse.map f := by
    ext
    rw [coeff_reverse, natDegree_map, coeff_map, coeff_map, coeff_reverse]
  have hs := B.splits_charpoly h
  simp only [FRep.roots]
  rw [← hs.roots_map]
  constructor
  · intro he
    rw [← A.reverse_euler, he, hr, B.reverse_euler]
  · intro he
    rw [FRep.euler, FRep.euler, ← hr]
    congr 1
    rw [(A.splits_charpoly g).eq_prod_roots_of_monic (A.charpoly_monic g), he]
    exact ((hs.map f).eq_prod_roots_of_monic ((B.charpoly_monic h).map f)).symm

lemma reciprocal_iff (σ : RealCusp F n) :
    Reciprocal ι X σ ↔ Satake ι X (σ.coeff K e) := by
  simp_rw [Reciprocal, realCusp_params K e, euler_map_eq_roots_iff, Satake, Param.gFrobRoots_eq]
  rfl

lemma realCusp_lAlg (σ : RealCusp F n) :
    σ.LAlg ↔ (σ.coeff K e).LAlg := by
  simp_rw [RealCusp.LAlg, realCusp_params K e]
  rfl

variable [PeriodRings] [LocalWDData] [SatakeAPI K] [FinMatch K] [ArchMatch K]

include K e

lemma allPlaces_of_reciprocal (σ : RealCusp F n)
    (hx : IrredGeom n X) (hm : Reciprocal ι X σ)
    {w : ℤ} (hw : X.HasWeight ι w) (ha : -X.arithWeight = (w : ℚ)) :
    σ.LAlg ∧ AllPlaces ι X σ w := by
  have hg := hx.2.1
  have hs := (reciprocal_iff K e _).mp hm
  obtain ⟨hang, hsign⟩ := ArchMatch.spec (K := K) e hg hw
  rw [hs.aut_eq] at hang hsign
  refine ⟨(realCusp_lAlg K e _).mpr hang.lAlg, ?_⟩
  have hu := (coeff K e σ.π).unitary_toParam
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : σ.exponent + (w : ℝ)/2 = 0 := by
      rw [← RealCuspCorr.unitary (K := K) e]
      push_cast
      exact (hs.hasWeight_iff w).mpr hw
    linarith
  · intro v
    rw [ParamCorr.cusp K e]
    exact hu.comp (locFin K e v)
  · intro v
    rw [ParamCorr.cusp K e]
    exact hu.comp (locInf K e v)
  · intro v
    rw [realCusp_params K e, ← hs.aut_eq]
    exact FinMatch.actual e ι hg hx.1.semisimple v
  · intro τ
    rw [realCusp_params K e]
    exact hang τ
  · intro v hv
    rw [realCusp_params K e, hsign v hv, Param.jTrace, jTraceOf, ite_eq_left hv]
    rfl

variable [LiftAPI K] [Weak K] [Backward K]

theorem reciprocity_of_inputs
    (pure : ∀ X : FRep (QpBar p) (AbsGal F), X.Geometric → X.Simple →
      ∃ w : ℤ, X.HasWeight ι w ∧ -X.arithWeight = (w : ℚ)) :
    Reciprocity F ι n where
  forward {X} hx := by
    have hl := Weak.lift K e ι hx.2.1
    obtain ⟨σ, he⟩ := RealCuspCorr.surjective e _ (hl.simple_iff.mpr hx.1)
      (hl.satake.dim.trans hx.2.2)
    refine ⟨σ, (reciprocal_iff K e _).mpr ?_, ?_⟩
    · rw [he]; exact hl.satake
    · intro τ hτ
      exact RealCuspCorr.injective e
        (((reciprocal_iff K e τ).mp hτ).aut_eq.symm.trans he.symm)
  all_places hx hm := by
    obtain ⟨w, hw, ha⟩ := pure _ hx.2.1 hx.1
    obtain ⟨h, h'⟩ := allPlaces_of_reciprocal K e _ hx hm hw ha
    exact ⟨h, w, h'⟩
  backward {σ} h := by
    obtain ⟨X, hg, hs, hm⟩ := (Backward.autImage ι ((realCusp_lAlg K e σ).mp h)).simple
      (RealCuspCorr.simple e σ)
    exact ⟨X, ⟨hs, hg, hm.dim.symm.trans (RealCuspCorr.dim _ _)⟩,
      (reciprocal_iff K e σ).mpr hm⟩
  unique hx hy hm hm' :=
    ((reciprocal_iff K e _).mp hm).left_unique ((reciprocal_iff K e _).mp hm')
      hx.2.1.isContinuous hy.2.1.isContinuous hx.1.semisimple hy.1.semisimple

end OAI.NumberTheory.Langlands.GaloisReciprocity
