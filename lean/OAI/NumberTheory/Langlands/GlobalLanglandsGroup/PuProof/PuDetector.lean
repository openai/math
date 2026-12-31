module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.RS.CuspGenericity.CuspGenericAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Detection.Detector
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuGeometry
import OAI.NumberTheory.Langlands.Param.Detector
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.Param.Rigidity
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic
import OAI.NumberTheory.Langlands.SmRep.TwistBasic

/-!
# Finite-place detection applied to pair gamma

Main finite-place argument in pu:main (alternative via direct gamma
comparison). See `Detection.Detector`. We assemble the detector input and conclude
the existence of the dictionary.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open _root_.NumberField

open Detection Param BZ

section Param

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

omit [WeilDegree W] in
lemma spinRules : SpinRules W where
  test {X} hu h0 h2 := by
    have hs : X.Simple := by simpa [simple_iff_homDim, spin] using h0
    obtain ⟨M,k,hm,rfl⟩ := hs.exists_sp
    have : k = 0 := by
      by_contra hn
      rw [spin, homDim_comm, homDim_sp, multSp_sp_mul_sp, ite_eq_left (by omega),
        one_mul, simple_iff_homDim.mp hm] at h2
      contradiction
    subst k
    exact ⟨M, hm, (unitary_sp ..).mp hu, rfl⟩
  zero {M L} hm hl := by
    classical
    rw [spin, one_sp_zero, one_mul, ((simple_sp ..).mpr hl).homDim ((simple_sp ..).mpr hm)]
    simp [eq_comm]
  mult {M} hm X h := by
    rw [spin, mul_comm, sp_zero_mul_sp, mul_one,
      ((simple_sp ..).mpr hm).mult_eq_homDim]
  inj hm _ := (sp_inj _ _ hm.ne_zero).mp
  sum X := X.sum_factors

variable {X Y : Param (W × SU2)}

lemma left_eq (hx : X.Unitary) (hy : Y.Unitary) (s : ℝ) :
    left X Y s = -(X * Y.dual).L.ord s := by
  have hu := hx.mul hy.dual
  rw [left, ord_L, neg_neg]
  by_cases h : ∃ k, tip k = s
  · obtain ⟨k,rfl⟩ := h
    rw [sample_tip, tip]
    push_cast
    rw [hu.count_eulerRoots,
      ((simple_sp ..).mpr simple_one).mult_eq_homDim,
      spin, homDim_mul_left, mul_comm X]
  · rw [sample, dite_eq_right h, hu.count_eulerRoots_zero, Nat.cast_zero]
    exact fun j he ↦ h ⟨j, he.symm⟩

lemma profile_ratio (hx : X.Unitary) (hy : Y.Unitary) (s : ℝ) :
    profile X Y s = (qFinite (X * Y.dual)).ord s := by
  have hu := hx.mul hy.dual
  rw [profile, left_eq hx hy, left_eq hx hy, neg_sub_neg, qFinite, MerUnits.ord_div,
    MerUnits.ord_reflect, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  rw [ord_L, ord_L, hu.count_eulerRoots_dual_real]

end Param

section support

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

lemma supportRules [Classification L] : SupportRules L where
  rank x := x.sum_support_rank
  probe σ := by
    have e : σ.toLetter.toIrr = σ.toIrr := by
      rw [Letter.toIrr, UPCusp.exp_toLetter, UPCusp.base_toLetter, Irr.nu, Irr.twist,
        Complex.ofReal_zero, LocalChar.normPow_zero]
      change Irr.ofRep (σ.rep.twist 1) = _
      rw [SmRep.twist_one, Irr.ofRep_rep]
    exact (congrArg Irr.support e.symm).trans σ.toLetter.support_toIrr
  ext := Irr.generic_ext
  centered hx he hz := hx.blocks_eq (.of_eq_exp 0 hz) he.symm
  blocksRank x := x.sum_blocks_rank

lemma generic_toIrr [HasNonarchAdmissibility] {n : ℕ} (x : HilbDual (MGL n L))
    (hx : x.Generic) : x.toIrr.Generic := by
  obtain ⟨ψ,h,h'⟩ := (x.rep.generic_nonarch).mp hx
  exact ⟨ψ,h,(wh_ne_bot_iff_of_iso x.rep_toIrr).mpr h'⟩

end support

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}
variable [HasCoeff K] {v : FinPlace F} {P : Prolong K ι v}
  [FullLocalLaws K] [ParamFamily.EulerTheory] [HasNonarchAdmissibility] [HasFlath]

lemma profile_eq (hw : WeakCorrTo K ι N) (hg : GammaLaw K ι N)
    {x y X Y} (hx : Match N P x X) (hy : Match N P y Y) (s : ℝ) :
    profile X Y s = (FiniteRS.pairGamma (stdCharacter _) x y.dual).ord s := by
  obtain ⟨hn,π⟩ := hx
  obtain ⟨hm,τ⟩ := hy
  have h := hg.pair hn hm π τ.dual (.finite v) s
  rw [RS.pairGamma_nonarch, UCusp.loc_dual, HilbDual.toIrr_dual,
    hw.dual hm, ratio_fin _ P, URep.Class.toParam_mul, URep.Class.toParam_dual, comp_mul,
    ← dual_comp] at h
  rw [h]
  exact profile_ratio ((coeff _ _ _).unitary_toParam.comp _)
    ((coeff _ _ _).unitary_toParam.comp _) s

lemma compatible [RS.CuspGenericity F] [FiniteRS.Theory]
    (hw : WeakCorrTo K ι N) (hg : GammaLaw K ι N) (hf : Globalization F)
    (hs : stdCharacter v.Comp ≠ 1) : Compatible N (Match N P) where
  rank := by rintro _ _ ⟨hn,_⟩; exact hn
  generic := by
    rintro _ _ @⟨n,_,_,π⟩
    exact generic_toIrr _ (RS.CuspGenericity.generic (NeZero.pos n) π _)
  unitary := by
    rintro _ _ ⟨_,π⟩
    exact (coeff _ _ _).unitary_toParam.comp _
  dim := by
    rintro _ _ ⟨hn,π⟩
    rw [dim_comp, URep.Class.dim_toParam, hw.dim hn, HilbDual.rank_toIrr]
  probe σ hr := by
    have : NeZero σ.rank := ⟨σ.pos.ne'⟩
    obtain ⟨π,h,_⟩ := hf.single v σ
    rw [← h]
    exact ⟨_, .loc hr π⟩
  cmp hx hy s := by
    rw [profile_eq hw hg hx hy, FiniteRS.Factors.ord_count hs, gap, raw, raw, neg_sub]

public theorem findDict [AllClassification] [RS.CuspGenericity F] [FiniteRS.Theory]
    (hw : WeakCorrTo K ι N) (hg : GammaLaw K ι N) (hf : Globalization F)
    (hs : ∀ v : FinPlace F, stdCharacter v.Comp ≠ 1) :
    FindDict K ι N :=
  fun v _ ↦ (compatible hw hg hf (hs v)).dictionary supportRules spinRules

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
