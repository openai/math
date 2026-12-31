module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.FiniteDecay
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.FiniteModels
public import OAI.NumberTheory.Langlands.ArchGL.Decay.DecayAPI
public import OAI.NumberTheory.Langlands.HilbDual.GenericIff
public import OAI.NumberTheory.Langlands.Tempered
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.AddCharacter.Scale
import OAI.NumberTheory.Langlands.WhittakerScale
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.Arch.Decay.DecayLemmas
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-!
# Preparing local packets for pole detection
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open RepresentationTheory.Langlands

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {π : HilbDual (MGL n K)} {ψ : AddCharacter K} {W : MGL n K → ℂ}

structure LocalSeed (π : HilbDual (MGL n K)) (ψ : AddCharacter K)
    (W : MGL n K → ℂ) : Prop where
  continuous : Continuous W
  wh : ψ.IsWhittaker W
  decay : LocalDecay W
  one : W 1 = 1
  central (z g) : W (scalar (Fin n) z * g) = (π.central z : ℂ) * W g

section Infinite

open Arch

variable [IsArch K]

private lemma functional (hg : π.Generic) (hψ : ψ ≠ 1) :
    ∃ T ∈ wh ψ π.rep, ∃ v, T v = 1 := by
  obtain ⟨η, he, h⟩ := π.generic_arch.mp hg
  obtain ⟨a, rfl⟩ := AddCharacter.exists_unit_scale he hψ
  obtain ⟨T, ht, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
    by_contra! H
    exact hn (ContinuousLinearMap.ext H)
  refine ⟨T.comp (π.rep.sρ (scaleDiag n a)), ?_,
    π.rep.sρ (scaleDiag n a)⁻¹ ((T v)⁻¹ • v), ?_⟩
  · intro u w
    rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, scaleDiag_mul, map_mul,
      mul_apply_eq_comp, ht,
      η.whit_scaleUnip]
    rfl
  · rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]

omit [IsArch K] in
private lemma decay_arch (hd : Decay 0 W) : LocalDecay W := by
  refine ⟨n+1, fun J ↦ ?_⟩
  obtain ⟨C, hc, h⟩ := hd 1 zero_lt_one J
  refine ⟨C+1, by positivity, fun a k ↦ ?_⟩
  have h₁ := h 1 a k
  rw [OneMemClass.coe_one, one_mul, Real.rpow_one] at h₁
  apply h₁.trans
  rw [pow_succ, ← mul_assoc]
  gcongr
  · exact (diagWeight_pos _).le
  · linarith
  · exact sqrt_borelDelta_le _

lemma infinite_seed [ArchGL.Decay] (hg : π.Generic) (hp : π.Tempered) (hψ : ψ ≠ 1) :
    ∃ W ∈ Whittaker ψ π.rep, LocalSeed π ψ W := by
  obtain ⟨T, ht, v, hv⟩ := functional hg hψ
  have hw := coeff_mem ht v
  refine ⟨_, hw, T.continuous.comp (π.rep.continuous_sρ v), isWhittaker_of_mem hw,
    decay_arch (ArchGL.Decay.tempered (π.tempered_arch.mp hp) ψ hψ _ hw),
    (coeff_one T v).trans hv, fun z g ↦ ?_⟩
  have e (x) : π.rep.sρ (scalar (Fin n) z) x = (π.central z : ℂ) • x := by
    ext; exact π.ρ_scalar z _
  rw [coeff_mul, coeff_apply, e, map_smul, smul_eq_mul, coeff_apply]

end Infinite

section Finite

open BZ

variable [IsUltrametricDist K]

omit [LocalFld K] [IsUltrametricDist K] in
private lemma central_finite (hw : W ∈ Whittaker ψ π.rep.sm) (z g) :
    W (scalar (Fin n) z * g) = (π.central z : ℂ) * W g := by
  refine Whittaker_induction (motive := fun W ↦ W (scalar (Fin n) z * g) =
    (π.central z : ℂ) * W g) ?_ ?_ ?_ ?_ hw
  · intro L v
    have e (x) : π.rep.sm.ρ (scalar (Fin n) z) x = (π.central z : ℂ) • x := by
      apply Subtype.ext
      exact π.ρ_scalar z _
    rw [whFn_right, whFn_apply, e, map_smul, whFn_apply, smul_eq_mul]
  · simp
  · intro _ _ h h'; simp [h, h', mul_add]
  · intro c _ h; simp [h, mul_left_comm c]

structure TakeRegular (W : MGL n K → ℂ) : Prop where
  right : ∀ k ∈ maxK n K, ∀ g, W (g * k) = W g
  estimate (J) : LocalDecayEstimate W (Satake.growthExponent n (Satake.rootBound n)) J 1

variable [Satake.Classify] [Satake.Unramified] [Satake.Law]
  [GK.Theory] [BasicTheory K]

private lemma regular (hw : W ∈ Whittaker ψ π.toIrr.rep)
    (hp : π.Spherical) (hψ : ψ ≠ 1) (hc : ψ.conductor = 0) (h1 : W 1 = 1)
    (hr : ∀ k ∈ maxK n K, ∀ g, W (g * k) = W g) : TakeRegular W := by
  have hn : W ≠ 0 := fun e ↦ zero_ne_one ((congrFun e 1).symm.trans h1)
  have hs := (spherical_mem hw hψ hc hn hr).2
  rw [hp.satake_toIrr] at hs
  refine ⟨hr, fun J a k ↦ ?_⟩
  rw [hr _ k.prop]
  by_cases h : W (diag a) = 0
  · rw [h, norm_zero, zero_mul, one_mul]
    exact pow_nonneg (diagWeight_pos _).le _
  have b := hs.est.bound _ (fun _ ↦ hp.laws.norm_le) (fun _ ↦ hp.laws.norm_inv_le) a
  rw [hs.est.ratios a h, one_pow, mul_one]
  rwa [h1, norm_one] at b

lemma finite_seed [HasNonarchAdmissibility] [ExponentBound K] (hn : 0 < n)
    (hg : π.Generic) (hp : π.Tempered) (hψ : ψ ≠ 1) :
    ∃ W ∈ Whittaker ψ π.rep.sm, LocalSeed π ψ W ∧
      (π.Spherical → ψ.conductor = 0 → TakeRegular W) := by
  obtain ⟨W, hw, h1, hr⟩ := exists_finite_wh (π.generic_iff_toIrr.mp hg) hψ
  have hw' : W ∈ Whittaker ψ π.rep.sm := by rwa [wh_rep] at hw
  refine ⟨W, hw', ⟨(Whittaker_locallyConstant hw').continuous, Whittaker_isWhittaker hw', ?_,
    h1, central_finite hw'⟩, fun hs hc ↦
      regular hw hs hψ hc h1 (hr (π.spherical_toIrr.mpr hs) hc)⟩
  exact finiteDecay hn (π.tempered_nonarch.mp hp) hψ hw
    (fun z g ↦ (congrArg _ (central_finite hw' z g)).trans (by rw [norm_mul, π.central_unitary z, one_mul]))

end Finite

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
