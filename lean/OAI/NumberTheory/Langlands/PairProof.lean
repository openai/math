module

public import OAI.NumberTheory.Langlands.RS.PairAPI
public import OAI.NumberTheory.Langlands.RS.PairFinite
public import OAI.NumberTheory.Langlands.RecAPI
public import OAI.NumberTheory.Langlands.ArchGL.RecognizeAPI
import OAI.NumberTheory.Langlands.EpsilonFactors
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.Param.Unitary

/-! Assembling pair laws. -/

public section

open Filter NumberField
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

/-- Small interface to arch parameter lemmas. -/
class ShiftBridge : Prop where
  dual {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {P : Param (LocalWeil K)} (h : P.Unitary) :
    P.dual.shifts = P.shifts.map conj
  nonneg {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {P : Param (LocalWeil K)} (h : P.Unitary) (μ : ℂ) (hm : μ ∈ P.shifts) : 0 ≤ μ.re
  norm {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (P : Param (LocalWeil K)) : ‖(P.archEps : ℂ)‖ = 1

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  {π : AutoFamily F n} {τ : AutoFamily F m}

variable (F) in
structure DiscriminantLaw : Prop where
  nontrivial (v : Place F) : stdCharacter v.Comp ≠ 1
  cofinite : ∀ᶠ v : FinPlace F in cofinite, (stdCharacter (Place.finite v).Comp).conductor = 0
  product : |(discr F : ℝ)| =
    ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (stdCharacter (Place.finite v).Comp).conductor

private lemma _root_.OAI.NumberTheory.Langlands.AutoFamily.Tempered.arch (hp : π.Tempered) (v) :
    (π (.infinite v)).ArchTempered :=
  (HilbDual.tempered_arch _).mp (hp _)

private lemma _root_.OAI.NumberTheory.Langlands.AutoFamily.Tempered.finite (hp : π.Tempered) (v) :
    (π (.finite v)).toIrr.Tempered :=
  (HilbDual.tempered_nonarch _).mp (hp _)

section

variable [ShiftBridge] [ArchGL.Correspondence] [FiniteRS.PairTheory]
  (hp : π.Tempered) (ht : τ.Tempered)
include hp ht

lemma pair_tempered : (π.pair τ).Tempered := by
  refine ⟨⟨⟨n*m, fun v => ?_⟩, fun v z hz => ?_⟩, fun μ hμ => ?_⟩
  · exact FiniteRS.PairRoots.card_le _ _
  · rw [Real.rpow_zero]
    exact FiniteRS.PairRoots.norm_le (hp.finite v) (ht.finite v) hz
  · obtain ⟨v, hv⟩ := (EulerData.mem_shifts _).mp hμ
    exact ShiftBridge.nonneg
      ((hp.arch v).unitary_archParam.mul (ht.arch v).unitary_archParam) _ hv

variable [BZBridge]

lemma pair_dual : π.dual.pair τ.dual = (π.pair τ).bar := by
  refine EulerData.ext (funext fun v => pair_dual_roots π τ v) (funext fun v => ?_) ?_
  · rw [EulerData.arch_bar, AutoFamily.pair_arch, AutoFamily.pair_arch,
      AutoFamily.dual_apply, AutoFamily.dual_apply,
      (hp.arch v).archParam_dual, (ht.arch v).archParam_dual, ← Param.dual_mul]
    exact ShiftBridge.dual ((hp.arch v).unitary_archParam.mul (ht.arch v).unitary_archParam)
  · simp only [EulerData.conductor_bar, AutoFamily.pair_conductor, pairConductor_dual]

lemma pairGamma_eq [ArchGL.GammaComparison] (v) :
    pairGamma (π v) (τ v) =
    pairEpsilon (π v) (τ v) * ((π.pair τ).bar.localFactor v).reflect 1 /
      (π.pair τ).localFactor v := by
  cases v with
  | finite v => exact pairGamma_finite π τ v
  | infinite v =>
    rw [pairGamma_arch, pairEpsilon_arch,
      ArchGL.GammaComparison.pair (hp.arch v).archRec (ht.arch v).archRec, ← pair_dual hp ht]
    simp only [EulerData.localFactor_infinite, EulerData.localInfinite, AutoFamily.pair_arch,
      AutoFamily.dual_apply, (hp.arch v).archParam_dual, (ht.arch v).archParam_dual]
    rfl

end

private lemma norm_of_exp {f : MerUnits} (hn : ‖f (1/2)‖ = 1)
    {x : ℝ} (h : f.HasExponent x) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, ‖f s‖ = C ^ ((1 : ℝ) / 2 - s.re) := by
  rw [← Real.log_exp x] at h
  exact ⟨_, Real.exp_pos _, h.norm_center hn (Real.exp_pos _)⟩

variable [ShiftBridge] [ArchGL.Correspondence] [ArchGL.GammaComparison]
  [FiniteRS.PairTheory] [BZBridge] [Satake.Classify]

theorem pairLaw (h : DiscriminantLaw F)
    (hp : π.Tempered) (ht : τ.Tempered) (hp' : π.SphericalAE) (ht' : τ.SphericalAE) :
    PairLaw π τ := by
  let a := π.pairConductor τ
  let d (v : FinPlace F) := (stdCharacter (Place.finite v).Comp).conductor
  let ε (v) := pairEpsilon (π v) (τ v)
  have ha : ∀ᶠ v in cofinite, a v = 0 := by
    filter_upwards [hp', ht'] with v hpv htv using pairConductor_spherical _ _ v hpv htv
  have he : ∀ᶠ v in cofinite, ε v = 1 := by
    rw [Place.eventually_iff_finite]
    filter_upwards [hp', ht', h.cofinite] with v hpv htv hd using
      pairEpsilon_spherical _ _ v hpv htv (h.nontrivial _) hd
  have hn (v) : ‖ε v (1/2)‖ = 1 := by
    cases v with
    | finite v => exact norm_pairEpsilon_half_finite _ _ _ (h.nontrivial _)
    | infinite v =>
      dsimp only [ε]
      rw [pairEpsilon_arch, MerUnits.const_apply]
      exact ShiftBridge.norm _
  have hw (v) : ε v (1/2) = pairEpsilonHalf (π v) (τ v) := by
    have hne : ε v (1/2) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    rw [pairEpsilonHalf, dite_eq_left hne]
    rfl
  have hf (v) : (ε (.finite v)).HasDegree v.q (a v + d v * (n*m : ℕ)) :=
    pairEpsilon_degree _ _ _ (h.nontrivial _)
  have hi (v) : (ε (.infinite v)).HasExponent 0 := by
    dsimp only [ε]
    rw [pairEpsilon_arch]
    apply MerUnits.hasExponent_const
  have hep : (π.pair τ).EpsilonProduct ε (π.pairRootNumber τ) := by
    apply EulerData.epsilonProduct _ hw hn he _ _ hf hi
    apply EulerData.eventually_log_conductor a d (n*m) ha h.cofinite
    rw [AutoFamily.pair_conductor, h.product]
  refine
    { dual := pair_dual hp ht
      tempered := pair_tempered hp ht
      roots := fun v => pair_roots_spherical π τ v
      gamma := pairGamma_eq hp ht
      norm := fun v => ?_
      half := hw
      cofinite := he
      total := hep.total
      norm_rootNumber := hep.norm_rootNumber
      product := hep.product
      cofinite_conductor := ha }
  cases v with
  | finite v => exact norm_of_exp (hn _) (hf _)
  | infinite v => exact norm_of_exp (hn _) (hi _)

end OAI.NumberTheory.Langlands.RS
