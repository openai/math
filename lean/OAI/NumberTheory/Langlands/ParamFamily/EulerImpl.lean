module

public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.Param.Detector
import OAI.NumberTheory.Langlands.FinPlace.Different
import OAI.NumberTheory.Langlands.FinPlace.Residue

open NumberField Filter

namespace OAI.NumberTheory.Langlands.ParamFamily

open Langlands

variable {F : Type} [Field F] [NumberField F] {W : FinPlace F → Type}
  [∀ v, Group (W v)] [∀ v, TopologicalSpace (W v)]
  [∀ v, WeilDegree (W v)] [∀ v, UpperRam (W v)]
variable {P Q : ParamFamily F W}

private lemma finite_contrib (hp : P.AlmostUnramified) :
    (Function.support fun v ↦ (P.finite v).artin * v.logNorm).Finite := by
  change ∀ᶠ v in cofinite, (P.finite v).artin * v.logNorm = 0
  exact Eventually.mono hp fun _ h ↦ by rw [h.artin, zero_mul]

private lemma add (hp : P.AlmostUnramified) (hq : Q.AlmostUnramified) :
    (P + Q).euler = P.euler * Q.euler := by
  refine EulerData.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_) ?_
  · simp [euler_roots]
  · simp [euler_arch]
  · simp only [EulerData.conductor_mul, euler, logConductor, dim_add, finite_add, Param.artin_add,
      Nat.cast_add, add_mul, finsum_add_distrib (finite_contrib hp) (finite_contrib hq),
      Real.exp_add]
    ac_rfl

private lemma dual' (hu : P.Unitary) :
    P.dual.euler = P.euler.bar :=
  EulerData.ext (funext fun v ↦ (hu.finite v).eulerRoots_dual)
    (funext fun v ↦ (hu.infinite v).shifts_dual)
    (by simp [euler, EulerData.bar, logConductor])

private lemma twist' (P : ParamFamily F W) (hq : ∀ v, WeilDegree.q (W v) = v.q) (s : ℂ) :
    (P.twist s).euler = P.euler.translate s := by
  refine EulerData.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_) ?_
  · simp [euler, EulerData.translate, Param.eulerRoots_twist, hq]
  · simp [euler, EulerData.translate, add_comm]
  · simp [euler, EulerData.translate, logConductor]

private lemma hasSum_finsum {ι : Type*} {f : ι → ℝ} (h : (Function.support f).Finite) :
    HasSum f (∑ᶠ i, f i) := by
  rw [finsum_eq_sum_of_support_subset f (s := h.toFinset) (by simp)]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  simpa using hi

private lemma exp_finsum {ι : Type*} {f : ι → ℝ} (h : (Function.support f).Finite) :
    Real.exp (∑ᶠ i, f i) = ∏ᶠ i, Real.exp (f i) := by
  rw [finsum_eq_sum_of_support_subset f (s := h.toFinset) (by simp), Real.exp_sum]
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  intro i hi
  simpa using hi

private lemma hasSum (hd : P.CompatibleDim) (hp : P.AlmostUnramified) :
    HasSum (fun v ↦ (P.finite v).augArtin v.Comp) P.logConductor := by
  have hh : (Function.support fun v : FinPlace F ↦
      absDiffExp v.Comp * Real.log v.q).Finite := by
    change ∀ᶠ v in cofinite, _ = 0
    filter_upwards [FinPlace.eventually_absDiffExp F] with v hv
    simp [hv]
  rw [logConductor, FinPlace.log_discr]
  simpa [Param.augArtin, hd.finite, FinPlace.resCard_comp, FinPlace.logNorm, add_mul,
    mul_assoc, add_comm] using
      ((hasSum_finsum hh).mul_left (P.dim : ℝ)).add (hasSum_finsum (finite_contrib hp))

private lemma one_le_discr : 1 ≤ |(discr F : ℝ)| := by
  exact_mod_cast (Int.one_le_abs (discr_ne_zero F))

private lemma conductor_eq (hp : P.AlmostUnramified) :
    P.euler.conductor = |(discr F : ℝ)| ^ P.dim *
      ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (P.finite v).artin := by
  rw [euler]
  simp only [logConductor, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (lt_of_lt_of_le zero_lt_one one_le_discr)]
  congr 1
  rw [exp_finsum (finite_contrib hp)]
  exact finprod_congr fun v ↦ by
    rw [Real.rpow_def_of_pos (by exact_mod_cast v.q_pos), FinPlace.logNorm, mul_comm]

private lemma card (hd : P.CompatibleDim) (v) :
    (P.euler.roots v).card ≤ P.dim := by
  rw [← hd.finite v]
  exact Param.card_eulerRoots_le _

public lemma eulerLawsOfAbsDegree
    (ha : ∀ v : InfinitePlace F, absDegree v.Comp = v.mult) : EulerLaws W where
  euler_zero := by ext <;> simp [euler, logConductor]
  euler_add := add
  euler_dual := dual'
  euler_twist := twist'
  tempered {P} hd hu := by
    refine ⟨⟨⟨_, card hd⟩, fun v _ hz ↦ ?_⟩, fun μ hm ↦ ?_⟩
    · rw [Real.rpow_zero]
      exact (hu.finite v).norm_eulerRoot_le hz
    · simp [EulerData.shifts, euler_arch] at hm
      obtain ⟨v,hv⟩ := hm
      exact (hu.infinite v).shifts_re_nonneg hv
  card_roots_le := card
  almostUnramified_iff hd := eventually_congr (Eventually.of_forall fun v ↦ by
    rw [← hd.finite v, euler_roots, Param.card_eulerRoots_eq])
  card_shifts hd := by
    simp [EulerData.shifts, euler_arch, hd.infinite, ha, ← Finset.sum_mul,
      InfinitePlace.sum_mult_eq]
  one_le_conductor P := Real.one_le_exp (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_discr))
    (finsum_nonneg fun v ↦ mul_nonneg (Param.artin_nonneg _) v.logNorm_pos.le))
  finite_support_artin hp := Eventually.mono hp fun _ h ↦ h.artin
  finite_support_augArtin {P} hp := by
    change ∀ᶠ v in cofinite, (P.finite v).augArtin v.Comp = 0
    filter_upwards [hp, FinPlace.eventually_absDiffExp F] with v hv hv'
    simp [Param.augArtin, hv.artin, hv']
  hasSum_augArtin := hasSum
  conductor_eq := conductor_eq

end OAI.NumberTheory.Langlands.ParamFamily
