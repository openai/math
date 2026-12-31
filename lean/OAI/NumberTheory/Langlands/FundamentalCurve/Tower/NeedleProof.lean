module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Halo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
import OAI.NumberTheory.Langlands.MotionPeriod
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# The projected contact near its first positive displacement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Langlands

open Langlands.ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter Langlands.TimeGroup
open scoped Langlands.Ac

open scoped Pointwise

variable [HaveContact] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {q : LieQuotient T.K} {p : Nat.Primes} (e : B.P.Eval p)

private theorem per : (T.primePt p e).rational.period = logPrime p := by
  have hp : (FinPlace.ratEquiv.symm p).p = p := FinPlace.ratEquiv.apply_symm_apply p
  rw [rational_primePt, Place.finite_period, FinPlace.q_rat, hp]
  rfl

private theorem marginal :
    (Level.lie q).primeContact p e {z | z.1.toAdd = logPrime p} =
      ENNReal.ofReal (logPrime p) := by
  have h := (T.primePt p e).marginalOn q.proj
  rw [per,positiveMarginal_pos (logPrime_pos p)] at h
  replace h := congrArg (fun μ : Measure ℝ => μ {logPrime p}) h
  rw [Measure.restrict_apply (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (Set.mem_Ioi.mpr (logPrime_pos p))),
    Measure.map_apply continuous_fst.toAdd.measurable (measurableSet_singleton _),
    Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (grid_mem _)),
    Measure.count_singleton,smul_eq_mul, mul_one] at h
  erw [Level.primeContact, Level.contact_eq_contactOn]
  exact h

variable [T.Restores] (hp : p ∈ (T.motion q).retained)

section
local notation "α" => PrimeMotion.alpha (T.motion q) p e
local notation "μ" => Level.primeContact (Level.lie q) p e

include hp in
private theorem only_alpha :
    ∀ᵐ z ∂μ, |z.1.toAdd - logPrime p| < logPrime p → z = α := by
  have hd : ∀ᵐ z ∂μ, z ∈ (T.primePt p e).DOn q.proj := by
    erw [Level.primeContact, Level.contact_eq_contactOn]
    exact ((T.primePt p e).good_contactOn q.proj).ae_mem
  filter_upwards [hd]
  rintro _ ⟨⟨t,k⟩,hk,rfl⟩ (hz : |t.toAdd - _| < _)
  change (_,_) ∈ (T.primePt p e).D at hk
  have ha := (T.primePt p e).displacement_mem
  rw [per] at ha
  have ht : t.toAdd = logPrime p := by
    by_contra ht
    have hs := (T.primePt p e).hasPeriod
    rw [per] at hs
    have hg := hs.mem_grid ⟨_, (T.primePt p e).D.div_mem hk ha⟩
    exact hz.not_ge (grid_dist (logPrime_pos p) hg (sub_ne_zero.mpr ht))
  replace ht : t = Multiplicative.ofAdd (logPrime p) := ht
  subst t
  refine Prod.ext rfl ?_
  change q.proj k = (T.motion q).h p e
  rw [motion_h_eq q hp]
  have hg := (T.mem_restored q p).mp (T.motion_retained_subset q hp)
  exact hg.eq (T.rational_primePt p e) hk ha

include hp in
theorem alpha_mass : μ {α} = ENNReal.ofReal (logPrime p) := by
  refine Eq.trans (measure_congr ?_) (marginal (q := q) e)
  filter_upwards [only_alpha e hp] with z hz
  refine propext ⟨?_, fun (ht : z.1.toAdd = _) => hz ?_⟩
  · rintro (rfl : z = α)
    rfl
  · rw [ht,sub_self,abs_zero]
    exact logPrime_pos _

include hp in
theorem alpha_mass_inv : μ {α⁻¹} = ENNReal.ofReal (deltaPrime p) := by
  have hi : (μ).map (·⁻¹) = (μ).withDensity (fun z => ENNReal.ofReal (scale z)⁻¹) :=
    ((Level.lie q).compactPt (some p) e).good_contact.inv
  rw [← show Inv.inv ⁻¹' {α} = {α⁻¹} by ext z; exact inv_eq_iff_eq_inv,
    ← Measure.map_apply measurable_inv (measurableSet_singleton _), hi,
    withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, alpha_mass e hp,
    mul_comm, ← ENNReal.ofReal_mul (logPrime_pos p).le,
    show scale α = _ from exp_logPrime p, ← div_eq_mul_inv]
  rfl

end

theorem Needle.proved : T.Needle := by
  intro q
  filter_upwards [Valid.retained_cofinite q] with p hp e
  exact ⟨alpha_mass e hp, alpha_mass_inv e hp⟩

theorem Halo.proved : T.Halo := by
  intro q K hc hk
  obtain ⟨C,hC⟩ := (hc.image continuous_fst.toAdd.abs).bddAbove
  filter_upwards [Valid.retained_cofinite q,
    tendsto_logPrime.eventually (eventually_gt_atTop C)] with p hp hp' e α
  have bound {z : TimeGroup q.G} (h : z ∈ {α} * K) :
      |z.1.toAdd - logPrime p| < logPrime p := by
    rcases h with ⟨_, (rfl : _ = α), k, hm, rfl⟩
    change |logPrime p + k.1.toAdd - _| < _
    rw [add_sub_cancel_left]
    exact lt_of_le_of_lt (hC ⟨k,hm,rfl⟩) hp'
  refine ⟨fun h => ?_, ?_⟩
  · have : |0 - logPrime p| < logPrime p := bound h
    rwa [zero_sub,abs_neg,abs_of_pos (logPrime_pos p),lt_self_iff_false] at this
  · rw [← alpha_mass e hp, ← Measure.restrict_singleton]
    apply Measure.restrict_congr_set
    filter_upwards [only_alpha e hp] with z hz
    exact propext ⟨fun h => hz (bound h), fun h => ⟨z,h,1,hk,mul_one z⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
