module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveConj.WaveConj
import OAI.NumberTheory.Langlands.FundamentalCurve.Horizon.FieldLimit
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# From tangent rigidity to the degree-one law

We isolate the pitch condition: at a Lie level and a retained prime,
the phase at an evaluation is the only compact component possible
for a stabilizer of that tangent point with time the pitch.

Already at Lie level alone this suffices for the conjugacy-class input
of the countability argument.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.Filter Multiplicative ArithmeticIntersections _root_.MeasureTheory Level

private theorem rat_period (p : Nat.Primes) :
    (Place.ratEquiv.symm (some p)).period = logPrime p := by
  have hp : (FinPlace.ratEquiv.symm p).p = p := FinPlace.ratEquiv.apply_symm_apply p
  rw [Place.ratEquiv_symm_some, Place.finite_period, FinPlace.q_rat, hp]
  rfl

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

section lie
variable (q : LieQuotient T.K) [(lie q).CompactLaws]

@[expose] def PitchRigidity : Prop :=
  ∀ ⦃p⦄, p ∈ (T.motion q).retained → ∀ (e : B.P.Eval p) (k : (lie q).K),
    ((ofAdd (logPrime p), k) : (lie q).Z) • (lie q).compactPt (some p) e =
      (lie q).compactPt (some p) e →
    (T.motion q).h p e = k

set_option backward.isDefEq.respectTransparency.types false in
theorem eventual_conj (H : T.PitchRigidity q) :
    ∀ᶠ p in cofinite, ∃ x, ∀ᵐ g ∂(T.motion q).law p, IsConj g x := by
  filter_upwards [Valid.retained_cofinite q] with p hp
  obtain ⟨x,hx⟩ := CompactPt.label_surjective (L := lie q) (some p)
  obtain ⟨⟨t,k⟩,hk,ht⟩ := (x.times (logPrime p)).mp (by
    rw [hx, ← rat_period]
    exact Place.period_mem_times _)
  have hh : t = ofAdd (logPrime p) := ht
  subst t
  refine ⟨k, ?_⟩
  filter_upwards [T.motion_law_ae_range q hp]
  rintro _ ⟨e,rfl⟩
  obtain ⟨z,hz⟩ := (x.label_eq ((lie q).compactPt (some p) e)).mp (by simp [hx])
  have he := H hp e (z.2 * k * z.2⁻¹) (by
    have he (a : Multiplicative ℝ) :
        (a,z.2 * k * z.2⁻¹) = z * (a,k) * z⁻¹ := Prod.ext (by simp [mul_comm]) rfl
    rw [he, ← hz, mul_smul, inv_smul_smul, mul_smul, hk])
  rw [he]
  exact (isConj_iff.mpr ⟨z.2, rfl⟩).symm

end lie

variable [HaveCompact] [HaveStabilizers]

@[expose] def ProjectsPitch : Prop :=
  ∀ (q : LieQuotient T.K) (p : Nat.Primes) (e : B.P.Eval p) (k : T.K),
    (ofAdd (logPrime p), k) ∈ (T.primePt p e).D →
    ((ofAdd (logPrime p), q.proj k) : (lie q).Z) • (lie q).compactPt (some p) e =
      (lie q).compactPt (some p) e

private theorem displacement_mem (p : Nat.Primes) (e) :
    (ofAdd (logPrime p), (T.primePt p e).displacement) ∈ (T.primePt p e).D := by
  have h := (T.primePt p e).displacement_mem
  rw [T.rational_primePt] at h
  rw [← rat_period]
  exact h

theorem restores_of_pitch (H : ∀ q, T.PitchRigidity q) (P : T.ProjectsPitch) :
    T.Restores := by
  have h (q p) (hp : p ∈ (T.motion q).retained) (e) (k)
      (hk : (ofAdd (logPrime p), k) ∈ (T.primePt p e).D) :
      (T.motion q).h p e = q.proj k := H q hp e _ (P _ _ _ _ hk)
  constructor
  · intro q p hp
    rw [T.mem_restored]
    intro x hx k hk
    have : x ∈ Set.range (T.primePt p) := by rw [T.range_primePt]; exact hx
    obtain ⟨e,rfl⟩ := this
    have hd := displacement_mem T p e
    have hm := (T.primePt p e).D.mul_mem hk hd
    rw [Prod.mk_mul_mk, one_mul] at hm
    have he := (h q p hp e _ hm).symm.trans (h q p hp e _ hd)
    rw [map_mul] at he
    exact mul_eq_right.mp he
  · exact fun q p hp e => h q p hp e _ (displacement_mem T p e)

variable [T.Restores]

private theorem enoughLaws : Horizon.EnoughLaws T.K := by
  intro U hU
  obtain ⟨q,hq⟩ := LieQuotient.exists_kernel_subset hU
  refine ⟨q,hq,(T.motion q).measure,(Valid.level q).horizon,?_⟩
  filter_upwards [Valid.retained_cofinite q] with p hp
  rw [PrimeMotion.measure_of_mem _ hp]
  have hc := (Valid.level q).continuous_h p hp
  refine ⟨T.motion_retained_subset q hp, ?_, ?_⟩
  · rw [(T.motion q).law_eq_map p hc.aemeasurable]
    exact (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  filter_upwards [T.motion_law_ae_range q hp]
  rintro _ ⟨e,rfl⟩
  exact ⟨_, T.rational_primePt p e, _, displacement_mem T p e, (T.motion_h_eq q hp e).symm⟩

theorem primeDistribution : PrimeDistribution T.K := T.enoughLaws.distribution

theorem primeHorizon : PrimeHorizon T.K := T.enoughLaws.horizon

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
