module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
public import OAI.NumberTheory.Langlands.Profile.Interaction
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Scalar patch cost. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open TimeGroup _root_.MeasureTheory Set
open scoped ENNReal

theorem pitch_half (p : Nat.Primes) : 0.5 ≤ logPrime p := by
  refine le_trans ?_ (log_two_le_logPrime p)
  have h := Real.add_one_le_exp (-(Real.log 2))
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at h
  linarith

theorem pitch_small (p : Nat.Primes) (j : ℤ)
    (h : |(j : ℝ) * logPrime p| < logPrime p) : j = 0 := by
  have hp := logPrime_pos p
  rw [abs_mul, abs_of_pos hp] at h
  have : |(j : ℝ)| < 1 := lt_of_mul_lt_mul_right (by simpa only [one_mul] using h) hp.le
  have : |j| < 1 := by exact_mod_cast this
  rw [abs_lt] at this
  omega

theorem pitch_iff (p : Nat.Primes) (z : Z) :
    z ∈ insert 1 (signal (some p)).support ↔ ∃ j : ℤ, z.1.toAdd = j * logPrime p := by
  rw [signal, mem_insert_iff, (prime p).mem_support_primeLambda z]
  constructor
  · rintro (rfl|⟨⟨j,g,-,rfl⟩,-⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨j, by simp [FinPlace.pitchPoint]⟩
  · rintro ⟨j,he⟩
    by_cases hz : z = 1
    · exact .inl hz
    · exact .inr ⟨⟨j, 1, isFrobPow .., ext (Multiplicative.toAdd.injective
        (by simp [FinPlace.pitchPoint, he]))⟩, hz⟩

@[expose] def cap : Option Nat.Primes → ℝ
  | none => 0.0205
  | some p => logPrime p

theorem cap_pos (v) : 0 < cap v := by
  cases v
  · unfold cap; norm_num
  · exact logPrime_pos _

private def interval (n : ℝ) : Set Z :=
  (fun z => z.1.toAdd) ⁻¹' Icc (n-0.0101) (n+0.0101)

private theorem ms (n) : MeasurableSet (interval n) :=
  measurableSet_Icc.preimage (by fun_prop)

private theorem cap_prime {n : ℝ} (hn : 100 ≤ n) (p : Nat.Primes) :
    signal (some p) (interval n) ≤ ENNReal.ofReal (cap (some p)) := by
  let I := interval n ∩ (signal (some p)).support
  have he : signal (some p) (interval n) ≤ signal (some p) I := by
    apply measure_mono_ae
    filter_upwards [(signal (some p)).support_mem_ae] with z hz
    exact fun h => ⟨h,hz⟩
  apply he.trans
  rcases I.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  obtain ⟨j,hj⟩ := (pitch_iff p z).mp (.inr hz.2)
  have zn : n-0.0101 ≤ z.1.toAdd ∧ z.1.toAdd ≤ n+0.0101 := hz.1
  have hj0 : j ≠ 0 := by rintro rfl; rw [Int.cast_zero,zero_mul] at hj; linarith
  have hsub : I ⊆ {(prime p).pitchPoint j 1} := by
    intro y hy
    obtain ⟨i,hi⟩ := (pitch_iff p y).mp (.inr hy.2)
    have yn : n-0.0101 ≤ y.1.toAdd ∧ y.1.toAdd ≤ n+0.0101 := hy.1
    have : i = j := sub_eq_zero.mp (pitch_small p _ (by
      rw [Int.cast_sub, sub_mul, ← hj, ← hi, abs_lt]; constructor <;> linarith [pitch_half p]))
    exact ext (Multiplicative.toAdd.injective (by simp [FinPlace.pitchPoint, hi, this]))
  apply (measure_mono hsub).trans
  rw [signal, FinPlace.primeLambda_singleton]
  exact ENNReal.ofReal_le_ofReal (pitchWeight_le p _ hj0)

private theorem cap_bound {n : ℝ} (hn : 100 ≤ n) (v) :
    signal v (interval n) ≤ ENNReal.ofReal (cap v) := by
  rcases v with _|p
  swap
  · exact cap_prime hn p
  rw [signal, archLambda_apply _ (ms n), plusMeasure, minusMeasure]
  let I := Icc (n-0.0101) (n+0.0101)
  change (Measure.withDensity _ _) I + (Measure.withDensity _ _) I ≤ ENNReal.ofReal 0.0205
  rw [withDensity_apply _ measurableSet_Icc, withDensity_apply _ measurableSet_Icc,
    ← lintegral_add_left (measurable_plusDensity.ennreal_ofReal)]
  calc
    _ ≤ ∫⁻ _ in I, ENNReal.ofReal 1.01 := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have he : Real.exp (-2 * t) ≤ 0.006 := by
        rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [ht.1, Real.add_one_le_exp (2*t)]
      rw [← ENNReal.ofReal_add (plusDensity_nonneg _) (minusDensity_pos _).le,
        density_sum (by linarith [ht.1])]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr (by linarith))
    _ ≤ _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)


open Patch
local notation "A" => a G

private theorem charge_bound (n : ℝ) (z : Z) :
    (A).interaction (b G n) z ≤ (A).mass * 101 := by
  rw [Profile.mass, ← integral_mul_const]
  apply integral_mono ((A).integrable_interaction_row _ _) ((A).integrable.mul_const _)
  intro u
  change (A) u * _ * _ ≤ (A) u * _
  by_cases hu : u ∈ tsupport (A)
  swap
  · rw [image_eq_zero_of_notMem_tsupport hu]; simp
  have he : scale u ≤ 1.01 := by
    have hx := Real.add_one_le_exp (-u.1.toAdd)
    rw [Real.exp_neg] at hx
    rw [← inv_le_inv₀ (by norm_num) (scale_pos _)]
    apply le_trans _ hx
    linarith [(abs_le.mp ((a_band G).supp _ hu)).2]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul he ((b_band G n).le _) ((b G n).nonneg _) (by norm_num)).trans (by norm_num))
    ((A).nonneg _)

private theorem charge_supp (n : ℝ) :
    Function.support ((A).interaction (b G n)) ⊆ interval n := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := (A).tsupport_interaction (b G n) (subset_tsupport _ hz)
  have h1 := abs_le.mp ((a_band G).supp (u⁻¹) hu)
  have h2 := abs_le.mp ((b_band G n).supp _ hv)
  rw [Prod.fst_inv, toAdd_inv] at h1
  change (u*v).1.toAdd ∈ Icc _ _
  rw [Prod.fst_mul, toAdd_mul]
  constructor <;> linarith

theorem signal_cost {n : ℝ} (hn : 100 ≤ n) (v) :
    (∫⁻ z, ENNReal.ofReal ((A).interaction (b G n) z) ∂signal v) ≤
      ENNReal.ofReal ((A).mass * 101 * cap v) := by
  have h : 0 ≤ (A).mass * 101 := mul_nonneg (a_good G).pos.le (by norm_num)
  calc
    _ ≤ ∫⁻ z, (interval n).indicator (fun _ => ENNReal.ofReal ((A).mass * 101)) z ∂signal v := by
      apply lintegral_mono
      intro z
      by_cases hz : (A).interaction (b G n) z = 0
      · simp [hz]
      rw [indicator_of_mem (charge_supp n hz)]
      exact ENNReal.ofReal_le_ofReal (charge_bound n z)
    _ ≤ _ := by
      rw [lintegral_indicator (ms n), setLIntegral_const, ENNReal.ofReal_mul h]
      gcongr
      exact cap_bound hn _

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
