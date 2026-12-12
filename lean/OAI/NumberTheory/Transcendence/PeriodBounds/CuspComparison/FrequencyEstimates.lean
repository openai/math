module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CentralFrequency
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

/-!
Modified for Golf. Now includes a shared log estimate for GateCosts.SpringProof.
Frequency bound adapts GateCosts.TrolleyProof.
-/

public lemma central_log (k : ℝ) (hk : 0 < k)
    (K : ℕ) [NeZero K] (m : ℤ) (r : |m| ≤ (K:ℤ))
    (t : ℝ) (tp : 0 < t) (t1 : t ≤ 1)
    (q : ℂ) (hq : ‖q-1‖ ≤ t / (4*(K:ℝ)^2)) :
    ‖K * m * Complex.log q / (k * t)‖ ≤ 1 / k := by
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast (NeZero.one_le : 1 ≤ K)
  have e' := Complex.norm_log_one_add_half_le_self (hq.trans (show _ ≤ 1/2 by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith))
  rw [add_sub_cancel] at e'
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg hk.le, Real.norm_of_nonneg tp.le]
  calc
    _ ≤ K * (K:ℝ) * (3/2 * (t / (4*(K:ℝ)^2))) / (k*t) := by
      gcongr
      · exact_mod_cast r
      exact e'.trans (by gcongr)
    _ ≤ _ := by field_simp; norm_num

public lemma central_freq {K : ℕ} {m : ℤ} (half : -(K:ℤ) ≤ 2*m ∧ 2*m ≤ K)
    {k : ℝ} (hk : 0 < k) :
    ‖2 * Real.pi * Complex.I * m / k‖ ≤ Real.pi * K / k := by
  have s : 2 * |(m : ℝ)| ≤ K := by
    norm_cast
    rw [abs_eq_max_neg]
    omega
  simp [abs_of_pos hk, abs_of_pos Real.pi_pos]
  apply div_le_div_of_nonneg_right _ hk.le
  linear_combination Real.pi * s

public theorem central : Central := by
  intro h K S
  have : NeZero K := ⟨by unfold K; positivity⟩
  obtain ⟨i, hi⟩ : Odd K := (by decide : Odd 5).pow
  have eq (m : ℤ) : m ∈ S ↔ m * 2 ∈ Set.Ioc (-(K:ℤ)) (K:ℤ) := by
    simp only [S, Set.mem_Icc, Set.mem_Ioc]
    omega
  have e (m : ℤ) (hm : m ∈ S) : (m : ZMod K).valMinAbs = m :=
    (ZMod.valMinAbs_spec ..).mpr ⟨rfl, (eq _).mp hm⟩
  constructor
  · refine ⟨fun _ _ => Set.mem_univ _, fun x hx y hy g => ?_, fun x _ =>
      ⟨_, (eq _).mpr x.valMinAbs_mem_Ioc, x.coe_valMinAbs⟩⟩
    change (x:ZMod K) = y at g
    exact (e _ hx).symm.trans ((congrArg _ g).trans (e _ hy))
  intro m hm
  rw [eq, Set.mem_Ioc] at hm ⊢
  refine ⟨by omega, ?_⟩
  intro k kp
  exact ⟨central_freq (by omega) kp, central_log k kp K m (abs_le.mpr (by omega))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
